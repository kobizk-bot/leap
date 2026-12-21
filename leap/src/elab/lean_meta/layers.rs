//! Native work Lean code enters (a callback from `CoreM`, a command Lean code elaborates natively, the auxiliary
//! declarations a command's Lean code reaches) takes its records in an environment layer of its own
//! (`crate::record::RecordLayer`). When the work returns, the layer is bound to the constants epoch at which the Lean
//! caller's environment holds its records, as Lean's environment holds the entries Lean code adds. When Lean code
//! selects a saved environment, its epoch selects the layers in the module's records, the extension states and the
//! native registrations. A layer with an epoch the selected environment does not see stays available to the
//! environments that saw it.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env};
use crate::core::Core;
use crate::record::RecordLayer;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::Ref;

type H<C> = MetaHost<C>;

/// A layer native work entered, with the layers it replaced.
pub(super) struct Entered {
    layer: RecordLayer,
    entries: (RecordLayer, bool),
    engine: (RecordLayer, bool),
}

/// Select the record layers of the Lean caller's Core state.
pub(super) fn prepare_caller<C: Core>(rt: &mut Rt<H<C>>, state: env::CoreRef<'_>) -> R<bool> {
    let (engine, seen) = state.with_value(rt, |st| (super::env::Env::lean(st.env()).engine(), super::env::Env::lean(st.env()).epoch()));
    if !engine {
        return Ok(false);
    }
    select_environment(rt, seen, Selection::Caller(state.addr())).map_err(Trap)?;
    Ok(true)
}

/// Take the records of native work Lean code entered in a layer of their own.
pub(super) fn enter<C: Core>(rt: &mut Rt<H<C>>) -> Entered {
    let layer = env::new_record_layer(rt);
    let e = rt.elab();
    let entries = e.effects.entries.enter_layer(layer);
    let engine = e.m.enter_record_layer(layer);
    Entered { layer, entries, engine }
}

/// Go back to the layers `enter` replaced: the layer entered, when it took a record.
pub(super) fn leave<C: Core>(rt: &mut Rt<H<C>>, entered: Entered) -> Option<RecordLayer> {
    let e = rt.elab();
    let entries = e.effects.entries.leave_layer(entered.entries);
    let engine = e.m.leave_record_layer(entered.engine);
    (entries || engine).then_some(entered.layer)
}

/// Go back to the layers `enter` replaced, the records of the layer entered in the environment of the Lean caller
/// with the Core state reference `state_ref` from now on.
pub(super) fn leave_into<C: Core, S: env::EnvState>(rt: &mut Rt<H<C>>, entered: Entered, state: Ref<'_, lean_rt::view::StRef<S>>) -> R<()> {
    if let Some(layer) = leave(rt, entered) {
        env::bind_record_layer(rt, layer, state)?;
    }
    Ok(())
}

pub(super) enum Selection {
    /// A writable frame is selecting the environment it leaves.
    After(usize),
    /// A callback can select the records of its own Core state (its reference's address).
    Caller(usize),
}

/// Select the record layers in the scope of `env` (borrowed) using its constants epoch.
pub(super) fn select_environment<C: Core>(rt: &mut Rt<H<C>>, seen: usize, scope: Selection) -> Result<(), String> {
    // On the selection of the frames: a read of another environment changed only what reads see.
    restore_frame_selection(rt)?;
    select(rt, seen, scope)
}

fn select<C: Core>(rt: &mut Rt<H<C>>, seen: usize, scope: Selection) -> Result<(), String> {
    // A selection of some of the layers leaves the others as they were.
    let selected = &mut rt.host.exts.record_layers.selected;
    selected.clear();
    if matches!(scope, Selection::After(0)) { selected.push(seen); }
    let layers = env::select_record_layers(rt, seen, scope);
    apply_selection(rt, &layers)
}

/// Make the record layers `layers` (with their epochs) visible or not, in the module's records, the extension states
/// and the native registrations.
fn apply_selection<C: Core>(rt: &mut Rt<H<C>>, layers: &[(RecordLayer, usize, bool)]) -> Result<(), String> {
    if layers.is_empty() {
        return Ok(());
    }
    let visibility = |l| layers.iter().find_map(|&(layer, _, visible)| (l == layer).then_some(visible));
    let dropped = |l| visibility(l) == Some(false);
    let e = rt.elab();
    for &(layer, _, visible) in layers {
        e.effects.entries.set_layer_visibility(layer, visible);
        e.new_entries.set_layer_visibility(layer, visible);
    }
    e.select_native_layers(&visibility);
    e.select_scope_layers(&visibility);
    let module = e.m.st_ref().names.display(e.module).to_string();
    let removed = super::drop_logged(&module, &dropped);
    // The versions that took the dropped records when read (a Lean caller's, which native work's frames read while the
    // records were visible) go back to their states before, as native backtracking's do.
    if let Some(first) = removed.iter().map(|l| l.id as usize).min() {
        env::rewind_versions(&mut rt.host.exts, first);
    }
    let restored = env::resume_retired_layers(rt, layers);
    super::resume_logged(&module, &restored);
    env::restore_layered_states(rt, &removed, &restored);
    env::retire_dropped(rt, removed, layers);
    rt.elab().select_syntax_layers(&visibility)
}

/// Mark a non-command Lean frame (`run_term`, `run_tactic`, `messages::run_frame`, `do` handlers, snapshot tasks)
/// active so reads of saved engine environments select their record layers even outside a Lean command elaborator.
pub(super) fn in_lean_frame<C: Core, T>(rt: &mut Rt<H<C>>, f: impl FnOnce(&mut Rt<H<C>>) -> T) -> T {
    rt.host.lean_frames += 1;
    let out = f(rt);
    rt.host.lean_frames -= 1;
    out
}

/// Whether a read of the extension states of environment `env` selects record layers first ([`select_for_read`]):
/// those of another constants epoch of the module are selected, unless a logged message's live environment is
/// current. Only Lean code's reads select (a command elaborator's, a Lean frame's, a Core run's): native work outside
/// Lean code (the compiler's, the export's) reads environments the module's state makes.
pub(super) fn selects_for_read<C: Core>(rt: &Rt<H<C>>, env: env::Env<'_>) -> bool {
    let exts = &rt.host.exts;
    !exts.record_layers_empty() && !exts.live_reads
        && (rt.host.command || rt.host.lean_frames > 0 || rt.host.core_state.borrow().is_some())
        && env.engine() && !exts.record_layers.selected.contains(&env.epoch())
}

/// How many epochs that see the visible layers a read remembers ([`RecordLayers::selected`](env::RecordLayers)).
const SELECTED_EPOCHS: usize = 8;

/// Before Lean code reads the extension states of environment `env`: the record layers its constants epoch sees, as a
/// frame that enters that environment selects them. Lean code switches environments without entering native work
/// (`withoutModifyingEnv'` restoring one, `withEnv`, reading a saved one), and each sees only the records of the
/// layers its epoch sees, as Lean's environments are values.
pub(super) fn select_for_read<C: Core>(rt: &mut Rt<H<C>>, env: env::Env<'_>) -> Result<(), String> {
    if !selects_for_read(rt, env) { return Ok(()); }
    let layers = env::select_record_layers(rt, env.epoch(), Selection::After(0));
    let selected = &mut rt.host.exts.record_layers.selected;
    // Lean code that alternates between environments that see the same layers reads each on the fast path.
    if layers.is_empty() {
        if selected.len() < SELECTED_EPOCHS { selected.push(env.epoch()); }
        return Ok(());
    }
    let frames = std::mem::replace(selected, vec![env.epoch()]);
    if rt.host.exts.record_layers.frame_selection.is_none() {
        // The frames' selection is the one before these changes.
        let mut visibility = env::record_layer_visibility(rt);
        for (layer, visible) in &mut visibility {
            if layers.iter().any(|&(l, _, _)| l == *layer) { *visible = !*visible; }
        }
        rt.host.exts.record_layers.frame_selection = Some((frames, visibility));
        rt.elab().read_selected = true;
    }
    apply_selection(rt, &layers)
}

/// The selection of the frames, which reads of other environments' states ([`select_for_read`]) changed: before a
/// frame selects, and at the end of a command, before its records are the module's. A read of a saved environment (a
/// snapshot Lean code kept) does not bring back the records of what Lean code went back from.
pub(super) fn restore_frame_selection<C: Core>(rt: &mut Rt<H<C>>) -> Result<(), String> {
    let Some((selected, visibility)) = rt.host.exts.record_layers.frame_selection.take() else { return Ok(()) };
    let layers = env::reselect_record_layers(rt, &visibility);
    // A layer bound since keeps its visibility, which the frames' epoch need not have. Layers are only appended
    // (`RecordLayers::bind`) and settling replaces the whole `RecordLayers`, so a longer list is one with layers bound
    // since.
    let bound_since = env::record_layer_visibility(rt).len() != visibility.len();
    rt.host.exts.record_layers.selected = if bound_since { Vec::new() } else { selected };
    apply_selection(rt, &layers)
}

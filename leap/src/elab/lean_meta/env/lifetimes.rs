//! Last readers and shared prefixes of a file build's immutable dependency import folds.
#![forbid(unsafe_code)]
use super::*;
use rustc_hash::FxHashSet;

/// Import-layer IDs are dense within a chain; disjoint chains need not allocate one another's key slots.
#[derive(Default)]
pub(super) struct LayerKeys {
    pages: Vec<Option<Box<[u32; 256]>>>,
}

impl LayerKeys {
    pub(super) fn get(&self, layer: usize) -> Option<usize> {
        let key = self.pages.get(layer >> 8)?.as_ref()?[layer & 255];
        (key != u32::MAX).then_some(key as usize)
    }

    pub(super) fn insert(&mut self, layer: usize, key: usize) {
        let index = layer >> 8;
        if self.pages.len() <= index { self.pages.resize_with(index + 1, || None); }
        let page = self.pages[index].get_or_insert_with(|| Box::new([u32::MAX; 256]));
        page[layer & 255] = u32::try_from(key).ok().filter(|&key| key != u32::MAX).expect("extension entry key");
    }
}

#[derive(Default)]
pub(super) struct ImportPlan {
    modules: FxHashMap<String, usize>,
    current: usize,
    /// Each planned layer's last reader.
    last: FxHashMap<usize, usize>,
    occurrences: FxHashMap<(usize, bool), Vec<(usize, usize)>>,
    boundaries: FxHashMap<usize, Vec<usize>>,
    /// The layers of the readers' scoped chains that a reader's chain ends at or that readers leave by different
    /// sources: their folds serve more than one reader.
    branches: FxHashSet<usize>,
    /// Each planned target's terminal scoped layer (images + build modules).
    target_layers: FxHashMap<String, usize>,
    /// Remaining unbuilt planned targets whose scoped chain passes through each layer.
    remaining_readers: FxHashMap<usize, u32>,
    /// Whether each planned reader (1-indexed) has been restored/finished, so parallel out-of-order
    /// finishes never evict checkpoints still needed by lower-indexed unbuilt readers.
    finished: Vec<bool>,
    /// Lowest reader index (1-indexed) not yet finished.
    low_water: usize,
}

impl ImportPlan {
    fn read(&mut self, layer: usize, reader: usize) {
        let last = self.last.entry(layer).or_default();
        *last = (*last).max(reader);
    }

    fn chain(&mut self, imports: &mut ImportLayers, sources: impl IntoIterator<Item = ImportSource>, reader: usize) -> usize {
        let mut layer = 0;
        for source in sources {
            layer = imports.extend(layer, source);
            self.read(layer, reader);
        }
        layer
    }

    fn scoped_chain(&mut self, imports: &mut ImportLayers, sources: impl IntoIterator<Item = ImportSource>, reader: usize) {
        let mut layer = 0;
        for (position, source) in sources.into_iter().enumerate() {
            let ImportSource::Image(m, private) = source else { unreachable!("dependency import plan") };
            self.occurrences.entry((m, private)).or_default().push((reader, position));
            layer = imports.extend(layer, ImportSource::Image(m, private));
            self.read(layer, reader);
        }
    }

    /// Layer `layer`'s last reader, when the plan has it.
    pub(super) fn last_reader(&self, layer: usize) -> Option<usize> { self.last.get(&layer).copied() }
    pub(super) fn branches_at(&self, layer: usize) -> bool { self.branches.contains(&layer) }
}

#[derive(Default)]
pub(super) struct ScopedPlan {
    planned: bool,
    last: FxHashMap<usize, usize>,
    finalized_last: FxHashMap<usize, usize>,
    checkpoints: FxHashSet<usize>,
}

impl ScopedPlan {
    pub(super) fn is_planned(&self) -> bool { self.planned }
    pub(super) fn checkpoint(&self, key: usize, depth: usize) -> bool {
        if self.planned { self.checkpoints.contains(&key) } else { depth % 32 == 0 }
    }
    /// Whether the build plans key `key`'s fold, or its completed view, for a later reader.
    pub(super) fn planned_key(&self, key: usize) -> bool { self.planned && self.last.contains_key(&key) }
    pub(super) fn planned_view(&self, key: usize) -> bool { self.planned && self.finalized_last.contains_key(&key) }
}

pub(in crate::elab::lean_meta) fn plan<C: Core>(rt: &mut Rt<H<C>>, e: &crate::elab::Elab<crate::meta::Meta>, targets: impl IntoIterator<Item = u32>) {
    let names = &e.m.st.names;
    // Resolve each image name once. Every import occurrence then uses its interned native name.
    let images: FxHashMap<_, _> = module_indices(rt).iter().filter_map(|(text, &image)| {
        let mut native = Name::ANON;
        for component in text.split('.') { native = names.find_str(native, component)?; }
        Some((native, image))
    }).collect();
    let modules = e.m.modules.as_ref().expect("the build's modules");
    // Each target's scoped import chain as `ensure_import_layers` makes it when the target is entered: its imports in
    // import order, the build's modules by the entries they export, the target itself left out.
    let views: Vec<_> = targets.into_iter().map(|target| {
        let visible = modules.visible(target);
        let chain = modules.import_order(target, &visible).into_iter().filter(|&(module, _)| module != modules.name(target))
            .map(|(module, private)| match images.get(&module) {
                Some(&image) => ImportSource::Image(image, private),
                None => ImportSource::Entries(rt.host.exts.intern_module(&names.display(module)), private),
            }).collect();
        (names.display(modules.name(target)), chain)
    }).collect();
    rt.host.exts.import_plan = plan_views(&mut rt.host.exts.imports, views);
    if rt.host.exts.import_plan.modules.len() > 1 { rt.host.exts.imported_paths = Some(Default::default()); }
}

/// The hot scoped extensions whose common dependency-image prefix a zygote folds once for its lanes
/// ([`scoped_prefixes`], [`warm_scoped_prefix`]).
const WARMED_SOURCE_MAP_EXTENSIONS: &[&str] = &[
    "Lean.classExtension",
    "Lean.Meta.Match.Extension.extension",
];

pub(in crate::elab::lean_meta) const WARMED_SCOPED_EXTENSIONS: &[&str] = &[
    "Lean.Parser.parserExtension",
    "Lean.Meta.simpExtension",
    "Lean.Meta.instanceExtension",
    "Lean.Elab.macroAttribute",
    "Lean.Meta.Grind.grindExt",
    "Lean.Elab.Command.commandElabAttribute",
    "Lean.Elab.Tactic.tacticElabAttribute",
    "Lean.Elab.Term.termElabAttribute",
];

/// For each extension in [`WARMED_SCOPED_EXTENSIONS`], the longest prefix of its imported dependency-image entries
/// that every target's scoped chain starts with: `(extension, first_target, scoped_layer)`. Sources are compared by
/// their entry arrays, which is how a fold's entry key identifies them (`nonempty_entry_key`).
pub(in crate::elab::lean_meta) fn scoped_prefixes<C: Core>(rt: &mut Rt<H<C>>, e: &crate::elab::Elab<crate::meta::Meta>, targets: &[u32])
    -> R<Vec<(&'static str, u32, usize)>>
{
    if targets.is_empty() { return Ok(Vec::new()); }
    let names = &e.m.st.names;
    let images: FxHashMap<_, _> = module_indices(rt).iter().filter_map(|(text, &image)| {
        let mut native = Name::ANON;
        for component in text.split('.') { native = names.find_str(native, component)?; }
        Some((native, image))
    }).collect();
    let modules = e.m.modules.as_ref().expect("the build's modules");
    // Pure-data scoped extensions never evaluate constants; parser and keyed-decl extensions stop only before
    // images whose pre-decode failed before pending initializers ran (`unwarmable_*_images`). Reading any
    // uninitialized `[init]` constant is refused by `Rt::uninitialized`, preserving `assert_initializers_pending`.
    const PURE_DATA_SCOPED_EXTENSIONS: &[&str] = &[
        "Lean.Meta.simpExtension",
        "Lean.Meta.instanceExtension",
        "Lean.Meta.Grind.grindExt",
    ];
    let mut id_to_image: Vec<Option<usize>> = Vec::new();
    for (&name, &image) in &images {
        if let Some(id) = modules.index(name) {
            let idx = id as usize;
            if idx >= id_to_image.len() { id_to_image.resize(idx + 1, None); }
            id_to_image[idx] = Some(image);
        }
    }
    let limit = id_to_image.len();
    let dep_vis = modules.dep_visibility(limit);
    let mut prefix_cache = crate::modules::LegacyPrefixCache::new(modules.len(), limit);
    let is_image = |x: u32| id_to_image.get(x as usize).copied().flatten().is_some();
    let full_chains: Vec<Vec<(usize, bool)>> = targets.iter().map(|&target| {
        modules.dep_import_prefix(target, &dep_vis, limit, &is_image, &mut prefix_cache)
            .into_iter()
            .map(|(id, private)| (id_to_image[id as usize].expect("image index"), private))
            .collect()
    }).collect();
    let parser_chains: Vec<Vec<(usize, bool)>> = if rt.host.exts.unwarmable_parser_images.is_empty() {
        Vec::new()
    } else {
        full_chains.iter().map(|chain| {
            chain.iter().copied()
                .take_while(|&(image, _)| !rt.host.exts.unwarmable_parser_images.contains(&image))
                .collect()
        }).collect()
    };
    let keyed_chains: Vec<Vec<(usize, bool)>> = if rt.host.exts.unwarmable_keyed_images.is_empty() {
        Vec::new()
    } else {
        full_chains.iter().map(|chain| {
            chain.iter().copied()
                .take_while(|&(image, _)| !rt.host.exts.unwarmable_keyed_images.contains(&image))
                .collect()
        }).collect()
    };
    // Pick up to `MAX_PREFIXES` deepest entry-array prefixes shared by at least `min_readers` targets (or all
    // targets when fewer than `MIN_READERS`), so one small target (e.g. `Batteries.Init`) does not truncate
    // warming for hundreds of Mathlib modules that share `Init + Std + Lean`.
    const MIN_READERS: usize = 16;
    const MAX_PREFIXES: usize = 4;
    let min_readers = targets.len().min(MIN_READERS);
    struct Node {
        count: usize,
        depth: usize,
        example: usize,
        children: FxHashMap<usize, usize>,
    }
    let mut out = Vec::new();
    for &ext_name in WARMED_SCOPED_EXTENSIONS {
        let chains = if PURE_DATA_SCOPED_EXTENSIONS.contains(&ext_name) {
            &full_chains
        } else if ext_name == "Lean.Parser.parserExtension" && !parser_chains.is_empty() {
            &parser_chains
        } else if ext_name != "Lean.Parser.parserExtension" && !keyed_chains.is_empty() {
            &keyed_chains
        } else {
            &full_chains
        };
        let table = image_entry_table(rt, ext_name)?;
        let mut nodes = vec![Node { count: 0, depth: 0, example: 0, children: FxHashMap::default() }];
        for (ti, chain) in chains.iter().enumerate() {
            let mut cur = 0usize;
            for &(m, private) in chain {
                if !table.has_entries(m, private) { continue; }
                let Some(arr) = table.get(m, private) else { continue };
                let key = arr.get().addr();
                let next = if let Some(&c) = nodes[cur].children.get(&key) {
                    c
                } else {
                    let id = nodes.len();
                    let depth = nodes[cur].depth + 1;
                    nodes.push(Node { count: 0, depth, example: ti, children: FxHashMap::default() });
                    nodes[cur].children.insert(key, id);
                    id
                };
                nodes[next].count += 1;
                cur = next;
            }
        }
        // Maximal nodes with `count >= min_readers` (no child also has `count >= min_readers`).
        let mut maximal: Vec<(usize, usize, usize)> = Vec::new();
        for (id, node) in nodes.iter().enumerate().skip(1) {
            if node.count < min_readers { continue; }
            if node.children.values().any(|&c| nodes[c].count >= min_readers) { continue; }
            maximal.push((node.count * node.depth, id, node.example));
        }
        maximal.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        maximal.truncate(MAX_PREFIXES);
        for (_, id, ti) in maximal {
            let want_depth = nodes[id].depth;
            let mut seen = 0;
            let mut layer = 0;
            for &(m, private) in &chains[ti] {
                layer = rt.host.exts.imports.extend(layer, ImportSource::Image(m, private));
                if table.has_entries(m, private) {
                    seen += 1;
                    if seen == want_depth {
                        out.push((ext_name, targets[ti], layer));
                        break;
                    }
                }
            }
        }
    }
    Ok(out)
}

/// Fold scoped extension `ext_name`'s imported state through scoped layer `layer` ([`scoped_prefixes`]), in the zygote
/// before its lanes fork, in the view of a target whose chain it is. Its states are kept as the fold's checkpoints
/// (`ScopedImports`), made persistent and published, so that a lane continues from them without writing their counts
/// and its publication stops at them.
pub(in crate::elab::lean_meta) fn warm_scoped_prefix<C: Core>(rt: &mut Rt<H<C>>, ext_name: &str, layer: usize) -> R<()> {
    let Some(i) = extension_names(rt)?.into_iter().find_map(|(i, name)| (name == ext_name).then_some(i)) else {
        return Ok(());
    };
    let Some(p) = persistent_ext(rt, i)? else { return Ok(()) };
    let Some(descr) = scoped_descr(rt, i)? else { return Ok(()) };
    ensure_import_layers(rt);
    let module = rt.elab().module;
    let env = environment(rt, module)?;
    let opts = super::super::options::header(rt)?;
    let ctx = State::from(Obj::ctor(0, [env.into_obj(), opts.erase()], 0));
    let table = image_entry_table(rt, ext_name)?;
    let before: FxHashSet<usize> = rt.host.exts.scoped_imports.get(&i)
        .map(|im| im.states.keys().copied().collect())
        .unwrap_or_default();
    let (fin, _) = import_work(rt, |rt| scoped_state(rt, p.ref_handle(), descr.ref_handle(), ctx.ref_handle(), layer, true, |_, m, private| {
        Ok(table.get(m, private).unwrap_or_else(Persistent::empty_array).get())
    }))?;
    if let Some(last) = rt.host.exts.import_plan.last_reader(layer) {
        if let Some(imports) = rt.host.exts.scoped_imports.get_mut(&i) && imports.lifetime.planned {
            for &k in imports.states.keys() {
                if !before.contains(&k) {
                    let entry = imports.lifetime.last.entry(k).or_default();
                    *entry = (*entry).max(last);
                }
            }
        }
    }
    // Mark and publish only the newly created checkpoint states so forked lanes share them without CoW.
    let imports = &rt.host.exts.scoped_imports[&i];
    let mut roots: Vec<State> = imports.states.iter()
        .filter(|&(k, _)| !before.contains(k))
        .flat_map(|(_, (s, scoped))| [s.clone(), scoped.clone()])
        .collect();
    roots.extend(imports.finalized.values().cloned());
    roots.push(fin);
    for o in &roots { o.ref_handle().lasting(); }
    for o in roots {
        drop(realize::imported_state(rt, o.ref_handle(), Ref::scalar(0))?);
    }
    if let Some(imports) = rt.host.exts.scoped_imports.get_mut(&i) {
        imports.published_layer = Some(layer);
    }
    Ok(())
}

/// Every scoped extension's import setup ([`ensure_scoped_imports`]: its initial state from `mkInitial`), made once in
/// the zygote and published for the lanes to share: a lane would otherwise make it again for each module it builds.
/// An extension whose setup fails here is left to the lanes.
pub(in crate::elab::lean_meta) fn warm_scoped_setups<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    ensure_scoped_descrs(rt)?;
    let mut exts: Vec<usize> = rt.host.exts.scoped_descrs.as_ref().expect("scoped descriptors").keys().copied().collect();
    exts.sort_unstable();
    for i in exts {
        if rt.host.exts.scoped_imports.contains_key(&i) {
            continue;
        }
        let Some(p) = persistent_ext(rt, i)? else { continue };
        let Some(descr) = scoped_descr(rt, i)? else { continue };
        if let Err(Trap(t)) = ensure_scoped_imports(rt, i, p.ref_handle(), descr.ref_handle()) {
            eprintln!("the lanes' setup of scoped extension {}: {t}", name_text(p.ref_handle().field(1)));
            continue;
        }
        let imports = &rt.host.exts.scoped_imports[&i];
        let roots: Vec<State> = std::iter::once(imports.template.clone())
            .chain(imports.states.values().flat_map(|(s, scoped)| [s.clone(), scoped.clone()]))
            .collect();
        for o in &roots { o.ref_handle().lasting(); }
        for o in roots {
            drop(realize::imported_state(rt, o.ref_handle(), Ref::scalar(0))?);
        }
    }
    Ok(())
}

/// Fold hot `source_map` extensions over the current dependency-image layer once in the zygote so lanes inherit
/// their published base state instead of re-folding all dependency images per lane.
pub(in crate::elab::lean_meta) fn warm_source_map_base<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    if rt.host.exts.lane_mode || crate::build::recovery::in_lane() {
        return Ok(());
    }
    ensure_import_layers(rt);
    let names = extension_names(rt)?;
    let module = rt.elab().module;
    let mut ctx: Option<State> = None;
    for &ext_name in WARMED_SOURCE_MAP_EXTENSIONS {
        let Some(i) = names.iter().find_map(|(idx, n)| (n == ext_name).then_some(*idx)) else { continue };
        let Some(p) = persistent_ext(rt, i)? else { continue };
        let table = image_entry_table(rt, ext_name)?;
        let c = match &ctx {
            Some(c) => c.clone(),
            None => {
                let env = environment(rt, module)?;
                let opts = super::super::options::header(rt)?;
                let created = State::from(Obj::ctor(0, [env.into_obj(), opts.erase()], 0));
                ctx = Some(created.clone());
                created
            }
        };
        let st = import_work(rt, |rt| source_map_dep_state(rt, p.ref_handle(), i, ext_name, &table, c.ref_handle()))?;
        drop(st);
    }
    Ok(())
}

/// Select a small covering set of targets from `targets` whose views together cover all dependency images
/// exporting `Lean.Parser.parserExtension` entries that are imported by at least two targets.
pub(in crate::elab::lean_meta) fn parser_decode_cover_targets<C: Core>(
    rt: &mut Rt<H<C>>,
    e: &crate::elab::Elab<crate::meta::Meta>,
    targets: &[u32],
) -> R<Vec<u32>> {
    if targets.len() < 2 {
        return Ok(Vec::new());
    }
    let table = image_entry_table(rt, "Lean.Parser.parserExtension")?;
    let present: FxHashSet<usize> = table.present().iter().copied().collect();
    if present.is_empty() {
        return Ok(Vec::new());
    }
    let names = &e.m.st.names;
    let images: FxHashMap<Name, usize> = module_indices(rt).iter().filter_map(|(text, &image)| {
        if !present.contains(&image) { return None; }
        let mut native = Name::ANON;
        for component in text.split('.') { native = names.find_str(native, component)?; }
        Some((native, image))
    }).collect();
    let modules = e.m.modules.as_ref().expect("the build's modules");
    let mut present_mods: Vec<(u32, usize)> = images.iter()
        .filter_map(|(&name, &img)| Some((modules.index(name)?, img)))
        .collect();
    present_mods.sort_unstable_by_key(|&(id, _)| id);
    let limit = present_mods.last().map_or(0, |&(id, _)| id as usize + 1);
    let dep_vis = modules.dep_visibility(limit);
    // Group targets by identical dependency visibility bitset so we evaluate each distinct closure once.
    let mut counts: FxHashMap<usize, usize> = FxHashMap::default();
    let mut groups: FxHashMap<&[u64], (usize, usize, Vec<usize>)> = FxHashMap::default();
    for (i, &target) in targets.iter().enumerate() {
        let (vis_bits, _) = dep_vis.slices(target);
        if let Some((last_idx, group_count, _)) = groups.get_mut(vis_bits) {
            *last_idx = i;
            *group_count += 1;
        } else {
            let mut imgs = Vec::new();
            for &(id, img) in &present_mods {
                let idx = id as usize;
                if (vis_bits[idx >> 6] & (1u64 << (idx & 63))) != 0 {
                    imgs.push(img);
                }
            }
            groups.insert(vis_bits, (i, 1, imgs));
        }
    }
    let mut unique: Vec<(usize, Vec<usize>)> = Vec::with_capacity(groups.len());
    for (_, (last_idx, group_count, imgs)) in groups {
        for &img in &imgs {
            *counts.entry(img).or_default() += group_count;
        }
        unique.push((last_idx, imgs));
    }
    unique.sort_unstable_by_key(|&(last_idx, _)| last_idx);
    let mut uncovered: FxHashSet<usize> = counts.into_iter().filter_map(|(img, c)| (c >= 2).then_some(img)).collect();
    const MAX_COVER: usize = 8;
    let mut cover = Vec::new();
    while !uncovered.is_empty() && cover.len() < MAX_COVER {
        let Some((_, best_idx, best_gain, best_u)) = unique.iter().enumerate()
            .map(|(u, &(last_idx, ref imgs))| (last_idx, last_idx, imgs.iter().filter(|img| uncovered.contains(img)).count(), u))
            .max_by_key(|&(last_idx, _, gain, _)| (gain, last_idx))
        else { break };
        if best_gain == 0 { break; }
        cover.push(targets[best_idx]);
        for img in &unique[best_u].1 {
            uncovered.remove(img);
        }
    }
    Ok(cover)
}

/// Pre-decode `Lean.Parser.parserExtension` `OLeanEntry.parser` entries exported by dependency images visible in the
/// current target view once in the zygote, avoiding per-lane `mkParserOfConstant` on images outside warmed prefixes.
pub(in crate::elab::lean_meta) fn warm_image_parser_decodes<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    const PARSER_EXT: &str = "Lean.Parser.parserExtension";
    if rt.host.exts.lane_mode || crate::build::recovery::in_lane() {
        return Ok(());
    }
    let table = image_entry_table(rt, PARSER_EXT)?;
    let visible = rt.host.exts.visible.clone();
    let mut todo: Vec<(usize, bool)> = Vec::new();
    for &m in table.present() {
        let Some(priv_vis) = visible.as_ref().and_then(|v| v.get(&m).copied()) else {
            continue;
        };
        for &private in if priv_vis { &[false, true][..] } else { &[false][..] } {
            if !rt.host.exts.warmed_parser_images.contains(&(m, private)) {
                todo.push((m, private));
            }
        }
    }
    if !todo.is_empty() {
        let module_name = rt.elab().module;
        let env = environment(rt, module_name)?;
        let opts = super::super::options::header(rt)?;
        let ctx = State::from(Obj::ctor(0, [env.into_obj(), opts.erase()], 0));
        ensure_zygote_parser_decode(rt, &ctx)?;
        if let Some((_, mut pstate, decode_fn, add_fn)) = rt.host.exts.zygote_parser_decode.clone() {
            for (m, private) in todo {
                rt.host.exts.warmed_parser_images.insert((m, private));
                let Some(arr) = table.get(m, private) else { continue };
                let arr_ref = arr.get();
                for k in 0..arr_ref.array_size() {
                    let entry = arr_ref.array_get(k);
                    let global = entry.obj_tag() == 0;
                    let alpha = entry.field(if global { 0 } else { 1 });
                    let alpha_tag = alpha.obj_tag();
                    if alpha_tag == 3 {
                        let key = alpha.addr();
                        if rt.host.exts.cached_parser_decodes.contains_key(&key) {
                            continue;
                        }
                        let out = rt.apply_obj(decode_fn.clone().into_obj(), [
                            pstate.clone().into_obj(),
                            alpha.to_owned(),
                            ctx.clone().into_obj(),
                            Obj::scalar(0),
                        ]);
                        let mut ok = false;
                        if let Ok(out) = out && let Ok(beta) = est_value_obj(rt, out, "zygote image parser decode") {
                            beta.borrow().lasting();
                            if let Ok(published) = realize::imported_state(rt, beta.borrow(), Ref::scalar(0)) {
                                published.borrow().lasting();
                                rt.host.exts.cached_parser_decodes.insert(key, State::from(published));
                                ok = true;
                            }
                        }
                        if !ok {
                            rt.host.exts.unwarmable_parser_images.insert(m);
                        }
                    } else if alpha_tag == 2 {
                        let out = rt.apply_obj(decode_fn.clone().into_obj(), [
                            pstate.clone().into_obj(),
                            alpha.to_owned(),
                            ctx.clone().into_obj(),
                            Obj::scalar(0),
                        ]);
                        if let Ok(out) = out && let Ok(beta) = est_value_obj(rt, out, "zygote image parser category") {
                            if let Ok(next) = rt.apply_obj::<Obj>(add_fn.clone().into_obj(), [pstate.clone().into_obj(), beta]) {
                                pstate = State::from(next);
                            }
                        }
                    }
                }
            }
            if let Some((_, ref mut saved, _, _)) = rt.host.exts.zygote_parser_decode {
                *saved = pstate;
            }
        }
    }
    warm_image_keyed_decodes(rt)?;
    Ok(())
}

/// Pre-decode `Lean.KeyedDeclsAttribute` `OLeanEntry` entries exported by dependency images without pending
/// initializers once in the zygote so every forked lane reuses them without running `evalConstCheck`.
fn warm_image_keyed_decodes<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    if rt.host.exts.lane_mode || crate::build::recovery::in_lane() {
        return Ok(());
    }
    ensure_scoped_descrs(rt)?;
    let Some(keyed_fn) = rt.host.exts.keyed_decls_decode_fn else {
        return Ok(());
    };
    let visible = rt.host.exts.visible.clone();
    let keyed_exts: Vec<(usize, String, State)> = {
        let descrs = rt.host.exts.scoped_descrs.as_ref().expect("scoped descriptors");
        descrs.iter().filter_map(|(&idx, (descr, scoped))| {
            let decode = descr.ref_handle().field(2);
            let matches = decode.closure_info().is_some_and(|(f, _, _)| f == keyed_fn);
            if !matches { return None; }
            let ext_name = scoped.ref_handle().field(1).field(1).downcast::<lean_rt::views::Name>().ok()?;
            Some((idx, lean_rt::name::to_string(ext_name), State::of(decode)))
        }).collect()
    };
    if keyed_exts.is_empty() {
        return Ok(());
    }
    let mut ctx: Option<State> = None;
    let mut newly_warmed: FxHashSet<(usize, bool)> = FxHashSet::default();
    for (idx, ext_name, decode_fn) in keyed_exts {
        let table = image_entry_table(rt, &ext_name)?;
        let mut todo: Vec<(usize, bool)> = Vec::new();
        for &m in table.present() {
            let Some(priv_vis) = visible.as_ref().and_then(|v| v.get(&m).copied()) else {
                continue;
            };
            for &private in if priv_vis { &[false, true][..] } else { &[false][..] } {
                if !rt.host.exts.warmed_keyed_images.contains(&(m, private)) {
                    todo.push((m, private));
                }
            }
        }
        if todo.is_empty() {
            continue;
        }
        let c = match &ctx {
            Some(c) => c.clone(),
            None => {
                let module_name = rt.elab().module;
                let env = environment(rt, module_name)?;
                let opts = super::super::options::header(rt)?;
                let created = State::from(Obj::ctor(0, [env.into_obj(), opts.erase()], 0));
                ctx = Some(created.clone());
                created
            }
        };
        for (m, private) in todo {
            newly_warmed.insert((m, private));
            let Some(arr) = table.get(m, private) else { continue };
            let arr_ref = arr.get();
            for k in 0..arr_ref.array_size() {
                let entry = arr_ref.array_get(k);
                let global = entry.obj_tag() == 0;
                let alpha = entry.field(if global { 0 } else { 1 });
                let key = (idx, alpha.addr());
                if rt.host.exts.cached_keyed_decodes.contains_key(&key) {
                    continue;
                }
                let out = rt.apply_obj(decode_fn.clone().into_obj(), [
                    Obj::scalar(0),
                    alpha.to_owned(),
                    c.clone().into_obj(),
                    Obj::scalar(0),
                ]);
                let mut ok = false;
                if let Ok(out) = out && let Ok(beta) = est_value_obj(rt, out, "zygote image keyed decode") {
                    beta.borrow().lasting();
                    if let Ok(published) = realize::imported_state(rt, beta.borrow(), Ref::scalar(0)) {
                        published.borrow().lasting();
                        rt.host.exts.cached_keyed_decodes.insert(key, State::from(published));
                        ok = true;
                    }
                }
                if !ok {
                    rt.host.exts.unwarmable_keyed_images.insert(m);
                }
            }
        }
    }
    rt.host.exts.warmed_keyed_images.extend(newly_warmed);
    Ok(())
}

fn ensure_zygote_parser_decode<C: Core>(rt: &mut Rt<H<C>>, ctx: &State) -> R<()> {
    const PARSER_EXT: &str = "Lean.Parser.parserExtension";
    if rt.host.exts.zygote_parser_decode.is_some() {
        return Ok(());
    }
    let Some(i) = extension_names(rt)?.into_iter().find_map(|(i, name)| (name == PARSER_EXT).then_some(i)) else {
        return Ok(());
    };
    let Some(descr) = scoped_descr(rt, i)? else { return Ok(()) };
    let decode_fn = State::of(descr.ref_handle().field(2));
    let add_fn = State::of(descr.ref_handle().field(4));
    let mut pstate = if let Some(imports) = rt.host.exts.scoped_imports.get(&i)
        && let Some((_, (s, _))) = imports.states.iter().max_by_key(|&(&k, _)| k)
    {
        s.clone()
    } else {
        let out = lean_rt::calls::scoped_env_extension_mk_initial(rt, lean_rt::typed::Erased, lean_rt::typed::Erased, lean_rt::typed::Erased, descr.clone().into_obj(), lean_rt::typed::Erased)?;
        let template = State::from(est_value_obj(rt, out.erase(), "parser extension initial state")?);
        State::of(template.ref_handle().field(0).field(0).field(0))
    };
    let table = image_entry_table(rt, PARSER_EXT)?;
    for &m in table.present() {
        for private in [false, true] {
            let Some(arr) = table.get(m, private) else { continue };
            let arr_ref = arr.get();
            for k in 0..arr_ref.array_size() {
                let entry = arr_ref.array_get(k);
                let global = entry.obj_tag() == 0;
                let alpha = entry.field(if global { 0 } else { 1 });
                if alpha.obj_tag() == 2 {
                    let out = rt.apply_obj(decode_fn.clone().into_obj(), [
                        pstate.clone().into_obj(),
                        alpha.to_owned(),
                        ctx.clone().into_obj(),
                        Obj::scalar(0),
                    ]);
                    if let Ok(out) = out && let Ok(beta) = est_value_obj(rt, out, "zygote parser category") {
                        if let Ok(next) = rt.apply_obj::<Obj>(add_fn.clone().into_obj(), [pstate.clone().into_obj(), beta]) {
                            pstate = State::from(next);
                        }
                    }
                }
            }
        }
    }
    rt.host.exts.zygote_parser_decode = Some((i, pstate, decode_fn, add_fn));
    Ok(())
}

/// Pre-decode `Lean.Parser.parserExtension` `OLeanEntry.parser` entries exported by restored build module `module`
/// once in the zygote, marking each decoded `Entry` persistent and published so every forked lane reuses it
/// directly without re-evaluating `mkParserOfConstant` (`evalConst` + `compileParserDescr`) per lane.
pub(in crate::elab::lean_meta) fn warm_module_parser_decodes<C: Core>(
    rt: &mut Rt<H<C>>, module: &str, has_parser_entries: bool,
) -> R<bool> {
    const PARSER_EXT: &str = "Lean.Parser.parserExtension";
    if rt.host.exts.lane_mode || crate::build::recovery::in_lane() {
        return Ok(false);
    }
    let Some(&id) = rt.host.exts.artifacts.module_names.ids.get(module) else {
        return Ok(false);
    };
    if rt.host.exts.artifacts.module_entries.get(&id).is_none() {
        if !has_parser_entries {
            return Ok(false);
        }
        ensure_module_entries_by_id(rt, id);
    }
    let Some(ext_id) = rt.host.exts.artifacts.ext_names.get(PARSER_EXT) else {
        return Ok(false);
    };
    let mut arrays: Vec<State> = Vec::new();
    let mut any_needed = false;
    if let Some(parts) = rt.host.exts.artifacts.module_entries.get(&id) {
        for level in [0usize, 2usize] {
            if let Some(arr) = lookup_entry_part(&parts[level], ext_id) {
                let s = State::of(arr);
                let n = s.ref_handle().array_size();
                if n > 0 && arrays.iter().all(|prev| !prev.ref_handle().same(s.ref_handle())) {
                    if !any_needed {
                        for k in 0..n {
                            let entry = arr.array_get(k);
                            let alpha = entry.field(if entry.obj_tag() == 0 { 0 } else { 1 });
                            let tag = alpha.obj_tag();
                            if tag == 2 || (tag == 3 && !rt.host.exts.cached_parser_decodes.contains_key(&alpha.addr())) {
                                any_needed = true;
                                break;
                            }
                        }
                    }
                    arrays.push(s);
                }
            }
        }
    }
    if !any_needed {
        if !warm_module_keyed_decodes(rt, id)? {
            return Ok(false);
        }
        rt.host.exts.envs.clear();
        rt.host.exts.headers.clear();
        rt.host.exts.imported_states.clear();
        rt.host.exts.ordered_entries.clear();
        forget_states(rt);
        rt.host.hs.collect_lasting();
        return Ok(true);
    }
    let module_name = rt.elab().module;
    let env = environment(rt, module_name)?;
    let opts = super::super::options::header(rt)?;
    let ctx = State::from(Obj::ctor(0, [env.into_obj(), opts.erase()], 0));
    ensure_zygote_parser_decode(rt, &ctx)?;
    let Some((_, mut pstate, decode_fn, add_fn)) = rt.host.exts.zygote_parser_decode.clone() else {
        return Ok(false);
    };
    for arr_s in arrays {
        let arr_ref = arr_s.ref_handle();
        for k in 0..arr_ref.array_size() {
            let entry = arr_ref.array_get(k);
            let global = entry.obj_tag() == 0;
            let alpha = entry.field(if global { 0 } else { 1 });
            let alpha_tag = alpha.obj_tag();
            if alpha_tag == 2 {
                // `OLeanEntry.category`: update `pstate.categories` so subsequent parsers see this category.
                let out = rt.apply_obj(decode_fn.clone().into_obj(), [
                    pstate.clone().into_obj(),
                    alpha.to_owned(),
                    ctx.clone().into_obj(),
                    Obj::scalar(0),
                ]);
                if let Ok(out) = out && let Ok(beta) = est_value_obj(rt, out, "zygote parser category") {
                    if let Ok(next) = rt.apply_obj::<Obj>(add_fn.clone().into_obj(), [pstate.clone().into_obj(), beta]) {
                        pstate = State::from(next);
                    }
                }
            } else if alpha_tag == 3 {
                // `OLeanEntry.parser`: decode once and cache persistent/published result by immutable entry address.
                let key = alpha.addr();
                if rt.host.exts.cached_parser_decodes.contains_key(&key) {
                    continue;
                }
                let out = rt.apply_obj(decode_fn.clone().into_obj(), [
                    pstate.clone().into_obj(),
                    alpha.to_owned(),
                    ctx.clone().into_obj(),
                    Obj::scalar(0),
                ]);
                if let Ok(out) = out && let Ok(beta) = est_value_obj(rt, out, "zygote parser decode") {
                    beta.borrow().lasting();
                    if let Ok(published) = realize::imported_state(rt, beta.borrow(), Ref::scalar(0)) {
                        published.borrow().lasting();
                        rt.host.exts.cached_parser_decodes.insert(key, State::from(published));
                    }
                }
            }
        }
    }
    if let Some((_, ref mut saved, _, _)) = rt.host.exts.zygote_parser_decode {
        *saved = pstate;
    }
    let _ = warm_module_keyed_decodes(rt, id)?;
    // Leave no restored module's environment or header cached in the zygote across forks.
    rt.host.exts.envs.clear();
    rt.host.exts.headers.clear();
    rt.host.exts.imported_states.clear();
    rt.host.exts.ordered_entries.clear();
    forget_states(rt);
    rt.host.hs.collect_lasting();
    Ok(true)
}

/// Pre-decode `Lean.KeyedDeclsAttribute` entries exported by a restored build module when its `module_entries`
/// are already loaded in the zygote (adding no extra `Section::Entries` mappings).
fn warm_module_keyed_decodes<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId) -> R<bool> {
    if rt.host.exts.lane_mode || crate::build::recovery::in_lane() {
        return Ok(false);
    }
    if rt.host.exts.artifacts.module_entries.get(&id).is_none() {
        return Ok(false);
    }
    ensure_scoped_descrs(rt)?;
    let Some(keyed_fn) = rt.host.exts.keyed_decls_decode_fn else {
        return Ok(false);
    };
    let mut todo: Vec<(usize, State, Vec<State>)> = Vec::new();
    {
        let Some(parts) = rt.host.exts.artifacts.module_entries.get(&id) else { return Ok(false); };
        let descrs = rt.host.exts.scoped_descrs.as_ref().expect("scoped descriptors");
        for (&idx, (descr, scoped)) in descrs {
            let decode = descr.ref_handle().field(2);
            if !decode.closure_info().is_some_and(|(f, _, _)| f == keyed_fn) {
                continue;
            }
            let Ok(ext_name) = scoped.ref_handle().field(1).field(1).downcast::<lean_rt::views::Name>() else {
                continue;
            };
            let Some(ext_id) = rt.host.exts.artifacts.ext_names.get(&lean_rt::name::to_string(ext_name)) else {
                continue;
            };
            let mut arrays: Vec<State> = Vec::new();
            let mut any = false;
            for level in [0usize, 2usize] {
                if let Some(arr) = lookup_entry_part(&parts[level], ext_id) {
                    let s = State::of(arr);
                    let n = s.ref_handle().array_size();
                    if n > 0 && arrays.iter().all(|prev| !prev.ref_handle().same(s.ref_handle())) {
                        if !any {
                            for k in 0..n {
                                let entry = arr.array_get(k);
                                let alpha = entry.field(if entry.obj_tag() == 0 { 0 } else { 1 });
                                if !rt.host.exts.cached_keyed_decodes.contains_key(&(idx, alpha.addr())) {
                                    any = true;
                                    break;
                                }
                            }
                        }
                        arrays.push(s);
                    }
                }
            }
            if any {
                todo.push((idx, State::of(decode), arrays));
            }
        }
    }
    if todo.is_empty() {
        return Ok(false);
    }
    let module_name = rt.elab().module;
    let env = environment(rt, module_name)?;
    let opts = super::super::options::header(rt)?;
    let ctx = State::from(Obj::ctor(0, [env.into_obj(), opts.erase()], 0));
    let mut warmed = false;
    for (idx, decode_fn, arrays) in todo {
        for arr_s in arrays {
            let arr_ref = arr_s.ref_handle();
            for k in 0..arr_ref.array_size() {
                let entry = arr_ref.array_get(k);
                let alpha = entry.field(if entry.obj_tag() == 0 { 0 } else { 1 });
                let key = (idx, alpha.addr());
                if rt.host.exts.cached_keyed_decodes.contains_key(&key) {
                    continue;
                }
                let out = rt.apply_obj(decode_fn.clone().into_obj(), [
                    Obj::scalar(0),
                    alpha.to_owned(),
                    ctx.clone().into_obj(),
                    Obj::scalar(0),
                ]);
                if let Ok(out) = out && let Ok(beta) = est_value_obj(rt, out, "zygote module keyed decode") {
                    beta.borrow().lasting();
                    if let Ok(published) = realize::imported_state(rt, beta.borrow(), Ref::scalar(0)) {
                        published.borrow().lasting();
                        rt.host.exts.cached_keyed_decodes.insert(key, State::from(published));
                        warmed = true;
                    }
                }
            }
        }
    }
    Ok(warmed)
}

/// Readers with the same ordered dependency images and build-module boundaries use the same
/// extension fold and checkpoints. Its last reader covers every earlier use of that view. Each reader's whole
/// scoped chain, the build's modules included, gives its layers their last readers and the branch points where
/// readers share a fold; the folds of a build module's entries exist once it is built (`plan_project_key`).
fn plan_views(imports: &mut ImportLayers, views: impl IntoIterator<Item = (String, Vec<ImportSource>)>) -> ImportPlan {
    let mut plan = ImportPlan::default();
    let mut last_reader = FxHashMap::default();
    let mut children = FxHashMap::default();
    for (index, (module, chain)) in views.into_iter().enumerate() {
        let reader = index + 1;
        plan.modules.insert(module.clone(), reader);
        let mut layer = 0;
        let (mut sources, mut boundaries) = (Vec::new(), Vec::new());
        for source in chain {
            match source {
                ImportSource::Image(m, private) => sources.push((m, private)),
                ImportSource::Entries(..) => boundaries.push(sources.len()),
            }
            let next = imports.extend(layer, source);
            if children.insert(layer, next).is_some_and(|previous| previous != next) { plan.branches.insert(layer); }
            plan.read(next, reader);
            *plan.remaining_readers.entry(next).or_default() += 1;
            layer = next;
        }
        plan.target_layers.insert(module, layer);
        plan.branches.insert(layer);
        boundaries.dedup();
        last_reader.insert((sources, boundaries), reader);
    }
    let mut unique: Vec<_> = last_reader.into_iter().collect();
    unique.sort_unstable_by_key(|&(_, reader)| reader);
    for ((mut sources, boundaries), reader) in unique {
        plan.boundaries.insert(reader, boundaries);
        plan.scoped_chain(imports, sources.iter().map(|&(m, private)| ImportSource::Image(m, private)), reader);
        sources.sort_unstable_by_key(|&(m, _)| m);
        plan.chain(imports, sources.into_iter().map(|(m, private)| ImportSource::Image(m, private)), reader);
    }
    plan.finished = vec![false; plan.modules.len() + 1];
    plan.low_water = 1;
    plan
}

impl Exts {
    /// Extend a fold with a nonempty array. Immutable entry arrays remain owned by their images
    /// or the build module's exported entries, independently of the cached accumulators.
    pub(super) fn nonempty_entry_key(&mut self, i: usize, parent: usize, entries: Ref<'static>, project: bool) -> usize {
        debug_assert!(entries.array_size() > 0);
        let lookup = (i, parent, entries.addr());
        if self.lane_mode {
            if let Some(&key) = self.entry_key_ids.get(&lookup).or_else(|| self.lane_entry_key_ids.get(&lookup)) {
                return key;
            }
            let key = self.entry_sources.len() + self.lane_entry_sources.len() + 1;
            let depth = if parent == 0 { 1 } else { self.entry_source(parent).2 + 1 };
            self.lane_entry_sources.push((parent, entries, depth));
            self.lane_entry_key_ids.insert(lookup, key);
            if project || self.is_project_entry_key(parent) { self.lane_project_entry_keys.insert(key); }
            return key;
        }
        let next = self.entry_sources.len() + 1;
        let key = *self.entry_key_ids.entry(lookup).or_insert(next);
        if key == next {
            let depth = if parent == 0 { 1 } else { self.entry_sources[parent - 1].2 + 1 };
            self.entry_sources.push((parent, entries, depth));
            if project || self.project_entry_keys.contains(&parent) { self.project_entry_keys.insert(key); }
        }
        key
    }

    /// A build module's entries exist once it is built: the folds of the planned layers that read them (`project`
    /// keys) take their last readers and branch points when extension `i`'s chain first maps layer `layer` to key
    /// `key`, the completed view's when `layer` ends the chain.
    pub(super) fn plan_project_key(&mut self, i: usize, layer: usize, key: usize, view: bool) {
        if self.lane_mode || key == 0 || !self.project_entry_keys.contains(&key) { return; }
        let Some(reader) = self.import_plan.last_reader(layer) else { return };
        let lifetime = &mut self.scoped_imports.get_mut(&i).expect("scoped extension").lifetime;
        if !lifetime.planned { return; }
        let last = lifetime.last.entry(key).or_default();
        *last = (*last).max(reader);
        if view {
            let last = lifetime.finalized_last.entry(key).or_default();
            *last = (*last).max(reader);
        }
        if self.import_plan.branches_at(layer) { lifetime.checkpoints.insert(key); }
    }

    /// Cache roots can die when the build has passed their last reader. Environments saved by Lean code
    /// retain their own states; a cold saved environment can replay its immutable exported entries. Replays
    /// outside the planned chains keep their cache roots only until the next module.
    pub(super) fn advance_import_plan(&mut self, module: &str) {
        // A forked lane builds one module and exits via `_exit`: dropping inherited cached states
        // frees zero physical RAM while CoW-dirtying inherited zygote pages.
        if crate::build::recovery::in_lane() { return; }
        let Some(&reader) = self.import_plan.modules.get(module) else { return };
        let current = if reader < self.import_plan.finished.len() {
            self.import_plan.finished[reader] = true;
            while self.import_plan.low_water < self.import_plan.finished.len()
                && self.import_plan.finished[self.import_plan.low_water]
            {
                self.import_plan.low_water += 1;
            }
            self.import_plan.low_water.min(reader)
        } else {
            reader
        };
        if current <= self.import_plan.current { return; }
        self.import_plan.current = current;
        self.dependency_states.retain(|&(layer, _), _| layer == 0 || self.import_plan.last.get(&layer).is_some_and(|&last| last >= current));
        for imports in self.scoped_imports.values_mut() {
            if !imports.lifetime.planned { continue; }
            imports.states.retain(|key, _| *key == 0 || imports.lifetime.last.get(key).is_some_and(|&last| last >= current));
            imports.simp_inv1.retain(|key, _| imports.states.contains_key(key));
            imports.finalized.retain(|key, _| imports.lifetime.finalized_last.get(key).is_some_and(|&last| last >= current));
        }
    }
}

/// Collapse all planned dependency chains by this extension's nonempty entry arrays. Visibility and empty
/// modules can give different import layers the same entry key, whose lifetime includes every reader.
pub(super) fn plan_scoped<C: Core>(rt: &mut Rt<H<C>>, i: usize, p: Ref<'_>) -> R<()> {
    if rt.host.exts.import_plan.modules.is_empty() { return Ok(()); }
    let name = name_text(p.field(1));
    let mut plan = ScopedPlan { planned: true, ..ScopedPlan::default() };
    let current = rt.host.exts.import_plan.current;
    let mut views = vec![Vec::new(); rt.host.exts.import_plan.modules.len() + 1];
    // Only modules supplying this extension can extend an import fold.
    let rows = rt.host.im.extension_entries(&name).map_err(|e| lean_rt::interp::Trap(e.to_string()))?;
    for (module, arrays) in rows {
        for (side, entries) in arrays.into_iter().enumerate() {
            let Some(entries) = entries.map(Persistent::get) else { continue };
            let Some(readers) = rt.host.exts.import_plan.occurrences.get(&(module, side == 1)) else { continue };
            if readers.last().is_none_or(|&(reader, _)| reader < current) || entries.array_size() == 0 { continue; }
            for &(reader, position) in readers {
                if reader >= current { views[reader].push((position, entries)); }
            }
        }
    }
    let mut children = FxHashMap::default();
    for (reader, entries) in views.iter_mut().enumerate().skip(current.max(1)) {
        let Some(cuts) = rt.host.exts.import_plan.boundaries.get(&reader).cloned() else { continue };
        entries.sort_unstable_by_key(|&(position, _)| position);
        let mut key = 0;
        let mut cuts = cuts.iter().peekable();
        for &(position, entries) in entries.iter() {
            // A build module can add entries here. Its fold branches from the image prefix even when
            // the image-only chains of every planned reader continue identically.
            while cuts.peek().is_some_and(|&&cut| cut <= position) {
                plan.checkpoints.insert(key);
                cuts.next();
            }
            let parent = key;
            key = rt.host.exts.nonempty_entry_key(i, parent, entries, false);
            plan.last.insert(key, reader);
            if let Some(previous) = children.insert(parent, key) && previous != key {
                plan.checkpoints.insert(parent);
            }
        }
        plan.finalized_last.insert(key, reader);
        plan.checkpoints.insert(key);
    }
    rt.host.exts.scoped_imports.get_mut(&i).expect("scoped extension").lifetime = plan;
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;

    #[test]
    fn sparse_layer_keys_preserve_empty_prefixes_and_page_boundaries() {
        let mut keys = LayerKeys::default();
        for (layer, key) in [(0, 0), (255, 7), (256, 11), (1 << 20, 13)] { keys.insert(layer, key); }
        for (layer, key) in [(0, 0), (255, 7), (256, 11), (1 << 20, 13)] { assert_eq!(keys.get(layer), Some(key)); }
        for layer in [1, 254, 257, 1024, (1 << 20) + 1] { assert_eq!(keys.get(layer), None); }
        assert_eq!(keys.pages.iter().flatten().count(), 3);
        keys.insert(255, 0);
        assert_eq!(keys.get(255), Some(0));
        assert_eq!(keys.get(256), Some(11));
    }

    #[test]
    fn repeated_views_share_occurrences_only_with_identical_boundaries() {
        let sources = vec![ImportSource::Image(0, false), ImportSource::Image(1, true)];
        let cut = vec![ImportSource::Image(0, false), ImportSource::Entries(ModuleId(0), false), ImportSource::Image(1, true)];
        let views = [("first".into(), sources.clone()), ("cut".into(), cut), ("last".into(), sources)];
        let mut imports = ImportLayers::default();
        let plan = plan_views(&mut imports, views);
        assert_eq!(plan.modules["first"], 1);
        assert_eq!(plan.occurrences[&(0, false)], [(2, 0), (3, 0)]);
        assert_eq!(plan.occurrences[&(1, true)], [(2, 1), (3, 1)]);
        assert_eq!(plan.boundaries[&2], [1]);
        assert!(plan.boundaries[&3].is_empty());
        assert!(!plan.boundaries.contains_key(&1));
    }

    /// The layers of a build module's entries get the last reader of every chain through them, and the points where
    /// chains part or end are branches.
    #[test]
    fn project_layers_take_their_last_reader_and_branch_points() {
        let (image, project) = (ImportSource::Image(0, false), ImportSource::Entries(ModuleId(0), false));
        let views = [
            ("Project".into(), vec![image]),
            ("Left".into(), vec![image, project, ImportSource::Image(1, false)]),
            ("Right".into(), vec![image, project, ImportSource::Image(2, false)]),
            ("Prefix".into(), vec![image, project]),
        ];
        let mut imports = ImportLayers::default();
        let plan = plan_views(&mut imports, views);
        let first = imports.extend(0, image);
        let shared = imports.extend(first, project);
        let (left, right) = (imports.extend(shared, ImportSource::Image(1, false)), imports.extend(shared, ImportSource::Image(2, false)));
        assert_eq!(plan.last_reader(first), Some(4));
        assert_eq!(plan.last_reader(shared), Some(4));
        assert_eq!((plan.last_reader(left), plan.last_reader(right)), (Some(2), Some(3)));
        assert!(plan.branches_at(shared) && plan.branches_at(first) && plan.branches_at(left) && plan.branches_at(right));
        assert!(!plan.branches_at(0));
    }

    #[test]
    fn last_reader_includes_descendants_and_visibility_branches() {
        let mut imports = ImportLayers::default();
        let mut plan = ImportPlan::default();
        plan.scoped_chain(&mut imports, [ImportSource::Image(0, false), ImportSource::Image(1, false)], 1);
        plan.scoped_chain(&mut imports, [ImportSource::Image(0, false), ImportSource::Image(2, false)], 2);
        plan.scoped_chain(&mut imports, [ImportSource::Image(0, true)], 3);
        let shared = imports.extend(0, ImportSource::Image(0, false));
        let first = imports.extend(shared, ImportSource::Image(1, false));
        let second = imports.extend(shared, ImportSource::Image(2, false));
        let private = imports.extend(0, ImportSource::Image(0, true));
        assert_eq!((plan.last[&shared], plan.last[&first], plan.last[&second], plan.last[&private]), (2, 1, 2, 3));
        assert_eq!(plan.occurrences[&(0, false)], [(1, 0), (2, 0)]);
        assert_eq!(plan.occurrences[&(1, false)], [(1, 1)]);
        assert_eq!(plan.occurrences[&(2, false)], [(2, 1)]);
        assert_eq!(plan.occurrences[&(0, true)], [(3, 0)]);
        let native = plan.chain(&mut imports, [ImportSource::Image(0, false), ImportSource::Image(3, false)], 4);
        assert_eq!(plan.last[&shared], 4);
        assert_eq!(plan.last[&native], 4);
        assert_eq!(plan.occurrences[&(0, false)], [(1, 0), (2, 0)]);
        assert!(!plan.occurrences.contains_key(&(3, false)));
    }

    #[test]
    fn expired_cache_roots_leave_saved_environments_readable() {
        let mut exts = Exts::default();
        exts.import_plan.modules.extend([("first".into(), 1), ("second".into(), 2)]);
        exts.import_plan.last.extend([(1, 1), (2, 2)]);
        let expired = Obj::ctor(0, [Obj::scalar(37)], 0);
        let live = Obj::ctor(0, [Obj::scalar(41)], 0);
        let live_addr = live.borrow().addr();
        let saved = State::of(expired.borrow());
        exts.dependency_states.extend([((1, 0), State::from(expired)), ((2, 0), State::from(live))]);
        let replayed = Obj::ctor(0, [Obj::scalar(43)], 0);
        let saved_replay = State::of(replayed.borrow());
        exts.dependency_states.insert((3, 0), State::from(replayed));
        exts.advance_import_plan("first");
        assert_eq!(exts.dependency_states.len(), 2);
        assert_eq!(saved_replay.ref_handle().field(0).unbox(), 43);
        exts.advance_import_plan("second");
        assert!(!exts.dependency_states.contains_key(&(1, 0)));
        assert_eq!(exts.dependency_states[&(2, 0)].ref_handle().addr(), live_addr);
        assert_eq!(saved.ref_handle().field(0).unbox(), 37);
        exts.dependency_states.clear();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn planned_folds_preserve_import_order_and_saved_states() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut e, |rt| {
                let registered = lean_rt::calls::pexts_ref(rt).unwrap().borrow().get_owned().erase();
                let reg_ref = registered.borrow();
                let p = (0..reg_ref.array_size()).map(|k| reg_ref.array_get(k))
                    .find(|&p| name_text(p.field(1)).ends_with(".Lean.Meta.Grind.symbolPrioExt")).expect("test extension");
                let name = name_text(p.field(1));
                let i = ext_idx(p.field(0));
                let descr = scoped_descr(rt, i).unwrap().expect("scoped descriptor");
                let env_root = environment(rt, Name::ANON).unwrap();
                let opts = lean_rt::calls::options_empty(rt).unwrap().erase();
                let ctx = State::from(Obj::ctor(0, [env_root.into_obj(), opts], 0));
                let entry = |priority| {
                    let symbol = Obj::<lean::Name>::of_str("ImportPlan.symbol").erase();
                    let arr = Obj::array([Obj::ctor(0, [Obj::ctor(0, [symbol, Obj::scalar(priority)], 0)], 0)].into_iter());
                    Persistent::of(arr.persist()).expect("persistent fixture array")
                };
                let (a, b, private_b) = (entry(0), entry(1), entry(2));
                let empty = Persistent::of(Obj::array(std::iter::empty()).persist()).expect("persistent empty array");
                // Use Lean's registered extension, but give the synthetic modules their own
                // directory and table so a cached Lean image cannot supply their entries.
                rt.host.im = Images::new(Vec::new());
                rt.host.exts.image_entry_tables.remove(&name);
                rt.host.exts.module_indices = FxHashMap::from_iter([("A".into(), 0), ("Gap".into(), 1), ("B".into(), 2)]);
                rt.host.im.set_entry_directory(FxHashMap::from_iter([(name.as_str().into(), vec![
                    (0, [Some(a), Some(a)]), (1, [Some(empty), Some(empty)]), (2, [Some(b), Some(private_b)]),
                ])]), Default::default());
                let views = [
                    ("First", vec![("A", false), ("B", false)], vec![a, b]),
                    ("Alias", vec![("A", true), ("Gap", false), ("B", false)], vec![a, b]),
                    ("Reverse", vec![("B", false), ("A", false)], vec![b, a]),
                    ("Private", vec![("A", false), ("B", true)], vec![a, private_b]),
                    ("Last", vec![("A", false)], vec![a]),
                ];
                let planned = views.iter().map(|(module, order, _)| {
                    let mut chain: Vec<_> = order.iter().map(|&(n, private)| ImportSource::Image(rt.host.exts.module_indices[n], private)).collect();
                    if *module == "Reverse" { chain.insert(1, ImportSource::Entries(ModuleId(0), false)); }
                    ((*module).into(), chain)
                }).collect::<Vec<_>>();
                rt.host.exts.import_plan = plan_views(&mut rt.host.exts.imports, planned);
                let table = image_entry_table(rt, &name).unwrap();
                let mut saved: Vec<(State, State)> = Vec::new();
                for (module, order, arrays) in &views {
                    rt.host.exts.advance_import_plan(module);
                    let mut target = 0;
                    for &(module, private) in order {
                        target = rt.host.exts.imports.extend(target, ImportSource::Image(rt.host.exts.module_indices[module], private));
                    }
                    let (got, _) = scoped_state(rt, p, descr.ref_handle(), ctx.ref_handle(), target, true, |_, m, private| {
                        Ok(table.get(m, private).expect("test entries").get())
                    }).unwrap();
                    let entries = Obj::array(arrays.iter().map(|p| p.get().to_owned()));
                    let add = p.field(2).to_owned();
                    let out: Obj = rt.apply_obj(add, [entries, ctx.clone().into_obj(), Obj::scalar(0)]).unwrap();
                    let expected = State::from(est_value_obj(rt, out, "reference import fold").unwrap());
                    assert!(super::super::import_tests::same(got.ref_handle(), expected.ref_handle()));
                    if *module == "Alias" { assert!(got.ref_handle().same(saved[0].0.ref_handle())); }
                    if *module == "Reverse" {
                        let prefix = rt.host.exts.entry_key_ids[&(i, 0, b.get().addr())];
                        assert!(rt.host.exts.scoped_imports[&i].states.contains_key(&prefix));
                    }
                    if *module == "Private" { assert!(!super::super::import_tests::same(got.ref_handle(), saved[0].0.ref_handle())); }
                    saved.push((got, expected));
                }
                assert_eq!(rt.host.exts.scoped_imports[&i].finalized.len(), 1);
                for (got, expected) in saved { assert!(super::super::import_tests::same(got.ref_handle(), expected.ref_handle())); }
            });
        }).unwrap().join().unwrap();
    }
}

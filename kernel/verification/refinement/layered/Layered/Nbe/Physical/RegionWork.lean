import Layered.Nbe.Physical.RegionTrace

/-! # Evacuating the structural graph

A successful work-list traversal builds a sequence that can be installed
in order. Reachability of every queued node is unnecessary for this
direction. A missing dependency cannot give a successful plan index. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

private theorem choice {α : Type} {p : Prop} [Decidable p] {x y : Result α} {out : α}
    (call : (if p then x else y) = ok out) :
    (p ∧ x = ok out) ∨ (¬p ∧ y = ok out) := by
  split at call
  · exact .inl ⟨by assumption, call⟩
  · exact .inr ⟨by assumption, call⟩

/- Select the arms from the equation itself. The first bind opens the popped
pair, then the some branch binds the result of dispatch. Drop the old work
list and the popped item, retaining the tail. The applications in work_trace
check each selected body by definitional equality against the loop. -/
open Lean Meta Elab Term in
local elab "work_arm " arm:ident : term => do
  let c ← getConstInfo ``nbe.region.Engine.evacuate_loop0_loop0_loop0.eq_def
  forallTelescope c.type fun xs t => do
    let body := t.appArg!.consumeMData.appArg!.consumeMData.appArg!
    lambdaTelescope body fun ys first => do
      lambdaTelescope first.consumeMData.appArg! fun _ branch => do
        let work := branch.consumeMData.appFn!.appArg!.consumeMData
        unless work.getAppNumArgs == 5 do throwError "expected the three EvacWork alternatives"
        let some tag := [`val, `env, `subst].idxOf? arm.getId | throwError "unknown work item"
        mkLambdaFVars (xs.extract 1 xs.size ++ ys.extract 1 ys.size) work.getAppArgs[tag+2]!

private noncomputable def visitValue := work_arm val
private noncomputable def visitEnv := work_arm env
private noncomputable def visitSubst := work_arm subst

open Lean Meta Elab Term in
local elab "work_result" : term => do
  forallTelescope (← getConstInfo ``visitValue).type fun _ t => return t.appArg!

private abbrev Step := work_result

/-- After a work item, the generated loop either supplies just the modified
fields or forwards the whole continuation. Both retain the source. -/
private def Next (src : Input) : Step → Prop
  | .inl ⟨items, nats, val_map, env_map, subst_map, _, _, pending_stamps, _, _, s1⟩ =>
    s1 = src.store ∧ Built src items nats val_map env_map subst_map pending_stamps
  | .inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm1, _, _, _, _, _,
  vals_mark, envs_mark, substs_mark, frames, items, nats, val_map, env_map, subst_map, _, _, pending_stamps, _, _,
  s1, _, _, _, _, _, _⟩ =>
    ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ = src ∧ Built src items nats val_map env_map subst_map pending_stamps

private theorem visitValue_next
    {t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 live_root_count
    vals_mark envs_mark substs_mark frames items nats val_map env_map subst_map seen_vals seen_envs pending_stamps
    evacuated_vals s1 pass_roots extra_roots pass collect_stamps root i6 rest x done step}
    (branch : visitValue t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4
    o4 live_root_count vals_mark envs_mark substs_mark frames items nats val_map env_map subst_map seen_vals
    seen_envs pending_stamps evacuated_vals s1 pass_roots extra_roots pass collect_stamps root i6 rest x
    done = ok step)
    (valid : Built ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ items nats val_map env_map subst_map pending_stamps) :
    Next ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ step := by
  unfold visitValue at branch
  cases done with
  | true =>
    obtain ⟨_, cast, branch⟩ := bind_eq_ok branch
    cases Result.ok_injective cast
    rcases choice branch with ⟨_, branch⟩ | ⟨post, branch⟩
    · cases Result.ok_injective branch
      exact ⟨rfl, valid⟩
    · obtain ⟨_, _, branch⟩ := bind_eq_ok branch
      rcases choice branch with ⟨_, branch⟩ | ⟨_, branch⟩
      · cases Result.ok_injective branch
        exact ⟨rfl, valid⟩
      · obtain ⟨_, cast, branch⟩ := bind_eq_ok branch
        cases Result.ok_injective cast
        obtain ⟨slot, read, branch⟩ := bind_eq_ok branch
        obtain ⟨⟨ns, _, ev⟩, copied, branch⟩ := bind_eq_ok branch
        obtain ⟨xs, trace, vals, envs, substs, edges⟩ := valid
        let src : Input := ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩
        have payload : nats.val <+: ns.val ∧ Value src xs ns.val slot.val ev := by
          cases kind : slot.val with
          | Neutral head sp =>
            rw [kind] at copied
            obtain ⟨eh, converted, copied⟩ := bind_eq_ok copied
            have headRel : Head src xs head eh := by
              cases head with
              | Const => cases Result.ok_injective converted; exact .const
              | Local => cases Result.ok_injective converted; exact .localHead
              | Var =>
                obtain ⟨_, ref, converted⟩ := bind_eq_ok converted
                cases Result.ok_injective converted
                exact .var (plan_val_child vals ref)
              | Proj =>
                obtain ⟨_, ref, converted⟩ := bind_eq_ok converted
                cases Result.ok_injective converted
                exact .proj (plan_val_child vals ref)
              | Stuck =>
                obtain ⟨_, ref, converted⟩ := bind_eq_ok converted
                cases Result.ok_injective converted
                exact .stuck (plan_val_child vals ref)
              | Let =>
                obtain ⟨_, refV, converted⟩ := bind_eq_ok converted
                obtain ⟨_, refT, converted⟩ := bind_eq_ok converted
                cases Result.ok_injective converted
                exact .letVal (plan_val_child vals refV) (plan_val_child vals refT)
            simp only [lift, bind_ok] at copied
            obtain ⟨spine, get, copied⟩ := bind_eq_ok copied
            obtain ⟨_, last, copied⟩ := bind_eq_ok copied
            obtain ⟨_, args, copied⟩ := bind_eq_ok copied
            obtain ⟨_, refs, copied⟩ := bind_eq_ok copied
            obtain ⟨rfl, eq⟩ := Prod.mk.inj (Result.ok_injective copied)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
            exact ⟨List.prefix_refl _, .neutral headRel (by
              have hit := vec_index get
              rw [cast_u32_usize_val] at hit
              exact hit) last args (plan_values vals refs)⟩
          | Lam =>
            rw [kind] at copied
            obtain ⟨_, ref, copied⟩ := bind_eq_ok copied
            cases Result.ok_injective copied
            exact ⟨List.prefix_refl _, .lam (plan_env_child envs ref)⟩
          | Pi =>
            rw [kind] at copied
            obtain ⟨_, ref, copied⟩ := bind_eq_ok copied
            cases Result.ok_injective copied
            exact ⟨List.prefix_refl _, .pi (plan_env_child envs ref)⟩
          | LamType =>
            rw [kind] at copied
            obtain ⟨_, dom, copied⟩ := bind_eq_ok copied
            obtain ⟨_, envRef, copied⟩ := bind_eq_ok copied
            cases Result.ok_injective copied
            exact ⟨List.prefix_refl _, .lamType (plan_val_child vals dom) (plan_env_child envs envRef)⟩
          | «Sort» =>
            rw [kind] at copied
            cases Result.ok_injective copied
            exact ⟨List.prefix_refl _, .sort⟩
          | Nat i =>
            rw [kind] at copied
            simp only [lift, bind_ok] at copied
            obtain ⟨n, get, copied⟩ := bind_eq_ok copied
            obtain ⟨_, pushed, copied⟩ := bind_eq_ok copied
            cases Result.ok_injective copied
            have hit := vec_index get
            rw [cast_u32_usize_val] at hit
            refine ⟨⟨_, (vec_push pushed).symm⟩, .nat hit ?_⟩
            rw [vec_push pushed]
            simp [alloc.vec.Vec.len]
          | Str =>
            rw [kind] at copied
            cases Result.ok_injective copied
            exact ⟨List.prefix_refl _, .str⟩
          | Unused => simp [kind] at copied
        obtain ⟨_, cast, branch⟩ := bind_eq_ok branch
        cases Result.ok_injective cast
        obtain ⟨_, read', branch⟩ := bind_eq_ok branch
        rw [read] at read'
        cases Result.ok_injective read'
        obtain ⟨_, stuck, branch⟩ := bind_eq_ok branch
        obtain ⟨more, pushed, branch⟩ := bind_eq_ok branch
        obtain ⟨⟨_, updated⟩, indexed, branch⟩ := bind_eq_ok branch
        obtain ⟨_, _, branch⟩ := bind_eq_ok branch
        cases Result.ok_injective branch
        have hit := vec_index read
        rw [cast_u32_usize_val] at hit
        obtain ⟨values, environments, substitutions⟩ := append_indices vals envs substs (.value x)
        have pos : (alloc.vec.Vec.len items).val = xs.length := by simpa [alloc.vec.Vec.len] using trace.length.symm
        have added := values.insert (last_source pos (.value x)) indexed
        refine ⟨rfl, ?_⟩
        refine ⟨xs ++ [.value x], ?_, added, environments, substitutions, edges⟩
        rw [vec_push pushed]
        exact (trace.mono payload.1).append (.val post hit payload.2 stuck)
  | false =>
    obtain ⟨_, _, branch⟩ := bind_eq_ok branch
    rcases choice branch with ⟨_, branch⟩ | ⟨post, branch⟩
    · cases Result.ok_injective branch
      exact ⟨rfl, valid⟩
    obtain ⟨⟨_, _⟩, _, branch⟩ := bind_eq_ok branch
    rcases choice branch with ⟨_, branch⟩ | ⟨post, branch⟩
    · cases Result.ok_injective branch
      exact ⟨rfl, valid⟩
    obtain ⟨_, _, branch⟩ := bind_eq_ok branch
    obtain ⟨_, cast, branch⟩ := bind_eq_ok branch
    cases Result.ok_injective cast
    obtain ⟨slot, read, branch⟩ := bind_eq_ok branch
    obtain ⟨⟨_, more⟩, added, branch⟩ := bind_eq_ok branch
    obtain ⟨_, _, branch⟩ := bind_eq_ok branch
    obtain ⟨_, _, branch⟩ := bind_eq_ok branch
    cases Result.ok_injective branch
    refine ⟨rfl, ?_⟩
    obtain ⟨xs, tr, vals, envs, substs, old⟩ := valid
    refine ⟨xs, tr, vals, envs, substs, ?_⟩
    split at added
    · obtain ⟨_, updated, added⟩ := bind_eq_ok added
      cases Result.ok_injective added
      split at updated
      · rename_i live
        intro pair mem
        rw [vec_push updated, List.mem_append, List.mem_singleton] at mem
        rcases mem with prev | rfl
        · exact old _ prev
        have hit := vec_index read
        rw [cast_u32_usize_val] at hit
        exact ⟨slot, hit, by simpa using live, rfl⟩
      · cases Result.ok_injective updated
        exact old
    · cases Result.ok_injective added
      exact old

private theorem visitSubst_next
    {t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 live_root_count
    vals_mark envs_mark substs_mark frames items nats val_map env_map subst_map seen_vals seen_envs pending_stamps
    evacuated_vals s1 pass_roots extra_roots pass collect_stamps root i6 rest sid step}
    (branch : visitSubst t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4
    o4 live_root_count vals_mark envs_mark substs_mark frames items nats val_map env_map subst_map seen_vals
    seen_envs pending_stamps evacuated_vals s1 pass_roots extra_roots pass collect_stamps root i6 rest sid =
    ok step)
    (valid : Built ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ items nats val_map env_map subst_map pending_stamps) :
    Next ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ step := by
  unfold visitSubst at branch
  obtain ⟨_, cast, branch⟩ := bind_eq_ok branch
  cases Result.ok_injective cast
  rcases choice branch with ⟨_, branch⟩ | ⟨post, branch⟩
  · cases Result.ok_injective branch
    exact ⟨rfl, valid⟩
  obtain ⟨_, _, branch⟩ := bind_eq_ok branch
  rcases choice branch with ⟨_, branch⟩ | ⟨_, branch⟩
  · cases Result.ok_injective branch
    exact ⟨rfl, valid⟩
  obtain ⟨_, cast, branch⟩ := bind_eq_ok branch
  cases Result.ok_injective cast
  obtain ⟨sb, read, branch⟩ := bind_eq_ok branch
  obtain ⟨found, get, branch⟩ := bind_eq_ok branch
  obtain ⟨key, required, branch⟩ := bind_eq_ok branch
  obtain ⟨_, cloned, branch⟩ := bind_eq_ok branch
  cases Result.ok_injective cloned
  obtain ⟨_, pushed, branch⟩ := bind_eq_ok branch
  obtain ⟨⟨_, _⟩, indexed, branch⟩ := bind_eq_ok branch
  obtain ⟨_, _, branch⟩ := bind_eq_ok branch
  obtain ⟨xs, tr, vals, envs, substs, edges⟩ := valid
  have hit := vec_index read
  rw [cast_u32_usize_val] at hit
  have member : (sid, key) ∈ hm1.contents.entries := by
    cases found with
    | none => simp [core.option.Option.expect, ofOption] at required
    | some z =>
      cases Result.ok_injective required
      have spec := KernelModel.map_get_spec core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 id borrow_spec_u32 hm1 sid
      rw [get, WP.spec_ok] at spec
      obtain ⟨⟨k, _⟩, found, rfl⟩ := Option.map_eq_some_iff.mp spec.symm
      have eq : k = sid := by simpa using List.find?_some found
      exact eq ▸ List.mem_of_find?_eq_some found
  let src := Source.substitution sid sb.root
  obtain ⟨vs, es, ss⟩ := append_indices vals envs substs src
  have pos : (alloc.vec.Vec.len items).val = xs.length := by simpa [alloc.vec.Vec.len] using tr.length.symm
  have next := tr.append (.subst post hit member)
  rw [← vec_push pushed] at next
  have indexed' := ss.insert ⟨sb.root, last_source pos src⟩ indexed
  rcases choice branch with ⟨_, branch⟩ | ⟨_, branch⟩
  · obtain ⟨⟨_, _⟩, inserted, branch⟩ := bind_eq_ok branch
    cases Result.ok_injective branch
    refine ⟨rfl, ?_⟩
    exact ⟨_, next, vs, es.insert (.inr ⟨sid, last_source pos src⟩) inserted, indexed', edges⟩
  · cases Result.ok_injective branch
    refine ⟨rfl, ?_⟩
    exact ⟨_, next, vs, es, indexed', edges⟩


private theorem visitEnv_emit
    {t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 live_root_count
    vals_mark envs_mark substs_mark frames items nats val_map env_map subst_map seen_vals seen_envs pending_stamps
    evacuated_vals s1 pass_roots extra_roots pass collect_stamps root i6 rest x step}
    (branch : visitEnv t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4
    live_root_count vals_mark envs_mark substs_mark frames items nats val_map env_map subst_map seen_vals seen_envs
    pending_stamps evacuated_vals s1 pass_roots extra_roots pass collect_stamps root i6 rest x true = ok
    step)
    (valid : Built ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ items nats val_map env_map subst_map pending_stamps) :
    Next ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ step := by
  unfold visitEnv at branch
  obtain ⟨_, cast, branch⟩ := bind_eq_ok branch
  cases Result.ok_injective cast
  rcases choice branch with ⟨_, branch⟩ | ⟨post, branch⟩
  · cases Result.ok_injective branch
    exact ⟨rfl, valid⟩
  obtain ⟨_, _, branch⟩ := bind_eq_ok branch
  rcases choice branch with ⟨_, branch⟩ | ⟨_, branch⟩
  · cases Result.ok_injective branch
    exact ⟨rfl, valid⟩
  obtain ⟨_, cast, branch⟩ := bind_eq_ok branch
  cases Result.ok_injective cast
  obtain ⟨node, read, branch⟩ := bind_eq_ok branch
  obtain ⟨⟨_, sr⟩, subst, branch⟩ := bind_eq_ok branch
  obtain ⟨isCons, kind, branch⟩ := bind_eq_ok branch
  obtain ⟨item, copied, branch⟩ := bind_eq_ok branch
  obtain ⟨_, pushed, branch⟩ := bind_eq_ok branch
  obtain ⟨⟨_, _⟩, indexed, branch⟩ := bind_eq_ok branch
  cases Result.ok_injective branch
  obtain ⟨xs, tr, vals, envs, substs, edges⟩ := valid
  have link : PlannedSubst substs_mark xs node.subst sr := by
    split at subst
    · cases Result.ok_injective subst
      assumption
    · obtain ⟨_, cast, subst⟩ := bind_eq_ok subst
      cases Result.ok_injective cast
      obtain ⟨_, plan, subst⟩ := bind_eq_ok subst
      cases Result.ok_injective subst
      split at plan
      · cases Result.ok_injective plan
        exact ⟨by assumption, rfl⟩
      · obtain ⟨_, found, plan⟩ := bind_eq_ok plan
        cases Result.ok_injective plan
        exact substs _ _ (plan_index_mem found)
  let src : Input := ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩
  have payload : Env src xs x node sr item := by
    cases isCons
    · obtain ⟨dense, layout, copied⟩ := bind_eq_ok copied
      cases dense
      · obtain ⟨single, power, copied⟩ := bind_eq_ok copied
        obtain ⟨refs, cells, copied⟩ := bind_eq_ok copied
        obtain ⟨_, _, copied⟩ := bind_eq_ok copied
        obtain ⟨found, lookup, copied⟩ := bind_eq_ok copied
        have indexed : core.option.Option.is_some found = true → EnvIndexHas frames x := by
          intro someHit
          cases found with
          | none => cases someHit
          | some f =>
            obtain ⟨mem, eq⟩ := id_index_get_spec envIdCodec _ lookup
            have same : f = x := by
              change nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq f x = ok true at eq
              unfold nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq at eq
              exact of_decide_eq_true (Result.ok_injective eq)
            exact same ▸ mem
        obtain ⟨_, parent, copied⟩ := bind_eq_ok copied
        cases Result.ok_injective copied
        refine .pruned kind layout (plan_env_ref envs parent) ?_ indexed
        cases single
        · rw [ite_eq_right (by decide : ¬ false = true)] at cells
          rcases choice cells with ⟨nonzero, cells⟩ | ⟨zero, cells⟩
          · simp only [lift, bind_ok] at cells
            obtain ⟨_, start, cells⟩ := bind_eq_ok cells
            obtain ⟨_, count, cells⟩ := bind_eq_ok cells
            obtain ⟨_, args, cells⟩ := bind_eq_ok cells
            exact .packed power (by simpa using nonzero) count ⟨_, _, start, args, plan_values vals cells⟩
          · cases Result.ok_injective cells
            exact .empty (by apply UScalar.eq_of_val_eq; simpa using zero) rfl
        · obtain ⟨_, ref, cells⟩ := bind_eq_ok cells
          obtain ⟨_, cast, cells⟩ := bind_eq_ok cells
          cases Result.ok_injective cast
          cases Result.ok_injective cells
          exact .single power (plan_val_ref vals ref) rfl
      · simp only [lift, bind_ok] at copied
        obtain ⟨_, start, copied⟩ := bind_eq_ok copied
        obtain ⟨_, args, copied⟩ := bind_eq_ok copied
        obtain ⟨_, refs, copied⟩ := bind_eq_ok copied
        cases Result.ok_injective copied
        exact .dense kind layout ⟨_, _, start, args, plan_values vals refs⟩
    · obtain ⟨_, er, copied⟩ := bind_eq_ok copied
      obtain ⟨_, vr, copied⟩ := bind_eq_ok copied
      cases Result.ok_injective copied
      exact .cons kind (plan_env_ref envs er) (plan_val_ref vals vr)
  have hit := vec_index read
  rw [cast_u32_usize_val] at hit
  obtain ⟨vs, es, ss⟩ := append_indices vals envs substs (.environment x)
  have pos : (alloc.vec.Vec.len items).val = xs.length := by simpa [alloc.vec.Vec.len] using tr.length.symm
  refine ⟨rfl, xs ++ [.environment x], ?_, vs, es.insert (.inl (last_source pos _)) indexed, ss, edges⟩
  rw [vec_push pushed]
  exact tr.append (.env post hit link payload)

/-- Scanning schedules dependencies and updates the seen set. Only the emission
pass appends entries to the copy plan. -/
private theorem visitEnv_scan
    {t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 live_root_count
    vals_mark envs_mark substs_mark frames items nats val_map env_map subst_map seen_vals seen_envs pending_stamps
    evacuated_vals s1 pass_roots extra_roots pass collect_stamps root i6 rest x step}
    (branch : visitEnv t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4
    live_root_count vals_mark envs_mark substs_mark frames items nats val_map env_map subst_map seen_vals seen_envs
    pending_stamps evacuated_vals s1 pass_roots extra_roots pass collect_stamps root i6 rest x false = ok
    step)
    (valid : Built ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ items nats val_map env_map subst_map pending_stamps) :
    Next ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ step := by
  unfold visitEnv at branch
  obtain ⟨_, _, branch⟩ := bind_eq_ok branch
  obtain ⟨_, scan, branch⟩ := bind_eq_ok branch
  rcases choice scan with ⟨_, scan⟩ | ⟨_, scan⟩
  · cases Result.ok_injective scan
    cases Result.ok_injective branch
    exact ⟨rfl, valid⟩
  obtain ⟨⟨_, _⟩, _, scan⟩ := bind_eq_ok scan
  rcases choice scan with ⟨_, scan⟩ | ⟨_, scan⟩
  · cases Result.ok_injective scan
    cases Result.ok_injective branch
    exact ⟨rfl, valid⟩
  obtain ⟨_, _, scan⟩ := bind_eq_ok scan
  obtain ⟨_, _, scan⟩ := bind_eq_ok scan
  obtain ⟨_, _, scan⟩ := bind_eq_ok scan
  obtain ⟨alt, dispatch, scan⟩ := bind_eq_ok scan
  rcases alt with ⟨_, _, node⟩ | ⟨_, _, after⟩
  · obtain ⟨_, _, scan⟩ := bind_eq_ok scan
    obtain ⟨_, _, scan⟩ := bind_eq_ok scan
    obtain ⟨_, _, scan⟩ := bind_eq_ok scan
    rcases choice scan with ⟨_, scan⟩ | ⟨_, scan⟩
    · obtain ⟨_, _, scan⟩ := bind_eq_ok scan
      obtain ⟨_, _, scan⟩ := bind_eq_ok scan
      obtain ⟨_, _, scan⟩ := bind_eq_ok scan
      rcases choice scan with ⟨_, scan⟩ | ⟨_, scan⟩
      · obtain ⟨_, _, scan⟩ := bind_eq_ok scan
        rcases choice scan with ⟨_, scan⟩ | ⟨_, scan⟩
        · cases Result.ok_injective scan
          cases Result.ok_injective branch
          exact ⟨rfl, valid⟩
        obtain ⟨_, _, scan⟩ := bind_eq_ok scan
        cases Result.ok_injective scan
        cases Result.ok_injective branch
        exact ⟨rfl, valid⟩
      cases Result.ok_injective scan
      cases Result.ok_injective branch
      exact ⟨rfl, valid⟩
    obtain ⟨_, _, scan⟩ := bind_eq_ok scan
    rcases choice scan with ⟨_, scan⟩ | ⟨_, scan⟩
    · obtain ⟨_, _, scan⟩ := bind_eq_ok scan
      iterate 5 obtain ⟨_, _, scan⟩ := bind_eq_ok scan
      obtain ⟨⟨_, _⟩, copied, scan⟩ := bind_eq_ok scan
      cases dense_store _ _ _ _ copied
      cases Result.ok_injective scan
      cases Result.ok_injective branch
      exact ⟨rfl, valid⟩
    obtain ⟨_, _, scan⟩ := bind_eq_ok scan
    obtain ⟨⟨_, _⟩, _, scan⟩ := bind_eq_ok scan
    obtain ⟨_, _, scan⟩ := bind_eq_ok scan
    rcases choice scan with ⟨_, scan⟩ | ⟨_, scan⟩
    · obtain ⟨_, _, scan⟩ := bind_eq_ok scan
      rcases choice scan with ⟨_, scan⟩ | ⟨_, scan⟩
      · obtain ⟨_, _, scan⟩ := bind_eq_ok scan
        rcases choice scan with ⟨_, scan⟩ | ⟨_, scan⟩
        · cases Result.ok_injective scan
          cases Result.ok_injective branch
          exact ⟨rfl, valid⟩
        obtain ⟨_, _, scan⟩ := bind_eq_ok scan
        cases Result.ok_injective scan
        cases Result.ok_injective branch
        exact ⟨rfl, valid⟩
      cases Result.ok_injective scan
      cases Result.ok_injective branch
      exact ⟨rfl, valid⟩
    rcases choice scan with ⟨_, scan⟩ | ⟨_, scan⟩
    · obtain ⟨_, _, scan⟩ := bind_eq_ok scan
      iterate 6 obtain ⟨_, _, scan⟩ := bind_eq_ok scan
      obtain ⟨⟨_, _⟩, copied, scan⟩ := bind_eq_ok scan
      cases pruned_store _ _ _ _ copied
      cases Result.ok_injective scan
      cases Result.ok_injective branch
      exact ⟨rfl, valid⟩
    cases Result.ok_injective scan
    cases Result.ok_injective branch
    exact ⟨rfl, valid⟩
  · have eq : after = s1 := by
      rcases choice dispatch with ⟨_, dispatch⟩ | ⟨_, dispatch⟩
      · split at dispatch
        · split at dispatch
          · obtain ⟨_, _, dispatch⟩ := bind_eq_ok dispatch
            cases Result.ok_injective dispatch
            rfl
          · cases Result.ok_injective dispatch
        · cases Result.ok_injective dispatch
      · cases Result.ok_injective dispatch
    cases eq
    cases Result.ok_injective scan
    cases Result.ok_injective branch
    exact ⟨rfl, valid⟩

private theorem work_trace :
    ∀ work t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4
    live_root_count vals_mark envs_mark substs_mark frames items nats val_map env_map subst_map seen_vals
    seen_envs pending_stamps evacuated_vals s1 pass_roots extra_roots pass collect_stamps root i6 out,
      nbe.region.Engine.evacuate_loop0_loop0_loop0 work t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a
      b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 live_root_count vals_mark envs_mark substs_mark frames items nats val_map
      env_map subst_map seen_vals seen_envs pending_stamps evacuated_vals s1 pass_roots extra_roots pass
      collect_stamps root i6 = ok out →
      Built ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ items nats val_map env_map subst_map pending_stamps →
      out.2.2.2.2.2.2.2.2.2.2 = s1 ∧
      Built ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ out.1 out.2.1 out.2.2.1
        out.2.2.2.1 out.2.2.2.2.1 out.2.2.2.2.2.2.2.1 := by
  partial_induct nbe.region.Engine.evacuate_loop0_loop0_loop0
  intro loop ih work t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4
    live_root_count vals_mark envs_mark substs_mark frames items nats val_map env_map subst_map seen_vals seen_envs
    pending_stamps evacuated_vals s1 pass_roots extra_roots pass collect_stamps root i6 out call valid
  dsimp only at call
  obtain ⟨⟨item, rest⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    cases Result.ok_injective call
    exact ⟨rfl, valid⟩
  | some item =>
    obtain ⟨step, branch, resume⟩ := bind_eq_ok call
    have next : Next ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ step := by
      cases item with
      | Val x done => exact visitValue_next branch valid
      | Env x done =>
        cases done
        · exact visitEnv_scan branch valid
        · exact visitEnv_emit branch valid
      | Subst sid => exact visitSubst_next branch valid
    rcases step with
      ⟨next_items, next_nats, next_val_map, next_env_map, next_subst_map, next_seen_vals, next_seen_envs,
      next_pending_stamps, next_rest, next_evacuated_vals, next_s1⟩ |
      ⟨next_t, next_s, next_v, next_v1, next_v2, next_t1, next_t2, next_v3, next_i, next_b, next_k, next_o, next_b1,
      next_n, next_o1, next_i1, next_i2, next_i3, next_b2, next_a, next_b3, next_i4, next_v4, next_i5, next_o2, next_hm,
      next_hm1, next_hm2, next_o3, next_b4, next_o4, next_live_root_count, next_vals_mark, next_envs_mark,
      next_substs_mark, next_frames, next_items, next_nats, next_val_map, next_env_map, next_subst_map, next_seen_vals,
      next_seen_envs, next_pending_stamps, next_rest, next_evacuated_vals, next_s1, next_pass_roots,
      next_extra_roots, next_pass, next_collect_stamps, next_root, next_i6⟩
    · obtain ⟨rfl, updated⟩ := next
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ resume updated
    · obtain ⟨eq, updated⟩ := next
      cases eq
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ resume updated

private theorem pass_trace
    {t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 live_root_count
    vals_mark envs_mark substs_mark frames extra_roots pass collect_stamps} :
    ∀ pass_roots items nats val_map env_map subst_map seen_vals seen_envs pending_stamps work
    evacuated_vals s1 out,
      nbe.region.Engine.evacuate_loop0_loop0 pass_roots t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a
      b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 live_root_count vals_mark envs_mark substs_mark frames items nats val_map
      env_map subst_map seen_vals seen_envs pending_stamps work evacuated_vals s1 extra_roots pass
      collect_stamps = ok out →
      Built ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ items nats val_map env_map subst_map pending_stamps →
      out.2.2.2.2.2.2.2.2.2.2.1 = s1 ∧
      Built ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ out.1 out.2.1 out.2.2.1
        out.2.2.2.1 out.2.2.2.2.1 out.2.2.2.2.2.2.2.1 := by
  partial_induct nbe.region.Engine.evacuate_loop0_loop0
  intro loop ih pass_roots items nats val_map env_map subst_map seen_vals seen_envs pending_stamps work
    evacuated_vals s1 out call valid
  dsimp only at call
  obtain ⟨⟨item, _⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    cases Result.ok_injective call
    exact ⟨rfl, valid⟩
  | some root =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ call valid
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ call valid
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, visit, resumed⟩ := bind_eq_ok call
    obtain ⟨eq, next⟩ := work_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ visit valid
    cases eq
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ resumed next

private theorem passes_trace
    {t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 live_root_count
    vals_mark envs_mark substs_mark frames} :
    ∀ items nats val_map env_map subst_map seen_vals seen_envs pending_stamps work evacuated_vals s1
    pass_roots extra_roots pass out,
      nbe.region.Engine.evacuate_loop0 t s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm
      hm1 hm2 o3 b4 o4 live_root_count vals_mark envs_mark substs_mark frames items nats val_map env_map subst_map
      seen_vals seen_envs pending_stamps work evacuated_vals s1 pass_roots extra_roots pass = ok out →
      Built ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩ items nats val_map env_map subst_map pending_stamps →
      ∃ envs substs, Built ⟨s1, hm1, vals_mark, envs_mark, substs_mark, frames⟩
        out.1 out.2.1 out.2.2.1 envs substs out.2.2.2.1 := by
  partial_induct nbe.region.Engine.evacuate_loop0
  intro loop ih items nats val_map env_map subst_map seen_vals seen_envs pending_stamps work evacuated_vals
    s1 pass_roots extra_roots pass out call valid
  dsimp only at call
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, visit, resumed⟩ := bind_eq_ok call
  obtain ⟨eq, next⟩ := pass_trace _ _ _ _ _ _ _ _ _ _ _ _ _ visit valid
  cases eq
  obtain ⟨_, phase, call⟩ := bind_eq_ok resumed
  split at phase
  · obtain ⟨_, _, phase⟩ := bind_eq_ok phase
    obtain ⟨_, _, phase⟩ := bind_eq_ok phase
    cases Result.ok_injective phase
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call next
  split at phase
  · obtain ⟨⟨_, _⟩, _, phase⟩ := bind_eq_ok phase
    cases Result.ok_injective phase
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call next
  cases Result.ok_injective phase
  cases Result.ok_injective call
  exact ⟨_, _, next⟩

private theorem default_index {r : U32 → Usize → Prop} {m : Index}
    (init : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 Usize
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok m) :
    Indexed r m := by
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at init
  obtain ⟨_, _, init⟩ := bind_eq_ok init
  cases Result.ok_injective init
  intro _ _ mem
  cases mem

/-- All recorded references and all delayed stamps are backed by source slots. -/
theorem evacuate_trace {e roots live vm em sm frames p}
    (call : nbe.region.Engine.evacuate e roots live vm em sm frames = ok p) :
    let src : Input := ⟨e.s, e.region_subst_keys, vm, em, sm, frames⟩
    ∃ xs, Trace src p.nats.val [] p.items.val xs ∧
      List.Forall₂ (Planned vm (ValueAt xs)) roots.val p.root_refs.val ∧
      ∀ pair ∈ p.whnf_stamps.val, Stamp vm (ValueAt xs) (Edge src) pair := by
  unfold nbe.region.Engine.evacuate at call
  obtain ⟨_, vals, call⟩ := bind_eq_ok call
  obtain ⟨_, envs, call⟩ := bind_eq_ok call
  obtain ⟨_, substs, call⟩ := bind_eq_ok call
  iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _, _, _, _⟩, visit, call⟩ := bind_eq_ok call
  obtain ⟨_, _, xs, tr, index, _, _, pending⟩ := passes_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ visit
    ⟨[], .done, default_index vals, default_index envs, default_index substs, by intro _ mem; cases mem⟩
  obtain ⟨_, iter, call⟩ := bind_eq_ok call
  obtain ⟨_, stamps, call⟩ := bind_eq_ok call
  obtain ⟨_, refs, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  cases Result.ok_injective iter
  exact ⟨xs, tr, plan_values index refs, plan_stamps (edge := Edge _) index _ _ _ stamps pending
    (by intro _ mem; cases mem)⟩

end Layered.Nbe.Physical.Region

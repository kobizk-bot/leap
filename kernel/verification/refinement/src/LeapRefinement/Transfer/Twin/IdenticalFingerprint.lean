module

public import LeapRefinement.Terms.Store
public import LeapRefinement.Transfer.Twin.ArtifactEncode
public import LeapRefinement.Transfer.Twin.Env
public import LeapRefinement.Transfer.Twin.ScopeBackendM4

/-! Transfers for the fingerprints used by the identical-declaration check. -/

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

private abbrev FingerprintNameRead (c : PureClosures) (o : Option InputId) (ev : env.Environment) :=
  ∀ {n q rest key}, AllReplies (LegalReply c o) q →
    (Twin.Body.Kernel.env.Environment.name_key ev n).eval
      (Twin.Body.Kernel.env.Environment.name_key ev n).entry q = ok (key, rest) →
    ev.name_key n = ok key

-- The round reduces the cases of the generated name-key dispatch.
private theorem fingerprint_name_loop_src_aux {c : PureClosures} {o : Option InputId}
    {todo : alloc.vec.Vec (U32 × Bool)} {fp : declaration.identical.Fingerprints}
    {ev : env.Environment} {root : U32}
    {q rest : Cursor pureSignature} {out : declaration.identical.Fingerprints}
    (read : FingerprintNameRead c o ev) (hq : AllReplies (LegalReply c o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Fingerprints.name_loop todo fp ev root).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.name_loop todo fp ev root).entry q =
        ok (out, rest)) :
    fp.name_loop todo ev root = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Fingerprints.name_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : alloc.vec.Vec (U32 × Bool) × declaration.identical.Fingerprints × env.Environment × U32)
      (q : Cursor pureSignature) (out : declaration.identical.Fingerprints) (_ : Cursor pureSignature) =>
        FingerprintNameRead c o p.2.2.1 → AllReplies (LegalReply c o) q →
          declaration.identical.Fingerprints.name_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok out)
    _ ?_ () (todo, fp, ev, root) q out rest h read hq
  intro _ ⟨pending, self, ev, keyRoot⟩ cc ih cursor out tail run read legal
  obtain ⟨⟨task, remaining⟩, popRun, run⟩ := bind_lift_ok run
  rw [declaration.identical.Fingerprints.name_loop, popRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases task with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some pair =>
    rcases pair with ⟨nm, ready⟩
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨seen, seenRun, run⟩ := bind_lift_ok run
    rw [seenRun, bind_ok]
    by_cases cached : seen = true
    · rw [dite_eq_left cached] at run
      obtain ⟨_, eq, run⟩ := bind_lift_ok run
      cases Result.ok_injective eq
      rw [ite_eq_left cached, bind_ok]
      exact ih () (remaining, self, ev, keyRoot) _ _ _ (MBody.evalWith_call_ok run) read legal
    · rw [dite_eq_right cached] at run
      obtain ⟨next, mid, body, run⟩ := MBody.evalWith_bind_ok run
      obtain ⟨key, afterRead, keyRun, body⟩ := bind_body_ok body
      obtain ⟨stage, sameCursor⟩ := MBody.evalWith_lift_ok body
      subst mid
      rw [ite_eq_right cached, read legal keyRun, bind_ok, stage, bind_ok]
      have legalAfter : AllReplies (LegalReply c o) afterRead := by
        obtain ⟨_, rfl⟩ := body_prefix _ _ keyRun
        exact allReplies_suffix legal
      cases next with
      | inl pending' =>
        exact ih () (pending', self, ev, keyRoot) _ _ _ (MBody.evalWith_call_ok run) read legalAfter
      | inr next =>
        rcases next with ⟨new, ev', root', pending'⟩
        have sameEnv : ev' = ev := by
          clear * - stage
          cases key <;> cases ready
          all_goals simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at stage
          all_goals try (obtain ⟨_, _, stage⟩ := bind_eq_ok stage
                         obtain ⟨_, _, stage⟩ := bind_eq_ok stage
                         cases Result.ok_injective stage
                         rfl)
          case Str.false | Num.false =>
            obtain ⟨_, pushed, stage⟩ := bind_eq_ok stage
            obtain ⟨_, _, pushed⟩ := bind_eq_ok pushed
            obtain ⟨_, _, pushed⟩ := bind_eq_ok pushed
            cases Result.ok_injective pushed
            cases Result.ok_injective stage
        subst ev'
        simp only [Aeneas.Std.uncurry_apply_pair]
        exact ih () (pending', new, ev, root') _ _ _ (MBody.evalWith_call_ok run) read legalAfter

private theorem fingerprint_name_src_aux {c : PureClosures} {o : Option InputId}
    {fp : declaration.identical.Fingerprints} {ev : env.Environment} {root : U32}
    {q rest : Cursor pureSignature} {out : U128 × declaration.identical.Fingerprints}
    (read : FingerprintNameRead c o ev) (hq : AllReplies (LegalReply c o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Fingerprints.name fp ev root).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.name fp ev root).entry q = ok (out, rest)) :
    fp.name ev root = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Fingerprints.name.eq_body] at h
  unfold declaration.identical.Fingerprints.name
  obtain ⟨_, sliceRun, run⟩ := body_bind_lift_ok h
  obtain ⟨_, _, loopRun, run⟩ := body_bind_ok run
  rw [sliceRun, bind_ok]
  dsimp only
  rw [fingerprint_name_loop_src_aux read hq loopRun, bind_ok]
  exact (body_lift_ok run).1

private noncomputable abbrev fingerprintLevelRead (terms : term.Terms) (i : Usize) :=
  Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Twin.Bodies.L000_4
    terms.u.levels i

private abbrev FingerprintLevelRead (cl : PureClosures) (o : Option InputId) (terms : term.Terms) :=
  ∀ {i q rest value}, AllReplies (LegalReply cl o) q →
    (fingerprintLevelRead terms i).eval (fingerprintLevelRead terms i).entry q = ok (value, rest) →
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord terms.u.levels i = ok value

-- The round reduces the cases of the generated universe dispatch.
private theorem fingerprint_level_loop_src_aux {cl : PureClosures} {o : Option InputId}
    {todo : alloc.vec.Vec (U32 × Bool)} {fp : declaration.identical.Fingerprints}
    {terms : term.Terms} {ev : env.Environment}
    {q rest : Cursor pureSignature} {out : declaration.identical.Fingerprints}
    (read : FingerprintLevelRead cl o terms) (readName : FingerprintNameRead cl o ev)
    (hq : AllReplies (LegalReply cl o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Fingerprints.level_loop todo fp terms ev).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.level_loop todo fp terms ev).entry q =
        ok (out, rest)) :
    fp.level_loop todo terms ev = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Fingerprints.level_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : alloc.vec.Vec (U32 × Bool) × declaration.identical.Fingerprints × term.Terms × env.Environment)
      (q : Cursor pureSignature) (out : declaration.identical.Fingerprints) (_ : Cursor pureSignature) =>
        FingerprintLevelRead cl o p.2.2.1 → FingerprintNameRead cl o p.2.2.2 →
        AllReplies (LegalReply cl o) q →
          declaration.identical.Fingerprints.level_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok out)
    _ ?_ () (todo, fp, terms, ev) q out rest h read readName hq
  intro _ ⟨pending, self, t, env⟩ cc ih cursor out tail run read readName legal
  obtain ⟨⟨task, remaining⟩, popRun, run⟩ := bind_lift_ok run
  rw [declaration.identical.Fingerprints.level_loop, popRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases task with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some pair =>
    rcases pair with ⟨l, ready⟩
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨seen, seenRun, run⟩ := bind_lift_ok run
    rw [seenRun, bind_ok]
    by_cases cached : seen = true
    · rw [dite_eq_left cached] at run
      rw [ite_eq_left cached]
      exact ih () (remaining, self, t, env) _ _ _ (MBody.evalWith_call_ok run) read readName legal
    · rw [dite_eq_right cached] at run
      obtain ⟨i, castRun, run⟩ := bind_lift_ok run
      obtain ⟨node, mid, readRun, run⟩ := bind_body_ok run
      obtain ⟨⟨a, b⟩, children, run⟩ := bind_lift_ok run
      rw [ite_eq_right cached, castRun, bind_ok, read legal readRun, bind_ok, children, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      have legalMid : AllReplies (LegalReply cl o) mid := by
        obtain ⟨_, rfl⟩ := body_prefix _ _ readRun
        exact allReplies_suffix legal
      by_cases hashing : ready = true
      · rw [dite_eq_left hashing] at run
        rw [ite_eq_left hashing]
        obtain ⟨⟨fp', hash⟩, afterHash, hashRun, afterHashRun⟩ := MBody.evalWith_bind_ok run
        have legalAfter : AllReplies (LegalReply cl o) afterHash := by
          cases node with
          | Param nm =>
            obtain ⟨_, _, hashRun⟩ := bind_lift_ok hashRun
            obtain ⟨_, afterName, nameRun, hashRun⟩ := bind_body_ok hashRun
            have cursorEq := (MBody.evalWith_lift_ok hashRun).2
            subst afterHash
            obtain ⟨_, rfl⟩ := body_prefix _ _ nameRun
            exact allReplies_suffix legalMid
          | Zero | Succ | Max | IMax =>
            have cursorEq := (MBody.evalWith_lift_ok hashRun).2
            subst afterHash
            exact legalMid
        cases node <;> dsimp only at hashRun ⊢
        all_goals
          first
          | rw [(MBody.evalWith_lift_ok hashRun).1, bind_ok]
          | obtain ⟨_, seed, hashRun⟩ := bind_lift_ok hashRun
            obtain ⟨_, _, nameRun, hashRun⟩ := bind_body_ok hashRun
            rw [seed, bind_ok, fingerprint_name_src_aux readName legalMid nameRun, bind_ok,
              (MBody.evalWith_lift_ok hashRun).1, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          obtain ⟨⟨_, levels⟩, insertRun, run⟩ := bind_lift_ok afterHashRun
          rw [insertRun, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          exact ih () (remaining, { fp' with levels := levels }, t, env) _ _ _
            (MBody.evalWith_call_ok run) read readName legalAfter
      · rw [dite_eq_right hashing] at run
        rw [ite_eq_right hashing]
        obtain ⟨_, pushReady, run⟩ := bind_lift_ok run
        obtain ⟨next, pushA, run⟩ := bind_lift_ok run
        rw [pushReady, bind_ok, pushA, bind_ok]
        cases b with
        | none =>
          exact ih () (next, self, t, env) _ _ _ (MBody.evalWith_call_ok run) read readName legalMid
        | some b =>
          obtain ⟨next, pushB, run⟩ := bind_lift_ok run
          dsimp only
          rw [pushB, bind_ok]
          exact ih () (next, self, t, env) _ _ _ (MBody.evalWith_call_ok run) read readName legalMid

private theorem fingerprint_level_src_aux {cl : PureClosures} {o : Option InputId}
    {fp : declaration.identical.Fingerprints} {terms : term.Terms} {ev : env.Environment} {root : U32}
    {q rest : Cursor pureSignature} {out : U128 × declaration.identical.Fingerprints}
    (read : FingerprintLevelRead cl o terms) (readName : FingerprintNameRead cl o ev)
    (hq : AllReplies (LegalReply cl o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Fingerprints.level fp terms ev root).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.level fp terms ev root).entry q = ok (out, rest)) :
    fp.level terms ev root = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Fingerprints.level.eq_body] at h
  unfold declaration.identical.Fingerprints.level
  obtain ⟨_, sliceRun, run⟩ := body_bind_lift_ok h
  obtain ⟨_, _, loopRun, run⟩ := body_bind_ok run
  rw [sliceRun, bind_ok]
  dsimp only
  rw [fingerprint_level_loop_src_aux read readName hq loopRun, bind_ok]
  exact (body_lift_ok run).1

/-- Transfer a universe fingerprint using the universe cells and the name-key arena. -/
private theorem fingerprint_level_src {o : Option InputId}
    {fp : declaration.identical.Fingerprints} {terms : term.Terms} {ev : env.Environment} {root : U32}
    {q rest : Cursor pureSignature} {out : U128 × declaration.identical.Fingerprints}
    (levels : ArenaWF terms.u.levels) (keys : ArenaWF ev.name_keys)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Fingerprints.level fp terms ev root).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.level fp terms ev root).entry q = ok (out, rest)) :
    fp.level terms ev root = ok out :=
  fingerprint_level_src_aux
    (fun legal rd => arena_index_transfer .Univ levels.base legal rd)
    (fun legal rd => env.Environment.name_key_src keys.base legal rd) hq h

private abbrev FingerprintResult :=
  core.result.Result U128 (error_ast.Error error.Diagnostic) × declaration.identical.Fingerprints

private abbrev IdentityRead (o : Option InputId) (input : parse.Input) :=
  ∀ {n q rest answer}, AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.parse.views.Input.declaration_identity input n).eval
      (Twin.Body.Kernel.parse.views.Input.declaration_identity input n).entry q = ok (answer, rest) →
    parse.views.Input.declaration_identity input n = ok answer

private theorem fingerprint_constant_src {o : Option InputId} {input : parse.Input}
    {fp : declaration.identical.Fingerprints} {n : U32}
    {q rest : Cursor pureSignature} {out : FingerprintResult}
    (names : ArenaWF input.env.names) (identity : IdentityRead o input)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.identical.Fingerprints.constant fp input n).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.constant fp input n).entry q = ok (out, rest)) :
    fp.constant input n = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Fingerprints.constant.eq_body] at run
  rw [declaration.identical.Fingerprints.constant.eq_def]
  obtain ⟨cached, cache, afterCache⟩ := body_bind_lift_ok run
  rw [cache, bind_ok]
  cases cached with
  | some _ => exact (body_lift_ok afterCache).1
  | none =>
    obtain ⟨di, mid, ih, afterIdentity⟩ := body_bind_ok afterCache
    rw [identity legal ih, bind_ok]
    cases di with
    | some _ => exact (body_lift_ok afterIdentity).1
    | none =>
      have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
        obtain ⟨_, rfl⟩ := body_prefix _ _ ih
        exact allReplies_suffix legal
      obtain ⟨arena, readArena, afterArena⟩ := body_bind_lift_ok afterIdentity
      obtain ⟨i, castRun, afterCast⟩ := body_bind_lift_ok afterArena
      obtain ⟨_, _, textRun, finish⟩ := body_bind_ok afterCast
      have arenaEq : arena = input.env.names := (Result.ok_injective readArena).symm
      subst arena
      have sourceText : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names i = ok _ :=
        arena_index_transfer .ArcStr names.base legalMid textRun
      dsimp only
      rw [readArena, bind_ok, castRun, bind_ok, sourceText, bind_ok]
      exact (body_lift_ok finish).1

private theorem fingerprint_constant_expr_loop_src {o : Option InputId} {input : parse.Input}
    {fp : declaration.identical.Fingerprints} {args : Slice U32} {hash : U128} {i : Usize}
    {q rest : Cursor pureSignature} {out : declaration.identical.Fingerprints × U128}
    (levels : ArenaWF input.t.u.levels) (keys : ArenaWF input.env.name_keys)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.identical.Fingerprints.constant_expr_loop args fp input hash i).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.constant_expr_loop args fp input hash i).entry q =
        ok (out, rest)) :
    fp.constant_expr_loop args input hash i = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Fingerprints.constant_expr_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : Slice U32 × declaration.identical.Fingerprints × parse.Input × U128 × Usize)
      q (out : declaration.identical.Fingerprints × U128) (_ : Cursor pureSignature) =>
        ArenaWF p.2.2.1.t.u.levels → ArenaWF p.2.2.1.env.name_keys →
        AllReplies (LegalReply pureSessionProgram.closures o) q →
        p.2.1.constant_expr_loop p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok out)
    _ ?_ () (args, fp, input, hash, i) q out rest run levels keys legal
  intro _ ⟨args, fp, input, hash, i⟩ cc ih cursor out tail run levels keys legal
  rw [declaration.identical.Fingerprints.constant_expr_loop.eq_def]
  by_cases more : i < args.len
  · replace run := (evalWith_dite_pos more).symm.trans run
    rw [ite_eq_left more]
    obtain ⟨_, argRun, afterArg⟩ := bind_lift_ok run
    obtain ⟨⟨argHash, fp'⟩, mid, levelRun, afterLevel⟩ := bind_body_ok afterArg
    have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      obtain ⟨_, rfl⟩ := body_prefix _ _ levelRun
      exact allReplies_suffix legal
    obtain ⟨newHash, hashRun, afterHash⟩ := bind_lift_ok afterLevel
    obtain ⟨next, nextRun, finish⟩ := bind_lift_ok afterHash
    rw [argRun, bind_ok, fingerprint_level_src levels keys legal levelRun, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair, hashRun, bind_ok, nextRun]
    exact ih () (args, fp', input, newHash, next) _ _ _ (MBody.evalWith_call_ok finish)
      levels keys legalMid
  · replace run := (evalWith_dite_neg more).symm.trans run
    rw [ite_eq_right more]
    exact (MBody.evalWith_lift_ok run).1

private theorem fingerprint_constant_expr_src {o : Option InputId} {input : parse.Input}
    {fp : declaration.identical.Fingerprints} {n : U32} {args : Slice U32}
    {q rest : Cursor pureSignature} {out : FingerprintResult}
    (names : ArenaWF input.env.names) (levels : ArenaWF input.t.u.levels)
    (keys : ArenaWF input.env.name_keys) (identity : IdentityRead o input)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.declaration.identical.Fingerprints.constant_expr fp input n args).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.constant_expr fp input n args).entry q =
        ok (out, rest)) :
    fp.constant_expr input n args = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Fingerprints.constant_expr.eq_body] at run
  rw [declaration.identical.Fingerprints.constant_expr.eq_def]
  obtain ⟨⟨answer, fp'⟩, mid, constant, afterConstant⟩ := body_bind_ok run
  rw [fingerprint_constant_src names identity legal constant, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases answer with
  | Err err => exact (body_lift_ok afterConstant).1
  | Ok digest =>
    have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      obtain ⟨_, rfl⟩ := body_prefix _ _ constant
      exact allReplies_suffix legal
    obtain ⟨_, seed, afterSeed⟩ := body_bind_lift_ok afterConstant
    obtain ⟨_, absorbName, afterName⟩ := body_bind_lift_ok afterSeed
    obtain ⟨_, lenRun, afterLen⟩ := body_bind_lift_ok afterName
    obtain ⟨_, absorbLen, afterHash⟩ := body_bind_lift_ok afterLen
    obtain ⟨_, _, argLoop, finish⟩ := body_bind_ok afterHash
    dsimp only
    rw [seed, bind_ok, absorbName, bind_ok, lenRun, bind_ok, absorbLen, bind_ok,
      fingerprint_constant_expr_loop_src levels keys legalMid argLoop, bind_ok]
    exact (body_lift_ok finish).1

private theorem replay_fingerprint_bind {α β : Type} {m : Result α} {x : α}
    {f : α → Result β} {out : Result β}
    (hm : m = ok x) (next : m = ok x → f x = out) : (do let a ← m; f a) = out := by
  rw [hm, bind_ok]
  exact next hm

private abbrev FingerprintExprArgs := alloc.vec.Vec (U32 × Bool) ×
    declaration.identical.Fingerprints × parse.Input × U32 × term.Terms × env.Environment

private abbrev FingerprintReads (o : Option InputId) (i : parse.Input)
    (t : term.Terms) (ev : env.Environment) :=
  ArenaWF t.u.levels ∧ TermStoreWF t.scope ∧ ArenaWF ev.name_keys ∧
    ArenaWF i.env.names ∧ ArenaWF i.t.u.levels ∧ ArenaWF i.env.name_keys ∧ IdentityRead o i

-- The round reduces the generated node dispatch and the recursive tuple it returns.
private theorem fingerprint_expr_loop_src {o : Option InputId} {input : parse.Input}
    {env : env.Environment} {t : term.Terms} {fp : declaration.identical.Fingerprints}
    {root : U32} {todo : alloc.vec.Vec (U32 × Bool)}
    {q rest : Cursor pureSignature} {out : FingerprintResult}
    (reads : FingerprintReads o input t env)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Fingerprints.expr_loop todo fp input root t env).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.expr_loop todo fp input root t env).entry q =
        ok (out, rest)) :
    fp.expr_loop todo input root t env = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Fingerprints.expr_loop.eq_body] at h
  suffices runSpec : (∃ front, q = front ++ rest) ∧
      (FingerprintReads o input t env → AllReplies (LegalReply pureSessionProgram.closures o) q →
        fp.expr_loop todo input root t env = ok out) from runSpec.2 reads hq
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : FingerprintExprArgs) q (out : FingerprintResult) rest =>
      let (todo, fp, input, root, t, ev) := p
      (∃ front, q = front ++ rest) ∧
        (FingerprintReads o input t ev → AllReplies (LegalReply pureSessionProgram.closures o) q →
          fp.expr_loop todo input root t ev = ok out))
    _ ?_ () (todo, fp, input, root, t, env) q out rest h
  intro _ ⟨todo, fp, input, root, t, ev⟩ cc ih cursor out tail run
  have prefixCall i p q w rest hr := (ih i p q w rest hr).1
  refine ⟨member_prefix prefixCall _ _ run, ?_⟩
  intro ⟨levels, scope, keys, names, inputLevels, inputKeys, identity⟩ legal
  obtain ⟨⟨pending, remaining⟩, popRun, afterPop⟩ := bind_lift_ok run
  rw [declaration.identical.Fingerprints.expr_loop.eq_def, popRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases pending with
  | none => exact (MBody.evalWith_lift_ok afterPop).1
  | some p =>
    rcases p with ⟨expr, ready⟩
    obtain ⟨cached, cache, afterCache⟩ := bind_lift_ok afterPop
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [cache, bind_ok]
    obtain ⟨step, mid, stepRun, dispatch⟩ := MBody.evalWith_bind_ok afterCache
    have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      obtain ⟨_, rfl⟩ := member_prefix prefixCall _ _ stepRun
      exact allReplies_suffix legal
    refine replay_fingerprint_bind (x := step) ?_ ?_
    · by_cases present : cached = true
      · replace stepRun := (evalWith_dite_pos present).symm.trans stepRun
        rw [ite_eq_left present]
        exact (MBody.evalWith_lift_ok stepRun).1
      · replace stepRun := (evalWith_dite_neg present).symm.trans stepRun
        rw [ite_eq_right present]
        obtain ⟨sc, derefRun, afterDeref⟩ := bind_lift_ok stepRun
        obtain ⟨view, afterView, viewRun, viewTail⟩ := bind_body_ok afterDeref
        have legalView : AllReplies (LegalReply pureSessionProgram.closures o) afterView := by
          obtain ⟨_, rfl⟩ := body_prefix _ _ viewRun
          exact allReplies_suffix legal
        have scopeEq : sc = t.scope := (Result.ok_injective derefRun).symm
        subst sc
        rw [derefRun, bind_ok,
          scope_backend.Storage.try_view_node_src scope.packed scope.extra legal viewRun, bind_ok]
        cases view with
        | none => exact (MBody.evalWith_lift_ok viewTail).1
        | some view =>
          dsimp only
          by_cases hashing : ready = true
          · replace viewTail := (evalWith_dite_pos hashing).symm.trans viewTail
            rw [ite_eq_left hashing]
            obtain ⟨digest, _, hashRun, hashTail⟩ := MBody.evalWith_bind_ok viewTail
            refine replay_fingerprint_bind (x := digest) ?_ (fun _ => (MBody.evalWith_lift_ok hashTail).1)
            cases view <;> dsimp only
            all_goals try exact (MBody.evalWith_lift_ok hashRun).1
            case «Sort» u =>
              obtain ⟨_, seed, afterSeed⟩ := bind_lift_ok hashRun
              obtain ⟨_, _, levelRun, finish⟩ := bind_body_ok afterSeed
              rw [seed, bind_ok, fingerprint_level_src levels keys legalView levelRun, bind_ok]
              exact (MBody.evalWith_lift_ok finish).1
            case Proj nm _ _ =>
              obtain ⟨_, seed, afterSeed⟩ := bind_lift_ok hashRun
              obtain ⟨_, _, constant, finish⟩ := bind_body_ok afterSeed
              rw [seed, bind_ok, fingerprint_constant_src names identity legalView constant, bind_ok]
              exact (MBody.evalWith_lift_ok finish).1
            case Nat | Str =>
              obtain ⟨_, seed, afterSeed⟩ := bind_lift_ok hashRun
              obtain ⟨sc, derefLit, afterDeref⟩ := bind_lift_ok afterSeed
              obtain ⟨_, _, literal, finish⟩ := bind_body_ok afterDeref
              have scopeEq : sc = t.scope := (Result.ok_injective derefLit).symm
              subst sc
              rw [seed, bind_ok, bind_ok]
              first
              | rw [scope_backend.Storage.nat_literal_src scope.packed scope.nats legalView literal, bind_ok]
              | rw [scope_backend.Storage.str_literal_src scope.packed scope.strs legalView literal, bind_ok]
              exact (MBody.evalWith_lift_ok finish).1
            case Const nm empty =>
              obtain ⟨acc, _, argsRun, finish⟩ := MBody.evalWith_bind_ok hashRun
              refine replay_fingerprint_bind (x := acc) ?_ (fun _ => (MBody.evalWith_lift_ok finish).1)
              by_cases noArgs : empty = true
              · replace argsRun := (evalWith_dite_pos noArgs).symm.trans argsRun
                rw [ite_eq_left noArgs]
                obtain ⟨_, sliceRun, afterSlice⟩ := bind_lift_ok argsRun
                obtain ⟨_, _, constRun, finish⟩ := bind_body_ok afterSlice
                rw [sliceRun, bind_ok,
                  fingerprint_constant_expr_src names inputLevels inputKeys identity legalView constRun, bind_ok]
                exact (MBody.evalWith_lift_ok finish).1
              · replace argsRun := (evalWith_dite_neg noArgs).symm.trans argsRun
                rw [ite_eq_right noArgs]
                obtain ⟨sc, derefArgs, afterDeref⟩ := bind_lift_ok argsRun
                obtain ⟨_, mid, args, afterArgs⟩ := bind_body_ok afterDeref
                have legalArgs : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
                  obtain ⟨_, rfl⟩ := body_prefix _ _ args
                  exact allReplies_suffix legalView
                have scopeEq : sc = t.scope := (Result.ok_injective derefArgs).symm
                subst sc
                obtain ⟨_, slice, afterSlice⟩ := bind_lift_ok afterArgs
                obtain ⟨_, _, constRun, finish⟩ := bind_body_ok afterSlice
                rw [bind_ok, scope_backend.Storage.const_universe_args_src scope.packed scope.level_args legalView args,
                  bind_ok, slice, bind_ok,
                  fingerprint_constant_expr_src names inputLevels inputKeys identity legalArgs constRun, bind_ok]
                exact (MBody.evalWith_lift_ok finish).1
          · replace viewTail := (evalWith_dite_neg hashing).symm.trans viewTail
            rw [ite_eq_right hashing]
            exact (MBody.evalWith_lift_ok viewTail).1
    · intro source
      cases step with
      | inl next =>
        exact (ih () (next, fp, input, root, t, ev) _ _ _ (MBody.evalWith_call_ok dispatch)).2
          ⟨levels, scope, keys, names, inputLevels, inputKeys, identity⟩ legalMid
      | inr step =>
        cases step with
        | inr done => exact (MBody.evalWith_lift_ok dispatch).1
        | inl next =>
          rcases next with ⟨fp', input', root', t', ev', todo'⟩
          have same : input' = input ∧ t' = t ∧ ev' = ev := by
            clear * - source
            by_cases present : cached = true
            · rw [ite_eq_left present] at source
              cases Result.ok_injective source
            · rw [ite_eq_right present] at source
              obtain ⟨_, _, afterDeref⟩ := bind_eq_ok source
              obtain ⟨view, _, afterView⟩ := bind_eq_ok afterDeref
              cases view with
              | none =>
                obtain ⟨_, _, finish⟩ := bind_eq_ok afterView
                cases Result.ok_injective finish
              | some view =>
                dsimp only at afterView
                by_cases hashing : ready = true
                · rw [ite_eq_left hashing] at afterView
                  obtain ⟨answer, _, finish⟩ := bind_eq_ok afterView
                  cases answer with
                  | inr _ => cases Result.ok_injective finish
                  | inl triple =>
                    rcases triple with ⟨result, pending, hash⟩
                    obtain ⟨_, _, finish⟩ := bind_eq_ok finish
                    cases Result.ok_injective finish
                    exact ⟨rfl, rfl, rfl⟩
                · rw [ite_eq_right hashing] at afterView
                  obtain ⟨_, _, afterPush⟩ := bind_eq_ok afterView
                  obtain ⟨_, _, afterDispatch⟩ := bind_eq_ok afterPush
                  obtain ⟨_, _, finish⟩ := bind_eq_ok afterDispatch
                  cases Result.ok_injective finish
          obtain ⟨hinput, hterms, henv⟩ := same
          subst input' t' ev'
          exact (ih () (todo', fp', input, root', t, ev) _ _ _ (MBody.evalWith_call_ok dispatch)).2
            ⟨levels, scope, keys, names, inputLevels, inputKeys, identity⟩ legalMid

private theorem identityRead_of_flat {o : Option InputId} {input : parse.Input}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) :
    IdentityRead o input := fun hq hrun =>
  parse.views.Input.declaration_identity_encode_src hdecls hq hrun

/-- Replay `Fingerprints::constant` on legal reads from the concrete name-arena and decl-map backing. -/
theorem declaration.identical.Fingerprints.constant_src {o : Option InputId} {input : parse.Input}
    {fp : declaration.identical.Fingerprints} {n : U32}
    {q rest : Cursor pureSignature}
    {out : core.result.Result U128 (error_ast.Error error.Diagnostic) × declaration.identical.Fingerprints}
    (names : ArenaWF input.env.names)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Fingerprints.constant fp input n).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.constant fp input n).entry q = ok (out, rest)) :
    fp.constant input n = ok out :=
  fingerprint_constant_src names (identityRead_of_flat hdecls) hq h

/-- Replay `Fingerprints::constant_expr` on legal reads from the concrete backing premises. -/
theorem declaration.identical.Fingerprints.constant_expr_src {o : Option InputId} {input : parse.Input}
    {fp : declaration.identical.Fingerprints} {n : U32} {args : Slice U32}
    {q rest : Cursor pureSignature}
    {out : core.result.Result U128 (error_ast.Error error.Diagnostic) × declaration.identical.Fingerprints}
    (names : ArenaWF input.env.names) (levels : ArenaWF input.t.u.levels)
    (keys : ArenaWF input.env.name_keys)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Fingerprints.constant_expr fp input n args).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.constant_expr fp input n args).entry q =
        ok (out, rest)) :
    fp.constant_expr input n args = ok out :=
  fingerprint_constant_expr_src names levels keys (identityRead_of_flat hdecls) hq h

/-- Replay `Fingerprints::expr_loop` on legal reads with independent `t` and `ev` loop backing premises. -/
theorem declaration.identical.Fingerprints.expr_loop_src {o : Option InputId} {input : parse.Input}
    {ev : env.Environment} {t : term.Terms} {fp : declaration.identical.Fingerprints}
    {root : U32} {todo : alloc.vec.Vec (U32 × Bool)}
    {q rest : Cursor pureSignature}
    {out : core.result.Result U128 (error_ast.Error error.Diagnostic) × declaration.identical.Fingerprints}
    (tLevels : ArenaWF t.u.levels) (tScope : TermStoreWF t.scope) (evKeys : ArenaWF ev.name_keys)
    (names : ArenaWF input.env.names) (levels : ArenaWF input.t.u.levels)
    (keys : ArenaWF input.env.name_keys)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Fingerprints.expr_loop todo fp input root t ev).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.expr_loop todo fp input root t ev).entry q =
        ok (out, rest)) :
    fp.expr_loop todo input root t ev = ok out :=
  fingerprint_expr_loop_src ⟨tLevels, tScope, evKeys, names, levels, keys, identityRead_of_flat hdecls⟩ hq h

/-- Replay `Fingerprints::expr` on legal reads from the concrete backing premises. -/
theorem declaration.identical.Fingerprints.expr_src {o : Option InputId} {input : parse.Input}
    {fp : declaration.identical.Fingerprints} {root : U32}
    {q rest : Cursor pureSignature}
    {out : core.result.Result U128 (error_ast.Error error.Diagnostic) × declaration.identical.Fingerprints}
    (levels : ArenaWF input.t.u.levels) (scope : TermStoreWF input.t.scope)
    (keys : ArenaWF input.env.name_keys) (names : ArenaWF input.env.names)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Fingerprints.expr fp input root).eval
      (Twin.Body.Kernel.declaration.identical.Fingerprints.expr fp input root).entry q = ok (out, rest)) :
    fp.expr input root = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Fingerprints.expr.eq_body] at h
  rw [declaration.identical.Fingerprints.expr.eq_def]
  obtain ⟨_, slice, afterSlice⟩ := body_bind_lift_ok h
  rw [slice, bind_ok]
  exact fingerprint_expr_loop_src ⟨levels, scope, keys, names, levels, keys, identityRead_of_flat hdecls⟩ hq afterSlice

/-- Replay `declaration::identical::fingerprint_of` on legal reads: taking `input.fingerprints` leaves all
arena and decl-map backing fields unchanged, so `Fingerprints::expr_src` transfers the inner call. -/
theorem declaration.identical.fingerprint_of_src {o : Option InputId} {input : parse.Input} {e : U32}
    {q rest : Cursor pureSignature}
    {out : core.result.Result U128 (error_ast.Error error.Diagnostic) × parse.Input}
    (levels : ArenaWF input.t.u.levels) (scope : TermStoreWF input.t.scope)
    (keys : ArenaWF input.env.name_keys) (names : ArenaWF input.env.names)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.fingerprint_of input e).eval
      (Twin.Body.Kernel.declaration.identical.fingerprint_of input e).entry q = ok (out, rest)) :
    declaration.identical.fingerprint_of input e = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.fingerprint_of.eq_body] at h
  unfold declaration.identical.fingerprint_of
  obtain ⟨⟨f, f1⟩, htake, h⟩ := body_bind_lift_ok h
  rw [htake, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  dsimp only at h ⊢
  obtain ⟨⟨r, f2⟩, _, hexpr, h⟩ := body_bind_ok h
  have hexpr' : declaration.identical.Fingerprints.expr f { input with fingerprints := f1 } e = ok (r, f2) :=
    declaration.identical.Fingerprints.expr_src levels scope keys names hdecls hq hexpr
  rw [hexpr', bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer

end

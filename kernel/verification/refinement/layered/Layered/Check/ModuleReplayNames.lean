import Layered.Check.ModuleReturns
import Layered.Check.QuotientCalls
import Layered.Check.QuotientPrimitiveFrame
import Layered.Check.StageTrack
import Layered.Check.Unwind

/-! # Name keys through artifact acquisition -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check.ModuleCodec

private theorem cell_lt_len {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (hwf : ArenaWF a) {i : Nat} {x : α} (h : arenaCell a i = some x) : i < arenaLen a := by
  rw [arenaCell_eq_vals hwf] at h
  rw [← arenaVals_length hwf]
  exact (List.getElem?_eq_some_iff.mp h).1

private theorem format_str_parent_live {environment : env.Environment} {parent : U32}
    {part text : alloc.sync.Arc Str} {buf buf' : String} (tables : NameTablesOK environment)
    (read : env.format_str_display environment.names parent part buf = Result.ok (text, buf')) :
    parent.val < arenaLen environment.name_keys := by
  unfold env.format_str_display at read
  split at read
  · next h0 =>
    subst h0
    exact cell_lt_len tables.2.1 tables.2.2.2.1
  · simp only [lift, bind_ok] at read
    obtain ⟨_, indexed, _⟩ := bind_eq_ok read
    have cell := Layered.Check.index_cell_iff.mp indexed
    have index : (UScalar.cast .Usize parent).val = parent.val := by scalar_tac
    rw [index] at cell
    rw [← tables.2.2.1]
    exact cell_lt_len tables.1 cell

private theorem format_num_parent_live {environment : env.Environment} {parent : U32}
    {part : num_bigint.biguint.BigUint} {text : alloc.sync.Arc Str} {buf buf' : String}
    (tables : NameTablesOK environment)
    (read : env.format_num_display environment.names parent part buf = Result.ok (text, buf')) :
    parent.val < arenaLen environment.name_keys := by
  unfold env.format_num_display at read
  obtain ⟨_, -, read⟩ := bind_eq_ok read
  split at read
  · simp only [lift, bind_ok] at read
    obtain ⟨_, indexed, _⟩ := bind_eq_ok read
    have cell := Layered.Check.index_cell_iff.mp indexed
    have index : (UScalar.cast .Usize parent).val = parent.val := by scalar_tac
    rw [index] at cell
    rw [← tables.2.2.1]
    exact cell_lt_len tables.1 cell
  · next hne =>
    have h0 : parent = 0#u32 := by
      by_contra hne'
      exact hne (bne_iff_ne.mpr hne')
    subst h0
    exact cell_lt_len tables.2.1 tables.2.2.2.1

private theorem str_name_to_intern {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ∃ buf buf', env.Environment.intern_name_in ev (.Str pre part) buf true = Result.ok (n, ev', buf') := by
  have hev : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev; cases hc; rfl
  unfold env.Environment.str_name at h
  obtain ⟨buf, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, ev1, buf'⟩, hin, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.str_name_in at hin
  rw [hc] at hin
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair,
    core.convert.IntoFrom.into, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at hin
  rw [hev] at hin
  exact ⟨buf, buf', hin⟩

private theorem num_name_to_intern {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    ∃ buf buf', env.Environment.intern_name_in ev (.Num pre num) buf true = Result.ok (n, ev', buf') := by
  have hev : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev; cases hc; rfl
  unfold env.Environment.num_name at h
  obtain ⟨buf, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, ev1, buf'⟩, hin, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.num_name_in at hin
  rw [hc] at hin
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at hin
  rw [hev] at hin
  exact ⟨buf, buf', hin⟩

/-- Existing spelling bindings survive decoder interning and publication. -/
def NameBindingsKept (before after : env.Environment) : Prop :=
  ∀ text key, nameGet before text = .ok (some key) → nameGet after text = .ok (some key)

private theorem NameBindingsKept.trans {before middle after : env.Environment}
    (first : NameBindingsKept before middle) (rest : NameBindingsKept middle after) :
    NameBindingsKept before after :=
  fun text key read => rest text key (first text key read)

private theorem NameBindingsKept.of_fields {before after : env.Environment}
    (fields : envNameFields after = envNameFields before) : NameBindingsKept before after := by
  intro text key read
  unfold nameGet at *
  have same : after.name_map = before.name_map := congrArg (·.2.1) fields
  rw [same]
  exact read

/-- A returned string interning call either finds a live key or reads the
prefix while building its display. Only the text validity is inherited. -/
private theorem name_keys_str {before after : env.Environment} {parent n : U32} {part : Str}
    (names : NameKeysOK before) (hcomp : before.compact_name_intern = none)
    (utf8 : ∃ text, strToUTF8? part = some text)
    (call : before.str_name parent part = Result.ok (n, after)) :
    NameKeysOK after ∧ after.compact_name_intern = none ∧ NameBindingsKept before after := by
  obtain ⟨buf, buf', hin⟩ := str_name_to_intern hcomp call
  have hpre : parent.val < arenaLen before.name_keys := by
    rcases intern_name_old_or_display names.tables hin with old | ⟨_, read⟩
    · exact (names.strParent _ _ _ old).trans (cell_lt_len names.tables.2.1 old)
    · unfold keyDisplay at read
      obtain ⟨⟨_, _⟩, formatted, _⟩ := bind_eq_ok read
      exact format_str_parent_live names.tables formatted
  obtain ⟨keys, compact⟩ := Layered.Session.NameKeysOK.strName names hcomp hpre utf8 call
  exact ⟨keys, compact, (intern_name_frame hin).bindings⟩

/-- Numeric interning obtains prefix liveness from its returned call. -/
private theorem name_keys_num {before after : env.Environment} {parent n : U32}
    {part : num_bigint.biguint.BigUint} (names : NameKeysOK before)
    (hcomp : before.compact_name_intern = none)
    (call : before.num_name parent part = Result.ok (n, after)) :
    NameKeysOK after ∧ after.compact_name_intern = none ∧ NameBindingsKept before after := by
  obtain ⟨buf, buf', hin⟩ := num_name_to_intern hcomp call
  have hpre : parent.val < arenaLen before.name_keys := by
    rcases intern_name_old_or_display names.tables hin with old | ⟨_, read⟩
    · exact (names.numParent _ _ _ old).trans (cell_lt_len names.tables.2.1 old)
    · unfold keyDisplay at read
      obtain ⟨⟨_, _⟩, formatted, _⟩ := bind_eq_ok read
      exact format_num_parent_live names.tables formatted
  obtain ⟨keys, compact⟩ := Layered.Session.NameKeysOK.numName names hcomp hpre call
  exact ⟨keys, compact, (intern_name_frame hin).bindings⟩

/-- A structural string suffix read from the receiver's keys is UTF-8. -/
private theorem name_key_suffix_utf8 {environment : env.Environment} {n parent : U32}
    {part : alloc.sync.Arc Str} (names : NameKeysOK environment)
    (read : environment.name_key n = Result.ok (.Str parent part)) :
    ∃ text, strToUTF8? (alloc.sync.Arc.deref part) = some text := by
  unfold env.Environment.name_key at read
  simp only [lift, bind_ok] at read
  have cell := Layered.Check.index_cell_iff.mp read
  have index : (UScalar.cast .Usize n).val = n.val := by scalar_tac
  rw [index] at cell
  exact names.utf8 _ _ _ cell

private theorem copy_marker_utf8 : strToUTF8? parse.views.COPY = some "_leap_copy" := by
  apply Layered.Session.strToUTF8_of_bytes
  have checked : "_leap_copy".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
  have ascii c (member : c ∈ "_leap_copy".toList) : c.toNat < 128 :=
    of_decide_eq_true (List.all_eq_true.mp checked c member)
  rw [parse.views.COPY, Layered.Session.bv, toStr_ascii (lit_fits _ (by decide)) ascii,
    Layered.Session.sbv_ascii ascii]

private theorem ascii_text_decodes {text : Str} (ascii : ∀ b ∈ text.val, b.val < 128) :
    ∃ spelling, strToUTF8? text = some spelling := by
  let chars := text.val.map (fun b => Char.ofUInt8 b.val.toUInt8)
  have fromByte (b : U8) (small : b.val < 128) : (Char.ofUInt8 b.val.toUInt8).toNat = b.val := by
    change b.val.toUInt8.toUInt32.toNat = b.val
    rw [UInt8.toNat_toUInt32, UInt8.toNat_ofNat_of_lt' (by have : UInt8.size = 256 := rfl; omega)]
  have charsAscii : ∀ c ∈ chars, c.toNat < 128 := by
    intro c member
    obtain ⟨byte, inText, rfl⟩ := List.mem_map.mp member
    rw [fromByte byte (ascii byte inText)]
    exact ascii byte inText
  refine ⟨String.ofList chars, Layered.Session.strToUTF8_of_bytes ?_⟩
  rw [Layered.Session.sbv_ascii (by simpa only [String.toList_ofList] using charsAscii),
    String.toList_ofList]
  simp only [Layered.Session.bv, chars, List.map_map]
  apply List.map_congr_left
  intro b mem
  exact (fromByte b (ascii b mem)).symm

private theorem ascii_component {text part : Str} {range : core.ops.range.Range Usize}
    (ascii : ∀ b ∈ text.val, b.val < 128)
    (read : Str.Insts.CoreOpsIndexIndex.index core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr text
      range = Result.ok part) : ∃ spelling, strToUTF8? part = some spelling := by
  simp only [Str.Insts.CoreOpsIndexIndex.index, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
    StdModel.strGet] at read
  split at read
  · simp only [bind_ok] at read
    cases Result.ok_injective read
    apply ascii_text_decodes
    intro b mem
    simp only [Slice.from_val] at mem
    exact ascii b (List.mem_of_mem_take (List.mem_of_mem_drop mem))
  · simp at read

private theorem ascii_name_loop {text : Str} {bytes : Slice U8}
    (ascii : ∀ b ∈ text.val, b.val < 128) :
    ∀ (input : env.Environment) (n : U32) (s i : Usize) (out : U32 × env.Environment),
      env.Environment.name_loop text input bytes n s i = Result.ok out →
      NameKeysOK input → input.compact_name_intern = none →
      NameKeysOK out.2 ∧ out.2.compact_name_intern = none := by
  partial_induct env.Environment.name_loop
  intro loop ih input n s i out call keys hcomp
  dsimp only at call
  split at call
  · obtain ⟨s1, hs1, call⟩ := bind_eq_ok call
    obtain ⟨⟨self1, n1, start1⟩, hstep, call⟩ := bind_eq_ok call
    obtain ⟨i3, -, call⟩ := bind_eq_ok call
    have hnext : NameKeysOK self1 ∧ self1.compact_name_intern = none := by
      cases s1 with
      | inr t =>
        have ht : t = (input, n, s) := by
          split at hs1
          · cases Result.ok_injective hs1
          · obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · cases Result.ok_injective hs1
            · exact (Sum.inr.inj (Result.ok_injective hs1)).symm
        subst ht
        cases Result.ok_injective hstep
        exact ⟨keys, hcomp⟩
      | inl _ =>
        obtain ⟨⟨self2, n2⟩, hpart, hstep⟩ := bind_eq_ok hstep
        obtain ⟨start2, -, hstep⟩ := bind_eq_ok hstep
        cases (Prod.mk.inj (Result.ok_injective hstep)).1
        split at hpart
        · obtain ⟨s2, hidx, hpart⟩ := bind_eq_ok hpart
          obtain ⟨⟨n3, self3⟩, hstr, hpart⟩ := bind_eq_ok hpart
          cases (Prod.mk.inj (Result.ok_injective hpart)).1
          obtain ⟨nextKeys, nextCompact, _⟩ := name_keys_str keys hcomp (ascii_component ascii hidx) hstr
          exact ⟨nextKeys, nextCompact⟩
        · cases (Prod.mk.inj (Result.ok_injective hpart)).1
          exact ⟨keys, hcomp⟩
    exact ih _ _ _ _ _ call hnext.1 hnext.2
  · cases Result.ok_injective call
    exact ⟨keys, hcomp⟩

private theorem name_quot_ctor_keys {input output : env.Environment} {n : U32}
    (keys : NameKeysOK input) (hcomp : input.compact_name_intern = none)
    (call : input.name (toStr "Quot.mk") = Result.ok (n, output)) :
    NameKeysOK output ∧ output.compact_name_intern = none := by
  unfold env.Environment.name at call
  simp only [lift, bind_ok] at call
  obtain ⟨result, _, call⟩ := bind_eq_ok call
  cases result with
  | none =>
    obtain ⟨bytes, _, call⟩ := bind_eq_ok call
    refine ascii_name_loop (text := toStr "Quot.mk") (bytes := bytes) ?_ _ _ _ _ _ call keys hcomp
    have checked : "Quot.mk".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
    have ascii c (mem : c ∈ "Quot.mk".toList) : c.toNat < 128 :=
      of_decide_eq_true (List.all_eq_true.mp checked c mem)
    intro byte inText
    have values := toStr_ascii (lit_fits "Quot.mk" (by decide)) ascii
    have member : byte.val ∈ "Quot.mk".toList.map Char.toNat :=
      values ▸ List.mem_map_of_mem inText
    obtain ⟨c, inName, value⟩ := List.mem_map.mp member
    exact value ▸ ascii c inName
  | some _ =>
    cases Result.ok_injective call
    exact ⟨keys, hcomp⟩

/-- Only the optional constructor spelling can change the name keys
before the primitive sort check. -/
theorem quotient_replay_name_keys {cfg : limits.Config} {input output : parse.Input} {row : env.Decl} {display : U32}
    (keys : NameKeysOK input.env) (hcomp : input.env.compact_name_intern = none)
    (replayed : quotientReplayedAt cfg input row display = Result.ok (.Ok (), output)) :
    NameKeysOK output.env ∧ output.env.compact_name_intern = none ∧ NameBindingsKept input.env output.env := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, atCtor, _, primitive, _⟩ := quotient_replayed_calls replayed
  rw [quotient_primitive_frame primitive]
  rcases atCtor with ⟨_, _, named, _⟩ | ⟨_, _, rfl, _⟩
  · obtain ⟨newKeys, compact⟩ := name_quot_ctor_keys keys hcomp named
    exact ⟨newKeys, compact, (name_frame named).bindings⟩
  · exact ⟨keys, hcomp, fun _ _ read => read⟩

private theorem DecoderNameText.utf8 {entry : env.Environment} {part : Str}
    (read : DecoderNameText entry part) (keys : NameKeysOK entry) :
    ∃ spelling, strToUTF8? part = some spelling := by
  cases read with
  | decoded utf8 => exact ⟨_, utf8⟩
  | suffix read => exact name_key_suffix_utf8 keys read
  | copyMarker => exact ⟨_, copy_marker_utf8⟩

theorem DecoderNameSteps.name_keys {entry after : env.Environment}
    (steps : DecoderNameSteps entry after) (keys : NameKeysOK entry)
    (hcomp : entry.compact_name_intern = none) :
    NameKeysOK after ∧ after.compact_name_intern = none ∧ NameBindingsKept entry after := by
  induction steps with
  | refl => exact ⟨keys, hcomp, fun _ _ read => read⟩
  | num call => exact name_keys_num keys hcomp call
  | trans _ _ first second =>
    obtain ⟨k1, c1, names1⟩ := first keys hcomp
    obtain ⟨k2, c2, names2⟩ := second k1 c1
    exact ⟨k2, c2, names1.trans names2⟩
  | str _ read call ih =>
    obtain ⟨k1, c1, names1⟩ := ih keys hcomp
    obtain ⟨k2, c2, names2⟩ := name_keys_str k1 c1 (read.utf8 keys) call
    exact ⟨k2, c2, names1.trans names2⟩

private theorem name_keys_frame {entry after : env.Environment} (keys : NameKeysOK entry)
    (same : envNameFields after = envNameFields entry) : NameKeysOK after :=
  Layered.Session.NameKeysOK.congr_names keys (congrArg Prod.fst same) (congrArg (fun f => f.2.1) same)
    (congrArg (fun f => f.2.2.1) same) (congrArg (fun f => f.2.2.2) same)

private theorem refresh_context_env_eq {a b : parse.Input} {force : Bool}
    (h : parse.views.Input.refresh_context a force = Result.ok b) : b.env = a.env := by
  unfold parse.views.Input.refresh_context at h
  iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl
  · iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; rfl
    · iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; rfl

private theorem register_artifact_decl_env_eq {a b : parse.Input} {n d : U32}
    (h : parse.views.Input.register_artifact_declaration a n d = Result.ok b) : b.env = a.env := by
  unfold parse.views.Input.register_artifact_declaration at h
  obtain ⟨⟨flag, mv⟩, -, h⟩ := bind_eq_ok h
  by_cases hf : flag = true
  · simp only [hf] at h
    exact refresh_context_env_eq (a := { a with views := mv }) h
  · simp only [hf] at h
    cases Result.ok_injective h; rfl

private theorem read_block_loop0_loop1_compact (d : parse.artifact.decls.Directory)
    (r : parse.artifact.wire.Reader) (start : Usize) :
    ∀ decls inp i out,
      parse.artifact.decls.BlockReader.read_block_loop0_loop1 d decls inp r start i = Result.ok out →
      match out with
      | .inl p => p.1.env.compact_name_intern = inp.env.compact_name_intern
      | .inr _ => True := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro loop ih decls inp i out h
  obtain ⟨⟨o, decls1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    rfl
  | some decl1 =>
    obtain ⟨⟨r1, inp1⟩, hins, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases Result.ok_injective h; trivial
    | Ok _ =>
      iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨inp2, hreg, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      have hrec := ih _ _ _ _ h
      cases out with
      | inl p =>
        dsimp only at hrec
        exact hrec.trans ((congrArg env.Environment.compact_name_intern (register_artifact_decl_env_eq hreg)).trans
          (Layered.Check.insert_decl_compact hins))
      | inr _ => trivial

private theorem mutual_definitions_loop0_loop0_compact (names : alloc.vec.Vec U32)
    (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ iter inp out,
      parse.Input.mutual_definitions_loop0_loop0 iter inp names scope = Result.ok out →
      match out with
      | .inl p => p.env.compact_name_intern = inp.env.compact_name_intern
      | .inr p => p.2.env.compact_name_intern = inp.env.compact_name_intern := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter inp out h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    rfl
  | some p =>
    obtain ⟨⟨r, inp1⟩, hins, h⟩ := bind_eq_ok h
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      exact Layered.Check.insert_decl_compact hins
    | Ok _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      have hrec := ih _ _ _ h
      cases out with
      | inl q => dsimp only at hrec; exact hrec.trans (Layered.Check.insert_decl_compact hins)
      | inr q => dsimp only at hrec; exact hrec.trans (Layered.Check.insert_decl_compact hins)

private theorem mutual_definitions_loop0_compact (decls : alloc.vec.Vec (env.Decl × U32))
    (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ inp iter out,
      parse.Input.mutual_definitions_loop0 inp decls names scope iter = Result.ok out →
      match out with
      | .inl p => p.1 = .Ok () → p.2.env.compact_name_intern = inp.env.compact_name_intern
      | .inr p => p.env.compact_name_intern = inp.env.compact_name_intern := by
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih inp iter out h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hsEq : match s with
      | .inl p => p.1 = .Ok () → p.2.env.compact_name_intern = inp.env.compact_name_intern
      | .inr (.inl t) => t.1.env = inp.env ∧ t.2.1 = decls ∧ t.2.2.1 = names ∧ t.2.2.2.1 = scope
      | .inr (.inr p) => p.env.compact_name_intern = inp.env.compact_name_intern := by
    cases o with
    | none =>
      obtain ⟨iter2, -, hs⟩ := bind_eq_ok hs
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      have h1 := mutual_definitions_loop0_loop0_compact names scope _ _ _ hs1
      cases s1 with
      | inl q => cases Result.ok_injective hs; exact h1
      | inr q => cases Result.ok_injective hs; intro _; exact h1
    | some p =>
      obtain ⟨r, -, hs⟩ := bind_eq_ok hs
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      have hs1Eq : match s1 with
          | .inl q => q.1 = .Ok () → q.2.env.compact_name_intern = inp.env.compact_name_intern
          | .inr t => t.1.env = inp.env ∧ t.2.1 = decls ∧ t.2.2.1 = names ∧ t.2.2.2.1 = scope := by
        cases r with
        | Err _ =>
          cases Result.ok_injective hs1
          intro hbad; cases hbad
        | Ok _ =>
          obtain ⟨b, -, hs1⟩ := bind_eq_ok hs1
          by_cases hb : b = true
          · simp only [hb, ↓reduceIte] at hs1
            iterate 8 obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            intro hbad; cases hbad
          · simp only [hb] at hs1
            obtain ⟨r1, -, hs1⟩ := bind_eq_ok hs1
            cases r1 with
            | Err _ => cases Result.ok_injective hs1; intro hbad; cases hbad
            | Ok _ =>
              obtain ⟨r2, -, hs1⟩ := bind_eq_ok hs1
              cases r2 with
              | Err _ => cases Result.ok_injective hs1; intro hbad; cases hbad
              | Ok _ =>
                obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
                obtain ⟨⟨r3, self1⟩, hcu1, hs1⟩ := bind_eq_ok hs1
                have he1 : self1.env = inp.env := (check_uninterpreted_expr_install_core hcu1).2.1
                obtain ⟨r4, -, hs1⟩ := bind_eq_ok hs1
                cases r4 with
                | Err _ => cases Result.ok_injective hs1; intro hbad; cases hbad
                | Ok _ =>
                  obtain ⟨⟨r5, self2⟩, hcu2, hs1⟩ := bind_eq_ok hs1
                  have he2 : self2.env = self1.env := (check_uninterpreted_expr_install_core hcu2).2.1
                  obtain ⟨r6, -, hs1⟩ := bind_eq_ok hs1
                  cases r6 with
                  | Err _ => cases Result.ok_injective hs1; intro hbad; cases hbad
                  | Ok _ =>
                    iterate 2 obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨⟨r7, t⟩, -, hs1⟩ := bind_eq_ok hs1
                    cases r7 with
                    | Err _ => cases Result.ok_injective hs1; intro hbad; cases hbad
                    | Ok _ =>
                      cases Result.ok_injective hs1
                      exact ⟨he2.trans he1, rfl, rfl, rfl⟩
      cases s1 with
      | inl q => cases Result.ok_injective hs; exact hs1Eq
      | inr t => cases Result.ok_injective hs; exact hs1Eq
  cases s with
  | inl res => cases Result.ok_injective h; exact hsEq
  | inr body =>
    cases body with
    | inl t =>
      obtain ⟨t1, t2, t3, t4, t5⟩ := t
      obtain ⟨he, ht2, ht3, ht4⟩ := hsEq
      dsimp only at ht2 ht3 ht4 h
      rw [ht2, ht3, ht4] at h
      have hrec := ih _ _ _ h
      cases out with
      | inl p => dsimp only at hrec ⊢; intro hok; exact (hrec hok).trans (congrArg env.Environment.compact_name_intern he)
      | inr p => dsimp only at hrec ⊢; exact hrec.trans (congrArg env.Environment.compact_name_intern he)
    | inr p => cases Result.ok_injective h; exact hsEq

private theorem mutual_definitions_compact {a b : parse.Input} {defs : alloc.vec.Vec (env.Decl × U32)}
    (h : parse.Input.mutual_definitions a defs = Result.ok (.Ok (), b)) :
    b.env.compact_name_intern = a.env.compact_name_intern := by
  unfold parse.Input.mutual_definitions at h
  iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
    have hloop := mutual_definitions_loop0_compact defs _ _ _ _ _ hs3
    cases s3 with
    | inl p =>
      cases Result.ok_injective h
      exact hloop rfl
    | inr self1 =>
      cases (Prod.mk.inj (Result.ok_injective h)).2
      exact hloop

/-- Both name-table frames refer to the same actual precheck state. -/
private theorem BlockPublication.name_fields {input output : parse.Input}
    {group : parse.artifact.decls.Group} {declarations : alloc.vec.Vec env.Decl}
    {reader tail : parse.artifact.wire.Reader} {start : Usize} {prior : U32 → Option env.Decl}
    (publication : BlockPublication input output group declarations reader tail start)
    (before : EnvRows input.env prior) :
    ∃ checked : parse.Input, envNameFields output.env = envNameFields checked.env ∧
      output.env.compact_name_intern = checked.env.compact_name_intern ∧
      (checked = input ∨ ∃ cfg row display, quotientReplayedAt cfg input row display = Result.ok (.Ok (), checked)) := by
  cases publication with
  | @inserted directory checked count reversed order kept saved checking terms work owners publish =>
    obtain ⟨_, _, _, names, _⟩ :=
      insert_registration_rows (input := { checked with count }) (before.kept kept) publish
    refine ⟨checked, names, read_block_loop0_loop1_compact _ _ _ _ _ _ _ publish, ?_⟩
    rcases checking with same | ⟨cfg, row, display, _, check⟩
    · exact .inl same
    · exact .inr ⟨cfg, row, display, check⟩
  | rechecked _ _ operands check post _ _ _ _ =>
    exact ⟨input, (rechecked_registration_rows before operands check post).2.2.2.2.1,
      by rw [post]; exact mutual_definitions_compact check, .inl rfl⟩

/-- Publication retains the decoder's name interning, including the
optional quotient constructor spelling. -/
theorem PayloadBlocksRead.preserves_name_keys {cfgAt : Std.Usize → limits.Config} {imports needs rows directory index block input reader
    declarations output tail} (trace : PayloadBlocksRead cfgAt imports needs rows directory index block
      input reader declarations output tail) {prior : U32 → Option env.Decl}
    (table : EnvRows input.env prior) (keys : NameKeysOK input.env)
    (hcomp : input.env.compact_name_intern = none)
    (distinct : (declarations.flatten.map env.Decl.name).Nodup) :
    NameKeysOK output.env ∧ output.env.compact_name_intern = none ∧ NameBindingsKept input.env output.env := by
  induction trace generalizing prior with
  | nil => exact ⟨keys, hcomp, fun _ _ read => read⟩
  | @cons _ _ input _ _ _ _ decoded _ complete next _ rest _ _ _ _ _ _ _ decodedAt publication _ _ ih =>
    have parts : (decoded.map env.Decl.name ++ rest.flatten.map env.Decl.name).Nodup := by
      simpa only [List.flatten_cons, List.map_append] using distinct
    obtain ⟨headKeys, restKeys, _⟩ := List.nodup_append.mp parts
    have published := (block_publication_calls publication).2
    have nextRows := (published.rows_frame table (by simpa only [decodedAt] using headKeys)).1
    obtain ⟨checked, fields, compact, hbranch⟩ := published.name_fields table
    have ⟨midKeys, midCompact, midBindings⟩ :
        NameKeysOK next.env ∧ next.env.compact_name_intern = none ∧ NameBindingsKept input.env next.env := by
      rcases hbranch with rfl | ⟨_, row, display, replayed⟩
      · exact ⟨name_keys_frame keys fields, compact.trans hcomp, .of_fields fields⟩
      · obtain ⟨checkedKeys, checkedCompact, bindings⟩ := quotient_replay_name_keys keys hcomp replayed
        exact ⟨name_keys_frame checkedKeys fields, compact.trans checkedCompact, bindings.trans (.of_fields fields)⟩
    obtain ⟨finalKeys, finalCompact, finalBindings⟩ := ih nextRows midKeys midCompact restKeys
    exact ⟨finalKeys, finalCompact, midBindings.trans finalBindings⟩

end Layered.Check.ModuleCodec

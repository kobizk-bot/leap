import Layered.Check.CheckBlockBasics
import SessionTheory.ListLemmas
import Layered.Check.LitScoping
import Layered.Check.BaseLen
import Layered.Stateful.Phys
import Layered.Check.CheckSoundness
import Layered.Check.GenerateNested
import Layered.Check.GenerateInnerOk
import Layered.Session.Spelling

/-!
# Preparing a Nested Inductive Block

The nested prefix opens the parameters, rewrites constructor types, and reserves recursor names.
The name frame tracks spelling lookups and declaration rows through interning. The term frame tracks
scope and arena growth through the constructor walk and level copying.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Layered.Session (bv sbv bv_strOfString bv_stringOfStr sbv_append sbv_push sbv_empty sbv_singleton_ascii num_display_bytes)
open Layered.Stateful (terms_rewind_store_frame)
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Leap.Refinement.Terms Leap.Refinement.Levels

namespace Layered.Check

/-! ### Name interning and spelling lookups -/

private theorem spellingStrings_nested {K : String} (hK : K ∈ spellingStrings) :
    ¬ "_nested".toList <+: K.toList ∧ ¬ "«_nested".toList <+: K.toList := by
  simp only [spellingStrings, List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem spellingStrings_recursorSuffix {K : String} (hK : K ∈ spellingStrings) :
    ¬ "rec_".toList <:+: K.toList := by
  simp only [spellingStrings, List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem nestedDisplay_not_spelling {S : String} {display : Str}
    (hprefix : "_nested".toList <+: S.toList ∨ "«_nested".toList <+: S.toList)
    (hdisplay : StdModel.strOfString S = Result.ok display) :
    ¬ SpellingText display := by
  intro hspelling
  obtain ⟨K, hK, hd⟩ := spellingText_mem hspelling
  have heq := (strOfString_eq_toStr hdisplay (lit_fits K (rec_safe_spellings K hK).1)).mp hd
  rw [heq] at hprefix
  exact hprefix.elim (spellingStrings_nested hK).1 (spellingStrings_nested hK).2

private theorem recursorSuffix_not_spelling {S : String} {display : Str}
    (hsuffix : "rec_".toList <:+: S.toList)
    (hdisplay : StdModel.strOfString S = Result.ok display) :
    ¬ SpellingText display := by
  intro hspelling
  obtain ⟨K, hK, hd⟩ := spellingText_mem hspelling
  have heq := (strOfString_eq_toStr hdisplay (lit_fits K (rec_safe_spellings K hK).1)).mp hd
  exact spellingStrings_recursorSuffix hK (heq ▸ hsuffix)

private theorem recursorSuffixDisplay_not_spelling {ev : env.Environment} {pre : U32}
    {part : String} {d : alloc.sync.Arc Str} (hp : part.toByteArray.size + 8 ≤ U32.max)
    (hprefix : "rec_".toList <+: part.toList)
    (h : keyDisplay ev (.Str pre (toStr part)) = Result.ok (some d)) :
    ¬ SpellingText d := by
  obtain ⟨S, hS, hdisplay⟩ := keyDisplay_lit hp h
  have hs : "rec_".toList <:+: S.toList := by
    rcases hS with rfl | rfl
    · exact hprefix.isInfix
    · rw [String.toList_append, String.toList_append]
      obtain ⟨tail, htail⟩ := hprefix
      exact ⟨"«".toList, tail ++ "»".toList, by simp only [← htail, List.append_assoc]⟩
  rcases hdisplay with hdisplay | ⟨pfx, hdisplay⟩
  · exact recursorSuffix_not_spelling hs hdisplay
  · apply recursorSuffix_not_spelling _ hdisplay
    rw [String.toList_append, String.toList_push]
    obtain ⟨l, r, h⟩ := hs
    exact ⟨(pfx.toList ++ ['.']) ++ l, r, by simp only [← h, List.append_assoc]⟩

private theorem nestedRoot_not_spelling : ¬ SpellingText (toStr "_nested") :=
  nestedDisplay_not_spelling (.inl ⟨[], by simp⟩) (strOfString_toStr (lit_fits _ (by decide)))

private theorem nestedRootName {ev ev' : env.Environment} {n : U32}
    (htables : NameTablesOK ev) (hcompact : ev.compact_name_intern = none)
    (h : env.Environment.name ev (toStr "_nested") = Result.ok (n, ev')) :
    NameTablesOK ev' ∧ ev'.compact_name_intern = none ∧
      arenaCell ev'.names n.val = some (toStr "_nested") ∧
      (∀ text, SpellingText text → nameGet ev' text = nameGet ev text) ∧
      (NameMapTotal ev → NameMapTotal ev') := by
  let text := toStr "_nested"
  have bytes : text.val.map (·.val) = [95, 110, 101, 115, 116, 101, 100] := by
    change (toStr "_nested").val.map (·.val) = _
    rw [toStr_ascii (lit_fits "_nested" (by decide)) (by simp)]
    decide
  have hnonempty : text.val ≠ [] := by
    intro hn
    simp [hn] at bytes
  have hlen : 0 < text.val.length := List.length_pos_iff.mpr hnonempty
  have hclean : ∀ b ∈ text.val, b.val ≠ 46 ∧ b.val ≠ 194 := by
    intro b hb
    have hm := List.mem_map_of_mem (f := fun b : U8 => b.val) hb
    rw [bytes] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  have hhead : ∀ b, text.val.head? = some b → b.val ≠ 35 := by
    intro b hb
    have head := congrArg List.head? bytes
    rw [List.head?_map, hb] at head
    simp at head
    omega
  unfold env.Environment.name at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨lookup, hlookup, h⟩ := bind_eq_ok h
  cases lookup with
  | some found =>
    cases Result.ok_injective h
    exact ⟨htables, hcompact, htables.2.2.2.2.2.1 text n hlookup, fun _ _ => rfl, id⟩
  | none =>
    obtain ⟨bytes, hbytes, h⟩ := bind_eq_ok h
    simp only [core.str.Str.as_bytes] at hbytes
    cases Result.ok_injective hbytes
    have hstr := (name_loop_plain text text ev 0#u32 0#usize 0#usize (n, ev') h rfl
      (fun x hx => (hclean x hx).1) hlen).2 (Nat.zero_le _) rfl rfl
    obtain ⟨tables, lookups, key, _⟩ := str_name_tables htables hcompact hstr
    have positive : 0 < n.val := by
      by_contra hn
      have hz : n.val = 0 := by omega
      rw [hz, tables.2.2.2.1] at key
      cases key
    obtain ⟨d, hdisplay, hcell⟩ := tables.2.2.2.2.2.2.2.2 n.val (.Str 0#u32 text) positive key
    have plain {e : env.Environment} {d : alloc.sync.Arc Str} :
        keyDisplay e (.Str 0#u32 text) = Result.ok (some d) → d = text :=
      fun h => keyDisplay_root_plain h hnonempty hhead hclean
    refine ⟨tables, str_name_compact hcompact hstr, by rw [hcell, plain hdisplay],
      ?_, ?_⟩
    · intro q hspelling
      rcases lookups q with same | ⟨d, hdisplay, rfl, _⟩
      · exact same
      · have hs : SpellingText text := by simpa only [plain hdisplay] using hspelling
        exact (nestedRoot_not_spelling hs).elim
    · intro total q
      rcases lookups q with same | ⟨_, _, _, read⟩
      · obtain ⟨v, read⟩ := total q
        exact ⟨v, same.trans read⟩
      · exact ⟨some n, read⟩

private theorem stringDisplayChildBytes {ev : env.Environment} {pre : U32}
    {part : Str} {d : alloc.sync.Arc Str} (hne : pre ≠ 0#u32)
    (h : keyDisplay ev (.Str pre part) = .ok (some d)) :
    ∃ p, arenaCell ev.names pre.val = some p ∧ (bv d = bv p ++ 46 :: bv part ∨
      bv d = bv p ++ 46 :: (sbv "«" ++ bv part ++ sbv "»")) := by
  unfold keyDisplay at h
  obtain ⟨⟨display, scratch⟩, hformat, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.format_str_display at hformat
  simp only [hne, ↓reduceIte, lift, bind_ok, alloc.sync.Arc.deref,
    alloc.string.String.clear, alloc.string.String.push, alloc.string.String.as_str,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from,
    alloc.string.String.push_str, Aeneas.Std.bind_assoc] at hformat
  obtain ⟨p, hp, hformat⟩ := bind_eq_ok hformat
  have hc := arenaCell_of_index (α := alloc.sync.Arc Str) hp
  rw [cast_usize_val] at hc
  obtain ⟨decoded, hdecode, hformat⟩ := bind_eq_ok hformat
  obtain ⟨_, _, hformat⟩ := bind_eq_ok hformat
  refine ⟨p, hc, ?_⟩
  split at hformat
  · obtain ⟨partText, hpartText, hformat⟩ := bind_eq_ok hformat
    obtain ⟨rendered, hrendered, hformat⟩ := bind_eq_ok hformat
    cases Result.ok_injective hformat
    rw [bv_strOfString hrendered, sbv_push, sbv_append, sbv_push, sbv_push, sbv_append, sbv_empty,
      List.nil_append, ← bv_stringOfStr hdecode]
    rw [sbv_singleton_ascii (by decide : ('.' : Char).toNat < 128)]
    exact .inr (by rw [← bv_stringOfStr hpartText]; simp [List.append_assoc])
  · obtain ⟨partText, hpartText, hformat⟩ := bind_eq_ok hformat
    obtain ⟨rendered, hrendered, hformat⟩ := bind_eq_ok hformat
    cases Result.ok_injective hformat
    rw [bv_strOfString hrendered, sbv_append, sbv_push, sbv_append, sbv_empty,
      List.nil_append, ← bv_stringOfStr hdecode]
    rw [sbv_singleton_ascii (by decide : ('.' : Char).toNat < 128)]
    exact .inl (by rw [← bv_stringOfStr hpartText]; simp)

private theorem stringDisplayRootBytes {ev : env.Environment} {part : Str} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str 0#u32 part) = .ok (some d)) :
    bv d = bv part ∨ bv d = sbv "«" ++ bv part ++ sbv "»" := by
  unfold keyDisplay at h
  obtain ⟨⟨display, scratch⟩, hformat, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.format_str_display at hformat
  simp only [↓reduceIte, lift, bind_ok, alloc.sync.Arc.deref,
    alloc.string.String.clear, alloc.string.String.push, alloc.string.String.as_str,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, alloc.sync.Arc.clone,
    alloc.string.String.push_str, Aeneas.Std.bind_assoc] at hformat
  obtain ⟨_, _, hformat⟩ := bind_eq_ok hformat
  split at hformat
  · obtain ⟨text, htext, hformat⟩ := bind_eq_ok hformat
    obtain ⟨rendered, hrendered, hformat⟩ := bind_eq_ok hformat
    cases Result.ok_injective hformat
    right
    rw [bv_strOfString hrendered, sbv_push, sbv_append, sbv_push, sbv_empty,
      List.nil_append, ← bv_stringOfStr htext]
    rfl
  · cases Result.ok_injective hformat
    exact .inl rfl

private theorem stringDisplayRootCases {ev : env.Environment} {part : Str} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str 0#u32 part) = .ok (some d)) :
    (bv d = bv part ∧ env.needs_escape part = .ok false) ∨
      bv d = sbv "«" ++ bv part ++ sbv "»" := by
  unfold keyDisplay at h
  obtain ⟨⟨display, scratch⟩, hformat, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.format_str_display at hformat
  simp only [↓reduceIte, lift, bind_ok, alloc.sync.Arc.deref,
    alloc.string.String.clear, alloc.string.String.push, alloc.string.String.as_str,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, alloc.sync.Arc.clone,
    alloc.string.String.push_str, Aeneas.Std.bind_assoc] at hformat
  obtain ⟨e, esc, hformat⟩ := bind_eq_ok hformat
  split at hformat
  · obtain ⟨text, htext, hformat⟩ := bind_eq_ok hformat
    obtain ⟨rendered, hrendered, hformat⟩ := bind_eq_ok hformat
    cases Result.ok_injective hformat
    right
    rw [bv_strOfString hrendered, sbv_push, sbv_append, sbv_push, sbv_empty,
      List.nil_append, ← bv_stringOfStr htext]
    rfl
  · rename_i hn
    cases Result.ok_injective hformat
    exact .inl ⟨rfl, by cases e <;> simp_all⟩

private theorem stringDisplayComponent {ev : env.Environment} {pre : U32}
    {part : Str} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str pre part) = .ok (some d)) :
    bv part <:+: bv d := by
  by_cases root : pre = 0#u32
  · subst pre
    rcases stringDisplayRootBytes h with eq | eq
    · exact ⟨[], [], by simp [eq]⟩
    · exact ⟨sbv "«", sbv "»", by simp [eq, List.append_assoc]⟩
  · obtain ⟨p, _, eq | eq⟩ := stringDisplayChildBytes root h
    · exact ⟨bv p ++ [46], [], by simp [eq]⟩
    · exact ⟨bv p ++ [46] ++ sbv "«", sbv "»", by simp [eq, List.append_assoc]⟩

private theorem recComponent_not_spelling {ev : env.Environment} {pre : U32} {part : Str}
    {d : alloc.sync.Arc Str} (rec : sbv "rec" <+: bv part)
    (display : keyDisplay ev (.Str pre part) = .ok (some d)) : ¬ SpellingText d := by
  intro spelling
  obtain ⟨K, hK, rfl⟩ := spellingText_mem spelling
  have bad : ¬ sbv "rec" <:+: sbv K := by
    simp only [spellingStrings, List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Layered.Session.sbv_eq_encode]; decide)
  apply bad
  rw [← bv_strOfString (strOfString_toStr (lit_fits K (rec_safe_spellings K hK).1))]
  exact rec.isInfix.trans (stringDisplayComponent display)


private theorem stringDisplayParent {ev : env.Environment} {pre : U32}
    {part : Str} {d : alloc.sync.Arc Str} (hne : pre ≠ 0#u32)
    (h : keyDisplay ev (.Str pre part) = .ok (some d)) :
    ∃ p, arenaCell ev.names pre.val = some p ∧ ∃ tail, bv d = bv p ++ 46 :: tail := by
  unfold keyDisplay at h
  obtain ⟨⟨display, scratch⟩, hformat, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.format_str_display at hformat
  simp only [hne, ↓reduceIte, lift, bind_ok, alloc.sync.Arc.deref,
    alloc.string.String.clear, alloc.string.String.push, alloc.string.String.as_str,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from,
    alloc.string.String.push_str, Aeneas.Std.bind_assoc] at hformat
  obtain ⟨p, hp, hformat⟩ := bind_eq_ok hformat
  have hc := arenaCell_of_index (α := alloc.sync.Arc Str) hp
  rw [cast_usize_val] at hc
  obtain ⟨decoded, hdecode, hformat⟩ := bind_eq_ok hformat
  obtain ⟨_, _, hformat⟩ := bind_eq_ok hformat
  refine ⟨p, hc, ?_⟩
  split at hformat
  · obtain ⟨partText, _, hformat⟩ := bind_eq_ok hformat
    obtain ⟨rendered, hrendered, hformat⟩ := bind_eq_ok hformat
    cases Result.ok_injective hformat
    rw [bv_strOfString hrendered, sbv_push, sbv_append, sbv_push, sbv_push, sbv_append, sbv_empty,
      List.nil_append, ← bv_stringOfStr hdecode]
    rw [sbv_singleton_ascii (by decide : ('.' : Char).toNat < 128)]
    exact ⟨sbv "«" ++ (sbv partText ++ sbv "»"), by simp [List.append_assoc]⟩
  · obtain ⟨partText, _, hformat⟩ := bind_eq_ok hformat
    obtain ⟨rendered, hrendered, hformat⟩ := bind_eq_ok hformat
    cases Result.ok_injective hformat
    rw [bv_strOfString hrendered, sbv_append, sbv_push, sbv_append, sbv_empty,
      List.nil_append, ← bv_stringOfStr hdecode]
    rw [sbv_singleton_ascii (by decide : ('.' : Char).toNat < 128)]
    exact ⟨sbv partText, by simp [List.append_assoc]⟩

private theorem numDisplayParent {ev : env.Environment} {pre : U32}
    {digit : num_bigint.biguint.BigUint} {d : alloc.sync.Arc Str}
    (hne : pre ≠ 0#u32)
    (h : keyDisplay ev (.Num pre digit) = .ok (some d)) :
    ∃ p, arenaCell ev.names pre.val = some p ∧ bv p <+: bv d := by
  unfold keyDisplay at h
  obtain ⟨⟨display, _⟩, hformat, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨_, _, read⟩ := num_display_bytes hformat
  obtain ⟨p, cell, bytes⟩ := read hne
  exact ⟨p, cell, bytes.symm ▸ List.prefix_append ..⟩

private def NestedText (s : Str) : Prop :=
  sbv "_nested" <+: bv s ∨ sbv "«_nested" <+: bv s

private theorem NestedText.mono {a b : Str} (ha : NestedText a) (h : bv a <+: bv b) : NestedText b :=
  ha.imp (·.trans h) (·.trans h)

private theorem NestedText.not_spelling {s : Str} (hn : NestedText s) : ¬ SpellingText s := by
  intro hsp
  obtain ⟨K, hK, rfl⟩ := spellingText_mem hsp
  have bad : ¬ sbv "_nested" <+: sbv K ∧ ¬ sbv "«_nested" <+: sbv K := by
    simp only [spellingStrings, List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Layered.Session.sbv_eq_encode]; decide)
  rw [NestedText, bv_strOfString (strOfString_toStr (lit_fits K (rec_safe_spellings K hK).1))] at hn
  exact hn.elim bad.1 bad.2

private def NestedName (ev : env.Environment) (n : U32) : Prop :=
  n ≠ 0#u32 ∧ ∃ text, arenaCell ev.names n.val = some text ∧ NestedText text

private theorem NestedName.mono {ev ev' : env.Environment} {n : U32}
    (h : NestedName ev n) (extend : ArenaExtends ev.names ev'.names) : NestedName ev' n := by
  obtain ⟨hn, text, cell, display⟩ := h
  exact ⟨hn, text, extend _ _ cell, display⟩

structure NestedNameFrame (before after : env.Environment) : Prop where
  tables : NameTablesOK after
  compact : after.compact_name_intern = none
  declarations : DeclsKept before after
  growth : NamesGrow before after
  names : ArenaExtends before.names after.names
  keys : ArenaExtends before.name_keys after.name_keys
  spelling : ∀ text, SpellingText text → nameGet after text = nameGet before text
  total : NameMapTotal before → NameMapTotal after
  journaled : ∀ snaps, EnvJournaled before snaps → EnvJournaled after snaps
  written : after.written = before.written
  nameMapFlat : after.name_map.flat = before.name_map.flat

private theorem NestedNameFrame.refl {e : env.Environment}
    (ht : NameTablesOK e) (hc : e.compact_name_intern = none) : NestedNameFrame e e :=
  ⟨ht, hc, .refl _, .refl _, .refl _, .refl _, (fun _ _ => rfl), id, (fun _ => id), rfl, rfl⟩

private theorem NestedNameFrame.trans {a b c : env.Environment}
    (ab : NestedNameFrame a b) (bc : NestedNameFrame b c) : NestedNameFrame a c :=
  ⟨bc.tables, bc.compact, ab.declarations.trans bc.declarations, ab.growth.trans bc.growth,
    ab.names.trans bc.names, ab.keys.trans bc.keys, (fun t ht => (bc.spelling t ht).trans (ab.spelling t ht)),
    bc.total ∘ ab.total, (fun snaps hj => bc.journaled snaps (ab.journaled snaps hj)),
    bc.written.trans ab.written, bc.nameMapFlat.trans ab.nameMapFlat⟩

private theorem nestedInternFrame {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} (tables : NameTablesOK ev) (nonroot : key ≠ .Root)
    (compact : ev'.compact_name_intern = none)
    (nonspelling : ∀ d, keyDisplay ev key = Result.ok (some d) → ¬ SpellingText d)
    (call : env.Environment.intern_name_in ev key buf true = Result.ok (n, ev', buf')) :
    NestedNameFrame ev ev' ∧ arenaCell ev'.name_keys n.val = some key := by
  obtain ⟨final, lookup, keyAt, keys⟩ := intern_name_tables tables call
  refine ⟨⟨final, compact, intern_name_kept call, intern_name_grow call,
    (intern_name_keep call tables.1).2, keys, ?_, ?_, ?_, ?_, intern_name_map_flat call⟩, keyAt⟩
  · intro text fixed
    rcases lookup text with equal | ⟨new, hdisplay, rfl, _⟩
    · exact equal
    · exact (nonspelling _ hdisplay fixed).elim
  · intro total text
    rcases lookup text with equal | ⟨_, _, _, read⟩
    · obtain ⟨result, read⟩ := total text
      exact ⟨result, equal.trans read⟩
    · exact ⟨some n, read⟩
  · intro snaps saved
    exact intern_name_journaled saved tables.1 tables.2.1 call
  · obtain ⟨_, _, _, _, _, _, _, shape, _⟩ := intern_name_in_frame nonroot call
    rw [shape]

private theorem strNameOrdinary {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ∃ buf buf', env.Environment.intern_name_in ev (.Str pre part) buf true = Result.ok (n, ev', buf') := by
  unfold env.Environment.str_name at h
  obtain ⟨buf, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, buf'⟩, step, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.str_name_in core.option.Option.as_mut at step
  simp only [hc, bind_ok] at step
  obtain ⟨partArc, hpart, step⟩ := bind_eq_ok step
  change Result.ok part = Result.ok partArc at hpart
  cases Result.ok_injective hpart
  exact ⟨buf, buf', by simpa only [← hc] using step⟩

private theorem numNameOrdinary {ev ev' : env.Environment} {pre n : U32} {dig : num_bigint.biguint.BigUint}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.num_name ev pre dig = Result.ok (n, ev')) :
    ∃ buf buf', env.Environment.intern_name_in ev (.Num pre dig) buf true = Result.ok (n, ev', buf') := by
  unfold env.Environment.num_name at h
  obtain ⟨buf, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, buf'⟩, step, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.num_name_in core.option.Option.as_mut at step
  simp only [hc, bind_ok, Aeneas.Std.uncurry_apply_pair] at step
  exact ⟨buf, buf', by simpa only [← hc] using step⟩

private theorem nestedChildDisplay {ev : env.Environment} {pre : U32} {key : env.NameKey} {d : alloc.sync.Arc Str}
    (parent : NestedName ev pre)
    (shape : (∃ part, key = .Str pre part) ∨ ∃ digit, key = .Num pre digit)
    (h : keyDisplay ev key = Result.ok (some d)) : NestedText d := by
  obtain ⟨hne, text, cell, named⟩ := parent
  have inherited : ∃ p, arenaCell ev.names pre.val = some p ∧ bv p <+: bv d := by
    rcases shape with ⟨part, rfl⟩ | ⟨digit, rfl⟩
    · obtain ⟨p, read, tail, same⟩ := stringDisplayParent hne h
      exact ⟨p, read, same.symm ▸ (List.prefix_append ..)⟩
    · exact numDisplayParent hne h
  obtain ⟨p, read, pfx⟩ := inherited
  rw [cell] at read
  cases Option.some.inj read
  exact named.mono pfx

private theorem nestedChildIntern {ev ev' : env.Environment} {n pre : U32} {key : env.NameKey}
    {buf buf' : String} (ht : NameTablesOK ev) (hc : ev'.compact_name_intern = none)
    (parent : NestedName ev pre)
    (shape : (∃ part, key = .Str pre part) ∨ ∃ digit, key = .Num pre digit)
    (h : env.Environment.intern_name_in ev key buf true = .ok (n, ev', buf')) :
    NestedNameFrame ev ev' ∧ NestedName ev' n := by
  obtain ⟨frame, keyAt⟩ := nestedInternFrame ht (by rcases shape with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro eq <;> cases eq) hc
    (fun d hd => (nestedChildDisplay parent shape hd).not_spelling) h
  have pos : 0 < n.val := by
    by_contra hn
    have hz : n.val = 0 := by omega
    rw [hz, frame.tables.2.2.2.1] at keyAt
    rcases shape with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases keyAt
  obtain ⟨d, display, cell⟩ := frame.tables.2.2.2.2.2.2.2.2 n.val key pos keyAt
  exact ⟨frame, (fun he => by subst n; simp at pos), d, cell,
    nestedChildDisplay (parent.mono frame.names) shape display⟩

private theorem replacePrefixNested (ev : env.Environment) (old new : U32) :
    ∀ (n : U32) (out : Option U32 × env.Environment),
      env.Environment.replace_prefix ev n old new = Result.ok out →
      NameTablesOK ev → ev.compact_name_intern = none → NestedName ev new →
      NestedNameFrame ev out.2 ∧ (∀ a, out.1 = some a → NestedName out.2 a) := by
  partial_induct env.Environment.replace_prefix
  intro loop ih n out h ht hc hnew
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    exact ⟨.refl ht hc, fun a he => (Option.some.inj he) ▸ hnew⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨key, _, h⟩ := bind_eq_ok h
    obtain ⟨clone, _, h⟩ := bind_eq_ok h
    cases clone with
    | Root =>
      cases Result.ok_injective h
      exact ⟨.refl ht hc, fun a he => by cases he⟩
    | Str pre component =>
      obtain ⟨⟨head, active⟩, recur, h⟩ := bind_eq_ok h
      obtain ⟨frame, nested⟩ := ih _ _ recur ht hc hnew
      cases head with
      | none =>
        cases Result.ok_injective h
        exact ⟨frame, fun a he => by cases he⟩
      | some head =>
        obtain ⟨part, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨result, final⟩, step, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨_, _, intern⟩ := strNameOrdinary frame.compact step
        obtain ⟨lastFrame, named⟩ := nestedChildIntern frame.tables (str_name_compact frame.compact step)
          (nested head rfl) (.inl ⟨part, rfl⟩) intern
        exact ⟨frame.trans lastFrame, fun a he => (Option.some.inj he) ▸ named⟩
    | Num pre digit =>
      obtain ⟨⟨head, active⟩, recur, h⟩ := bind_eq_ok h
      obtain ⟨frame, nested⟩ := ih _ _ recur ht hc hnew
      cases head with
      | none =>
        cases Result.ok_injective h
        exact ⟨frame, fun a he => by cases he⟩
      | some head =>
        obtain ⟨⟨result, final⟩, step, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨_, _, intern⟩ := numNameOrdinary frame.compact step
        obtain ⟨lastFrame, named⟩ := nestedChildIntern frame.tables (num_name_compact frame.compact step)
          (nested head rfl) (.inr ⟨digit, rfl⟩) intern
        exact ⟨frame.trans lastFrame, fun a he => (Option.some.inj he) ▸ named⟩

private theorem prefixBeforeBoundary {pat base tail : List Nat} {boundary : Nat} (nonDot : boundary ∉ pat)
    (h : pat <+: base ++ boundary :: tail) : pat <+: base := by
  obtain ⟨suffix, same⟩ := h
  by_cases short : pat.length ≤ base.length
  · have taken := congrArg (List.take pat.length) same
    have approach : pat = List.take pat.length base := by
      simpa only [List.take_left, List.take_append_of_le_length short] using taken
    exact ⟨base.drop pat.length,
      (congrArg (· ++ base.drop pat.length) approach).trans (List.take_append_drop pat.length base)⟩
  · have inPat : base.length < pat.length := by omega
    have read := congrArg (fun xs : List Nat => xs[base.length]?) same
    rw [List.getElem?_append_left inPat,
      List.getElem?_append_right (Nat.le_refl base.length), Nat.sub_self] at read
    exact (nonDot (List.mem_of_getElem? read)).elim

private theorem NestedText.before_dot {base child : Str} {tail : List Nat}
    (shape : bv child = bv base ++ 46 :: tail) (hn : NestedText child) : NestedText base := by
  unfold NestedText at hn ⊢
  rw [shape] at hn
  exact hn.imp (prefixBeforeBoundary (by rw [Layered.Session.sbv_eq_encode]; decide))
    (prefixBeforeBoundary (by rw [Layered.Session.sbv_eq_encode]; decide))

private theorem nestedText_head {s : Str} (hn : NestedText s) :
    (bv s).head? = some 95 ∨ (bv s).head? = some 194 := by
  rcases hn with ⟨tail, h⟩ | ⟨tail, h⟩
  · left
    have root : sbv "_nested" = [95, 110, 101, 115, 116, 101, 100] := by
      rw [Layered.Session.sbv_eq_encode]
      decide
    rw [← h, root]
    rfl
  · right
    have root : sbv "«_nested" = [194, 171, 95, 110, 101, 115, 116, 101, 100] := by
      rw [Layered.Session.sbv_eq_encode]
      decide
    rw [← h, root]
    rfl

private theorem nameKeyCell {ev : env.Environment} {n : U32} {key : env.NameKey}
    (h : env.Environment.name_key ev n = Result.ok key) : arenaCell ev.name_keys n.val = some key := by
  unfold env.Environment.name_key at h
  simp only [lift, bind_ok] at h
  simpa only [cast_usize_val] using (arenaCell_of_index (α := env.NameKey) h)

private theorem needsEscape_of_guillemet {part : Str}
    (begins : sbv "«" <+: bv part) (h : env.needs_escape part = .ok false) : False := by
  have guillemet : sbv "«" = [194, 171] := by
    rw [Layered.Session.sbv_eq_encode]
    decide
  obtain ⟨tail, bytes⟩ := begins
  rw [guillemet] at bytes
  unfold bv at bytes
  have len : 2 ≤ part.val.length := by
    have := congrArg List.length bytes
    simp at this
    omega
  have atZero : part.val[0] = 194#u8 := by
    apply UScalar.eq_of_val_eq
    have := congrArg (fun l : List Nat => l[0]?) bytes
    simpa [List.getElem?_map, List.getElem?_eq_getElem (by omega : 0 < part.val.length)] using this.symm
  have atOne : part.val[1] = 171#u8 := by
    apply UScalar.eq_of_val_eq
    have := congrArg (fun l : List Nat => l[1]?) bytes
    simpa [List.getElem?_map, List.getElem?_eq_getElem (by omega : 1 < part.val.length)] using this.symm
  have readZero (b : U8) (read : Slice.index_usize part 0#usize = .ok b) :
      b = 194#u8 := by
    have hr := Layered.Nbe.slice_index_usize_eq read
    simpa [List.getElem?_eq_getElem (by omega : 0 < part.val.length), atZero] using hr.symm
  have readOne (b : U8) (read : Slice.index_usize part 1#usize = .ok b) :
      b = 171#u8 := by
    have hr := Layered.Nbe.slice_index_usize_eq read
    simpa [List.getElem?_eq_getElem (by omega : 1 < part.val.length), atOne] using hr.symm
  unfold env.needs_escape at h
  obtain ⟨bs, hbs, h⟩ := bind_eq_ok h
  simp only [core.str.Str.as_bytes] at hbs
  cases Result.ok_injective hbs
  obtain ⟨empty, hemp, h⟩ := bind_eq_ok h
  simp only [core.slice.Slice.is_empty] at hemp
  cases Result.ok_injective hemp
  split at h
  · cases Result.ok_injective h
  · obtain ⟨b, read, h⟩ := bind_eq_ok h
    have hb := readZero _ read
    subst b
    simp only [show (194#u8) ≠ 35#u8 by decide, ↓reduceIte] at h
    obtain ⟨branch, call, h⟩ := bind_eq_ok h
    change env.needs_escape_loop (show Slice U8 from part) 0#usize 194#u8 = .ok branch at call
    rw [env.needs_escape_loop.eq_1] at call
    split at call
    · obtain ⟨b, read, call⟩ := bind_eq_ok call
      have hb := readZero _ read
      subst b
      simp only [show (194#u8) ≠ 46#u8 by decide, ↓reduceIte, read, bind_ok] at call
      have one : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
        apply UScalar.eq_of_val_eq
        have hsize : part.val.length ≤ Usize.max := by
          have := Slice.len_val part
          scalar_tac
        rw [Leap.Refinement.Models.usize_wrapping_succ_val 0#usize (len := part.val.length)
          (by scalar_tac) hsize]
        decide
      have bound : 1#usize < Slice.len part := by
        have := Slice.len_val part
        scalar_tac
      simp only [one, lift, bind_ok, bound, ↓reduceIte, Aeneas.Std.bind_assoc] at call
      obtain ⟨byte, hbyte, call⟩ := bind_eq_ok call
      have second := readOne byte hbyte
      subst byte
      simp only [bind_ok, ↓reduceIte] at call
      cases Result.ok_injective call
      cases Result.ok_injective h
    · rename_i bad
      have := Slice.len_val part
      scalar_tac

private theorem nestedNameKeyDisplay {ev : env.Environment} {n : U32} {key : env.NameKey}
    (tables : NameTablesOK ev) (named : NestedName ev n)
    (hkey : env.Environment.name_key ev n = Result.ok key) :
    ∃ d, keyDisplay ev key = Result.ok (some d) ∧ NestedText d := by
  obtain ⟨hne, text, cell, htext⟩ := named
  have pos : 0 < n.val := by
    by_contra hn
    exact hne (UScalar.eq_of_val_eq (by simpa using Nat.eq_zero_of_not_pos hn))
  obtain ⟨d, display, read⟩ :=
    tables.2.2.2.2.2.2.2.2 n.val key pos (nameKeyCell hkey)
  rw [cell] at read
  cases Option.some.inj read
  exact ⟨_, display, htext⟩

private theorem nestedNameStringParent {ev : env.Environment} {n pre : U32}
    {part : alloc.sync.Arc Str} (tables : NameTablesOK ev) (named : NestedName ev n)
    (read : env.Environment.name_key ev n = Result.ok (.Str pre part)) (hne : pre ≠ 0#u32) :
    NestedName ev pre := by
  obtain ⟨d, display, htext⟩ := nestedNameKeyDisplay tables named read
  obtain ⟨p, cell, _, shape⟩ := stringDisplayParent hne display
  exact ⟨hne, p, cell, NestedText.before_dot shape htext⟩

private theorem nestedNameNumericParent {ev : env.Environment} {n pre : U32}
    {digit : num_bigint.biguint.BigUint} (tables : NameTablesOK ev) (named : NestedName ev n)
    (read : env.Environment.name_key ev n = Result.ok (.Num pre digit)) :
    NestedName ev pre := by
  obtain ⟨d, display, htext⟩ := nestedNameKeyDisplay tables named read
  unfold keyDisplay at display
  obtain ⟨⟨value, _⟩, hformat, display⟩ := bind_eq_ok display
  cases Result.ok_injective display
  obtain ⟨_, hroot, hstep⟩ := num_display_bytes hformat
  by_cases hne : pre = 0#u32
  · have head := nestedText_head htext
    rw [hroot hne] at head
    cases head with
    | inl h => cases h
    | inr h => cases h
  · obtain ⟨p, cell, shape⟩ := hstep hne
    exact ⟨hne, p, cell, NestedText.before_dot shape htext⟩

private theorem nestedRootComponent {ev : env.Environment} {part : Str} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str 0#u32 part) = .ok (some d)) (named : NestedText d) :
    sbv "_nested" <+: bv part := by
  rcases stringDisplayRootCases h with ⟨eq, escape⟩ | eq
  · rw [NestedText, eq] at named
    rcases named with named | named
    · exact named
    · exact (needsEscape_of_guillemet (show sbv "«" <+: bv part from
        (show sbv "«" <+: sbv "«_nested" by simp only [Layered.Session.sbv_eq_encode]; decide).trans named) escape).elim
  · unfold NestedText at named
    rw [eq] at named
    simp only [Layered.Session.sbv_eq_encode] at named
    change ([95, 110, 101, 115, 116, 101, 100] : List Nat) <+:
        [194, 171] ++ bv part ++ [194, 187] ∨
      ([194, 171, 95, 110, 101, 115, 116, 101, 100] : List Nat) <+:
        [194, 171] ++ bv part ++ [194, 187] at named
    rcases named with ⟨_, impossible⟩ | ⟨suffix, same⟩
    · cases impossible
    · have htail : [95, 110, 101, 115, 116, 101, 100] ++ suffix = bv part ++ [194, 187] := by
        exact List.cons.inj (List.cons.inj same).2 |>.2
      rw [Layered.Session.sbv_eq_encode]
      change [95, 110, 101, 115, 116, 101, 100] <+: bv part
      exact prefixBeforeBoundary (by decide : 194 ∉ [95, 110, 101, 115, 116, 101, 100]) ⟨suffix, htail⟩

private theorem nestedRootDisplay {ev : env.Environment} {part : Str} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str 0#u32 part) = .ok (some d))
    (named : sbv "_nested" <+: bv part) : NestedText d := by
  rcases stringDisplayRootBytes h with eq | eq
  · exact .inl (eq.symm ▸ named)
  · right
    rw [eq, show sbv "«_nested" = sbv "«" ++ sbv "_nested" by rw [← sbv_append]; rfl]
    obtain ⟨tail, ht⟩ := named
    exact ⟨tail ++ sbv "»", by simp [← ht, List.append_assoc]⟩

private theorem stringAppendBytes {suffix out : Str} {base text : String}
    (append : alloc.string.String.push_str text suffix = .ok base)
    (render : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref base = .ok out) :
    sbv text <+: bv out := by
  unfold alloc.string.String.push_str at append
  obtain ⟨decoded, _, append⟩ := bind_eq_ok append
  cases Result.ok_injective append
  rw [bv_strOfString render, sbv_append]
  exact List.prefix_append ..

private theorem appendAfterTail {ev : env.Environment} (ht : NameTablesOK ev) :
    ∀ n tail, env.Environment.append_after_loop0 n ev = Result.ok tail →
      NestedName ev n → NestedName ev tail := by
  partial_induct env.Environment.append_after_loop0
  intro loop ih n tail h named
  obtain ⟨key, read, h⟩ := bind_eq_ok h
  cases key with
  | Root => cases Result.ok_injective h; exact named
  | Str pre part => cases Result.ok_injective h; exact named
  | Num pre digit => exact ih _ _ h (nestedNameNumericParent ht named read)

private theorem nestedMacroParent {ev : env.Environment} {n pre : U32}
    {part : alloc.sync.Arc Str} (tables : NameTablesOK ev) (named : NestedName ev n)
    (read : env.Environment.name_key ev n = Result.ok (.Str pre part))
    (marker : part = toStr "_@" ∨ part = toStr "_hyg") :
    NestedName ev pre := by
  apply nestedNameStringParent tables named read
  intro root
  subst pre
  obtain ⟨d, display, text⟩ := nestedNameKeyDisplay tables named read
  have bytes : bv part = [95, 64] ∨ bv part = [95, 104, 121, 103] := by
    rcases marker with rfl | rfl
    · left
      rw [bv_strOfString (strOfString_toStr (lit_fits "_@" (by decide))), Layered.Session.sbv_eq_encode]
      decide
    · right
      rw [bv_strOfString (strOfString_toStr (lit_fits "_hyg" (by decide))), Layered.Session.sbv_eq_encode]
      decide
  have hnonempty : part.val ≠ [] := by
    intro hn
    simp [bv, hn] at bytes
  have hclean : ∀ b ∈ part.val, b.val ≠ 46 ∧ b.val ≠ 194 := by
    intro b hb
    have hm : b.val ∈ bv part := List.mem_map_of_mem hb
    rcases bytes with eq | eq <;> rw [eq] at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;> omega
  have hhead : ∀ b, part.val.head? = some b → b.val ≠ 35 := by
    intro b hb
    have first : (bv part).head? = some 95 := bytes.elim (fun h => h ▸ rfl) (fun h => h ▸ rfl)
    rw [bv, List.head?_map, hb] at first
    have eq : b.val = 95 := Option.some.inj first
    omega
  have eq := keyDisplay_root_plain display hnonempty hhead hclean
  rw [eq] at text
  unfold NestedText at text
  rcases bytes with same | same <;> rw [same, Layered.Session.sbv_eq_encode, Layered.Session.sbv_eq_encode] at text <;>
    exact (by decide : ¬ _) text

private theorem appendAfterMacroBase (ev : env.Environment) (n tail base pre : U32)
    (s : alloc.sync.Arc Str) (mark : Str) (tables : NameTablesOK ev) (hbase : NestedName ev base) :
    ∀ p out, env.Environment.append_after_loop1 ev n tail base pre s p mark = Result.ok out →
      (p = 0#u32 ∨ NestedName ev p) → NestedName ev out := by
  partial_induct env.Environment.append_after_loop1
  intro loop ih p out h hp
  obtain ⟨key, read, h⟩ := bind_eq_ok h
  have named : key ≠ .Root → NestedName ev p := by
    intro hk
    rcases hp with rfl | named
    · have cell := nameKeyCell read
      change arenaCell ev.name_keys 0 = some key at cell
      rw [tables.2.2.2.1] at cell
      exact (hk (Option.some.inj cell).symm).elim
    · exact named
  cases key with
  | Root =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact hbase
  | Num pre digit =>
    simp only [bind_ok] at h
    exact ih _ _ h (.inr (nestedNameNumericParent tables (named (by intro eq; cases eq)) read))
  | Str pre part =>
    obtain ⟨choice, selected, h⟩ := bind_eq_ok h
    obtain ⟨part', hpart, selected⟩ := bind_eq_ok selected
    change Result.ok part = Result.ok part' at hpart
    cases Result.ok_injective hpart
    obtain ⟨isMarker, matched, selected⟩ := bind_eq_ok selected
    split at selected
    · rename_i yes
      cases Result.ok_injective selected
      cases Result.ok_injective h
      have he : part = toStr "_@" := by
        have hdecision := str_eq_ok matched
        rw [yes] at hdecision
        exact of_decide_eq_true hdecision.symm
      exact nestedMacroParent tables (named (by intro h; cases h)) read (.inl he)
    · cases Result.ok_injective selected
      by_cases root : pre = 0#u32
      · exact ih _ _ h (.inl root)
      · exact ih _ _ h (.inr (nestedNameStringParent tables (named (by intro h; cases h)) read root))

private theorem nestedStrName {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (ht : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (nested : ∀ (active : env.Environment) (d : alloc.sync.Arc Str),
      ArenaWF active.names → ArenaExtends ev.names active.names →
      keyDisplay active (.Str pre part) = .ok (some d) → NestedText d)
    (h : env.Environment.str_name ev pre part = .ok (n, ev')) :
    NestedNameFrame ev ev' ∧ NestedName ev' n := by
  obtain ⟨_, _, intern⟩ := strNameOrdinary hc h
  obtain ⟨frame, key⟩ := nestedInternFrame ht (by intro eq; cases eq) (str_name_compact hc h)
    (fun d hd => (nested _ d ht.1 (.refl _) hd).not_spelling) intern
  have pos : 0 < n.val := by
    by_contra hn
    have hz : n.val = 0 := by omega
    rw [hz, frame.tables.2.2.2.1] at key
    cases key
  obtain ⟨d, display, cell⟩ := frame.tables.2.2.2.2.2.2.2.2 n.val (.Str pre part) pos key
  exact ⟨frame, (fun he => by subst n; simp at pos), d, cell,
    nested ev' d frame.tables.1 frame.names display⟩

private theorem appendAfterNested {ev ev' : env.Environment} {n out : U32} {suffix : Str}
    (tables : NameTablesOK ev) (compact : ev.compact_name_intern = none) (named : NestedName ev n)
    (h : env.Environment.append_after ev n suffix = .ok (out, ev')) :
    NestedNameFrame ev ev' ∧ NestedName ev' out := by
  unfold env.Environment.append_after at h
  obtain ⟨tail, tailStep, h⟩ := bind_eq_ok h
  obtain ⟨key, read, h⟩ := bind_eq_ok h
  obtain ⟨base, baseStep, h⟩ := bind_eq_ok h
  have baseNamed : NestedName ev base := by
    cases key with
    | Root => cases Result.ok_injective baseStep; exact named
    | Num pre digit => cases Result.ok_injective baseStep; exact named
    | Str pre component =>
      obtain ⟨s, hs, baseStep⟩ := bind_eq_ok baseStep
      change Result.ok component = Result.ok s at hs
      cases Result.ok_injective hs
      obtain ⟨test, checked, baseStep⟩ := bind_eq_ok baseStep
      split at baseStep
      · rename_i yes
        have matchMarker : component = toStr "_hyg" := by
          have hd := str_eq_ok checked
          rw [yes] at hd
          exact of_decide_eq_true hd.symm
        have tailNamed := appendAfterTail tables _ _ tailStep named
        have preNamed := nestedMacroParent tables tailNamed read (.inr matchMarker)
        exact appendAfterMacroBase ev n tail n pre component (toStr "_hyg") tables named
          pre base baseStep (.inr preNamed)
      · cases Result.ok_injective baseStep
        exact named
  obtain ⟨baseKey, readBase, h⟩ := bind_eq_ok h
  obtain ⟨shape, cloned, h⟩ := bind_eq_ok h
  rw [nameKey_clone] at cloned
  cases Result.ok_injective cloned
  obtain ⟨⟨mid, value⟩, hAppend, h⟩ := bind_eq_ok h
  have update : NestedNameFrame ev mid ∧ NestedName mid value := by
    cases baseKey with
    | Root =>
      obtain ⟨⟨n', ev'⟩, step, hAppend⟩ := bind_eq_ok hAppend
      cases Result.ok_injective hAppend
      exact nestedStrName tables compact
        (fun _ _ wf extend hd => nestedChildDisplay (baseNamed.mono extend) (.inl ⟨suffix, rfl⟩) hd) step
    | Num pre digit =>
      obtain ⟨⟨n', ev'⟩, step, hAppend⟩ := bind_eq_ok hAppend
      cases Result.ok_injective hAppend
      exact nestedStrName tables compact
        (fun _ _ wf extend hd => nestedChildDisplay (baseNamed.mono extend) (.inl ⟨suffix, rfl⟩) hd) step
    | Str pre component =>
      simp only [lift, bind_ok, alloc.sync.Arc.deref,
        alloc.string.String.push_str, Aeneas.Std.bind_assoc] at hAppend
      iterate 2 obtain ⟨_, _, hAppend⟩ := bind_eq_ok hAppend
      obtain ⟨_, cap, hAppend⟩ := bind_eq_ok hAppend
      rename_i initial
      have empty : initial = "" := by
        unfold alloc.string.String.with_capacity at cap
        split at cap
        · exact (Result.ok_injective cap).symm
        · simp at cap
      subst initial
      obtain ⟨decoded, hdecode, hAppend⟩ := bind_eq_ok hAppend
      obtain ⟨suffixText, _, hAppend⟩ := bind_eq_ok hAppend
      obtain ⟨part, hpart, hAppend⟩ := bind_eq_ok hAppend
      obtain ⟨⟨n', ev'⟩, step, hAppend⟩ := bind_eq_ok hAppend
      cases Result.ok_injective hAppend
      by_cases root : pre = 0#u32
      · subst pre
        obtain ⟨_, display, nested⟩ := nestedNameKeyDisplay tables baseNamed readBase
        have bytes := nestedRootComponent display nested
        have grown : bv component <+: bv part := by
          rw [bv_strOfString hpart, sbv_append, sbv_append, sbv_empty, List.nil_append,
            ← bv_stringOfStr hdecode]
          exact List.prefix_append ..
        exact nestedStrName tables compact
          (fun _ _ _ _ hd => nestedRootDisplay hd (bytes.trans grown)) step
      · have pn := nestedNameStringParent tables baseNamed readBase root
        exact nestedStrName tables compact
          (fun _ _ wf extend hd => nestedChildDisplay (pn.mono extend) (.inl ⟨part, rfl⟩) hd) step
  obtain ⟨frame, named'⟩ := update
  split at h
  · cases Result.ok_injective h
    exact ⟨frame, named'⟩
  · split at h
    · cases Result.ok_injective h
      exact ⟨frame, named'⟩
    · obtain ⟨⟨option, final⟩, replace, h⟩ := bind_eq_ok h
      obtain ⟨nextFrame, nextNamed⟩ :=
        replacePrefixNested _ _ _ _ _ replace frame.tables frame.compact named'
      cases option with
      | none => simp [core.option.Option.expect] at h
      | some found =>
        obtain ⟨selected, select, h⟩ := bind_eq_ok h
        simp [core.option.Option.expect, Result.ofOption] at select
        subst selected
        cases Result.ok_injective h
        exact ⟨frame.trans nextFrame, nextNamed _ rfl⟩

private theorem rootPlain {ev : env.Environment} {part : Str} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str 0#u32 part) = .ok (some d)) (hne : part.val ≠ [])
    (hh : ∀ x, part.val.head? = some x → x.val ≠ 35) (hb : ∀ x ∈ part.val, x.val ≠ 46 ∧ x.val ≠ 194) :
    d = part := by
  unfold keyDisplay at h
  obtain ⟨⟨display, scratch⟩, hformat, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.format_str_display at hformat
  simp only [↓reduceIte, lift, bind_ok, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at hformat
  obtain ⟨b, hb', hformat⟩ := bind_eq_ok hformat
  rw [needs_escape_plain hb' hne hh hb] at hformat
  simp only [Bool.false_eq_true, ↓reduceIte] at hformat
  exact (Prod.mk.inj (Result.ok_injective hformat)).1.symm

private theorem nestedRootFrame {ev ev' : env.Environment} {n : U32}
    (ht : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (h : env.Environment.name ev (toStr "_nested") = .ok (n, ev')) :
    NestedNameFrame ev ev' ∧ NestedName ev' n := by
  let text := toStr "_nested"
  have bytes : bv text = sbv "_nested" :=
    bv_strOfString (strOfString_toStr (lit_fits "_nested" (by decide)))
  have namedText : NestedText text := .inl (bytes.symm ▸ (by exact ⟨[], List.append_nil _⟩))
  have literal : bv text = [95, 110, 101, 115, 116, 101, 100] := by
    rw [bytes, Layered.Session.sbv_eq_encode]
    decide
  unfold env.Environment.name at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨lookup, hlookup, h⟩ := bind_eq_ok h
  cases lookup with
  | some _ =>
    cases Result.ok_injective h
    have read := ht.2.2.2.2.2.1 text n hlookup
    refine ⟨.refl ht hc, ?_, text, read, namedText⟩
    intro root
    subst n
    have eq := Option.some.inj (read.symm.trans ht.2.2.2.2.1)
    have impossible := congrArg bv eq
    rw [literal, bv_strOfString (strOfString_toStr (lit_fits "" (by decide))), sbv_empty] at impossible
    cases impossible
  | none =>
    have hlen : 0 < text.val.length := by
      have := congrArg List.length literal
      simp [bv] at this
      omega
    have clean : ∀ b ∈ text.val, b.val ≠ 46 := by
      intro b hb
      have hm : b.val ∈ bv text := List.mem_map_of_mem hb
      rw [literal] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      omega
    obtain ⟨allBytes, hBytes, h⟩ := bind_eq_ok h
    simp only [core.str.Str.as_bytes] at hBytes
    cases Result.ok_injective hBytes
    have step := (name_loop_plain text text ev 0#u32 0#usize 0#usize (n, ev') h rfl clean hlen).2
      (Nat.zero_le _) rfl rfl
    exact nestedStrName ht hc
      (fun _ _ _ _ hd => nestedRootDisplay hd (bytes.symm ▸ (by exact ⟨[], List.append_nil _⟩))) step

private theorem auxNameLoopFrame (j : U32) :
    ∀ (nst : inductive.Nested) (inp : parse.Input) out,
      inductive.Nested.auxiliary_name_loop nst inp j = .ok out →
      NameTablesOK inp.env → inp.env.compact_name_intern = none →
      out.2.1 = { inp with env := out.2.1.env } ∧
      NestedNameFrame inp.env out.2.1.env ∧ NestedName out.2.1.env out.2.2 ∧
      ∀ rows, EnvRows out.2.1.env rows → rows out.2.2 = none := by
  partial_induct inductive.Nested.auxiliary_name_loop
  intro loop ih nst inp out h ht hc
  obtain ⟨⟨rootName, opened⟩, hroot, h⟩ := bind_eq_ok h
  obtain ⟨first, rooted⟩ := nestedRootFrame ht hc hroot
  obtain ⟨⟨option, renamed⟩, replace, h⟩ := bind_eq_ok h
  obtain ⟨second, subName⟩ :=
    replacePrefixNested _ _ _ _ _ replace first.tables first.compact rooted
  cases option with
  | none => simp [core.option.Option.unwrap, Result.ofOption] at h
  | some b =>
    obtain ⟨unwrapped, unwrap, h⟩ := bind_eq_ok h
    change Result.ok b = Result.ok unwrapped at unwrap
    cases Result.ok_injective unwrap
    iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨aux, final⟩, append, h⟩ := bind_eq_ok h
    obtain ⟨third, auxNamed⟩ := appendAfterNested second.tables second.compact (subName b rfl) append
    have frame := (first.trans second).trans third
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    obtain ⟨taken, hTaken, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨eq, nextFrame, nextNamed⟩ := ih _ _ _ h frame.tables frame.compact
      exact ⟨eq, frame.trans nextFrame, nextNamed⟩
    · rename_i notTaken
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      split at h
      · obtain ⟨eq, nextFrame, nextNamed, nextFresh⟩ := ih _ _ _ h frame.tables frame.compact
        exact ⟨eq, frame.trans nextFrame, nextNamed, nextFresh⟩
      · cases Result.ok_injective h
        refine ⟨rfl, frame, auxNamed, ?_⟩
        intro rows er
        have lookup := er.map aux
        simp only [lookupDeclInMap] at lookup
        cases Result.ok_injective hm
        have eq := Bool.eq_false_of_not_eq_true notTaken
        simp only [storage.Map.contains_key, alloc.sync.Arc.deref, lookup, bind_ok, core.option.Option.is_some, eq] at hTaken
        cases hr : rows aux <;> simp [hr] at hTaken ⊢

private theorem reserveIsSpelling {text : Str} (member : text ∈ reservedTexts) :
    SpellingText text := by
  simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · refine ⟨11, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨13, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨12, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨3, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨2, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl

private theorem pushDecimalPrefix (text : String) :
    ∀ n out, env.push_decimal text n = Result.ok out → ∃ D, out = text ++ D := by
  partial_induct env.push_decimal
  intro loop ih n out h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨base, step, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨D₁, rfl⟩ := ih _ _ step
    obtain ⟨D₂, rfl⟩ := Layered.Session.push_digit_prefix h
    exact ⟨D₁ ++ D₂, by simp [String.append_assoc]⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact Layered.Session.push_digit_prefix h

private theorem recNameFrame {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (ht : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (prefixBytes : sbv "rec" <+: bv part)
    (h : env.Environment.str_name ev pre part = .ok (n, ev')) :
    NestedNameFrame ev ev' ∧ RecGood ev' n := by
  obtain ⟨_, _, intern⟩ := strNameOrdinary hc h
  obtain ⟨frame, key⟩ := nestedInternFrame ht (by intro eq; cases eq) (str_name_compact hc h)
    (fun _ display => recComponent_not_spelling prefixBytes display) intern
  have pos : 0 < n.val := by
    by_contra hn
    have hz : n.val = 0 := by omega
    rw [hz, frame.tables.2.2.2.1] at key
    cases key
  obtain ⟨d, display, cell⟩ := frame.tables.2.2.2.2.2.2.2.2 n.val (.Str pre part) pos key
  refine ⟨frame, frame.tables.1.some_lt cell, fun text htext reserved => ?_⟩
  rw [cell] at htext
  cases Option.some.inj htext
  exact recComponent_not_spelling prefixBytes display (reserveIsSpelling reserved)

/-- Interning the reserved recursor name `p.rec` keeps the nested name frame. -/
theorem reservedRecNameFrame {ev ev' : env.Environment} {pre n : U32}
    (ht : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre (toStr "rec") = .ok (n, ev')) : NestedNameFrame ev ev' :=
  (recNameFrame ht hc (by rw [bv_strOfString (strOfString_toStr (lit_fits "rec" (by decide)))]) h).1

private theorem vecPushValues {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

private theorem recNameSuffix {prefixText decimal : String} {i : U64} {part : Str}
    (start : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "rec_") = .ok prefixText)
    (digits : env.push_decimal prefixText i = .ok decimal)
    (render : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref decimal = .ok part) :
    sbv "rec" <+: bv part := by
  obtain ⟨D, rfl⟩ := pushDecimalPrefix _ _ _ digits
  have bytes := bv_stringOfStr start
  rw [bv_strOfString (strOfString_toStr (lit_fits "rec_" (by decide)))] at bytes
  rw [bv_strOfString render, sbv_append, ← bytes]
  exact (show sbv "rec" <+: sbv "rec_" by rw [Layered.Session.sbv_eq_encode, Layered.Session.sbv_eq_encode]; decide).trans
    (List.prefix_append ..)

private theorem nestedRecNamesLoop (inds : Slice inductive.Ind) (nst : inductive.Nested) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind))
      (inp : parse.Input) (names : alloc.vec.Vec U32) (map : alloc.vec.Vec (U32 × U32)) out,
      inductive.Nested.recursor_names_loop inds it nst inp names map = .ok out →
      ∀ tailNames tailMap, out.1 = .Ok (tailNames, tailMap) →
      NameTablesOK inp.env → inp.env.compact_name_intern = none →
      (∀ n ∈ names.val, RecGood inp.env n) → (∀ p ∈ map.val, RecGood inp.env p.2) →
      out.2 = { inp with env := out.2.env } ∧ NestedNameFrame inp.env out.2.env ∧
      names.val.length + (it.iter.slice.val.length - it.iter.i) = tailNames.val.length ∧
      (∀ n ∈ tailNames.val, RecGood out.2.env n) ∧ (∀ p ∈ tailMap.val, RecGood out.2.env p.2) := by
  partial_induct inductive.Nested.recursor_names_loop
  intro loop ih it inp names map out h tailNames tailMap success ht hc goodNames goodMap
  obtain ⟨⟨next, nextIt⟩, hNext, h⟩ := bind_eq_ok h
  rcases enumerate_next_cases hNext with ⟨finished, rfl⟩ | ⟨more, rfl, sliceEq, indexEq, _⟩
  · cases Result.ok_injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj success)
    exact ⟨rfl, .refl ht hc, by omega, goodNames, goodMap⟩
  · obtain ⟨⟨old, firstEnv⟩, holdName, h⟩ := bind_eq_ok h
    obtain ⟨_, start, h⟩ := bind_eq_ok h
    iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, digits, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, render, h⟩ := bind_eq_ok h
    obtain ⟨⟨new, nextEnv⟩, hnewName, h⟩ := bind_eq_ok h
    have oldPrefix : sbv "rec" <+: bv (toStr "rec") := by
      rw [bv_strOfString (strOfString_toStr (lit_fits "rec" (by decide)))]
    obtain ⟨first, goodOld⟩ := recNameFrame ht hc oldPrefix holdName
    obtain ⟨second, goodNew⟩ := recNameFrame first.tables first.compact
      (recNameSuffix start digits render) hnewName
    have both := first.trans second
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      cases success
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        cases success
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          cases success
        · obtain ⟨names', pushNames, h⟩ := bind_eq_ok h
          obtain ⟨map', pushMap, h⟩ := bind_eq_ok h
          have namesEq := vecPushValues pushNames
          have mapEq := vecPushValues pushMap
          have keptNames : ∀ n ∈ names'.val, RecGood nextEnv n := by
            intro n mem
            rw [namesEq, List.mem_append, List.mem_singleton] at mem
            rcases mem with mem | rfl
            · exact (goodNames _ mem).mono ht.1 both.tables.1 both.names
            · exact goodOld.mono first.tables.1 second.tables.1 second.names
          have keptMap : ∀ p ∈ map'.val, RecGood nextEnv p.2 := by
            intro p mem
            rw [mapEq, List.mem_append, List.mem_singleton] at mem
            rcases mem with mem | rfl
            · exact (goodMap _ mem).mono ht.1 both.tables.1 both.names
            · exact goodNew
          obtain ⟨eq, frame, len, hn, hm⟩ :=
            ih _ _ _ _ _ h _ _ success both.tables both.compact keptNames keptMap
          refine ⟨eq, both.trans frame, ?_, hn, hm⟩
          rw [sliceEq, indexEq, namesEq] at len
          simp only [List.length_append, List.length_cons, List.length_nil] at len
          omega

/-- Without a local name supply, requesting a name returns none and leaves the state unchanged. -/
theorem freshLocalNameNone {nst nst' : inductive.Nested} {len : Usize} {r}
    (noneLocal : nst.local_names = none)
    (h : inductive.Nested.fresh_local_name nst len = .ok (r, nst')) :
    r = .Ok none ∧ nst' = nst := by
  unfold inductive.Nested.fresh_local_name core.option.Option.as_mut at h
  simp only [noneLocal, bind_ok] at h
  have eq : { nst with local_names := none } = nst := by cases nst; simp_all
  change Result.ok (.Ok none, { nst with local_names := none }) = Result.ok (r, nst') at h
  rw [eq] at h
  exact Prod.mk.inj (Result.ok_injective h).symm

/-- The non-template name allocator skips every former already in the expanded block. -/
private theorem auxiliary_name_loop_mapping (j : U32) :
    ∀ (self : inductive.Nested) (inp : parse.Input)
      (out : inductive.Nested × parse.Input × U32),
      inductive.Nested.auxiliary_name_loop self inp j = .ok out →
      out.1 = { self with next := out.1.next } ∧
        ∀ i ∈ self.inds.val, i.d.name ≠ out.2.2 := by
  partial_induct inductive.Nested.auxiliary_name_loop
  intro loop ih self inp out run
  dsimp only at run
  iterate 10 obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨taken, _, run⟩ := bind_eq_ok run
  cases taken
  · simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨it, hit, run⟩ := bind_eq_ok run
    obtain ⟨⟨occurs, it'⟩, hoccurs, run⟩ := bind_eq_ok run
    cases occurs
    · cases Result.ok_injective run
      refine ⟨rfl, ?_⟩
      unfold core.slice.Slice.iter at hit
      cases Result.ok_injective hit
      intro i hi
      have hall := any_false (Q := fun ind : inductive.Ind => ind.d.name ≠ _) slice_pops
        (fun ind b n' test => by
          change Result.ok (decide (ind.d.name = _), _) = .ok (b, n') at test
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective test)
          exact ⟨rfl, fun no => of_decide_eq_false no⟩) _ _ _ hoccurs rfl
      exact hall i (by simpa [sliceRest, alloc.vec.Vec.deref, Slice.from_val] using hi)
    · obtain ⟨fields, fresh⟩ := ih _ _ _ run
      exact ⟨fields, fresh⟩
  · simp only [↓reduceIte] at run
    obtain ⟨fields, fresh⟩ := ih _ _ _ run
    exact ⟨fields, fresh⟩

/-- The non-template auxiliary allocator changes only the counter and skips all existing formers. -/
theorem auxiliary_name_mapping {self out : inductive.Nested} {inp inp' : parse.Input} {j aux : U32}
    (hnone : self.local_names = none)
    (h : inductive.Nested.auxiliary_name self inp j = .ok (.Ok aux, out, inp')) :
    out = { self with next := out.next } ∧
      ∀ i ∈ self.inds.val, i.d.name ≠ aux := by
  unfold inductive.Nested.auxiliary_name at h
  iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, mid⟩, fresh, h⟩ := bind_eq_ok h
  obtain ⟨verdict, same⟩ := freshLocalNameNone hnone fresh
  rw [verdict, same] at h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact auxiliary_name_loop_mapping j _ _ _ run

private theorem auxNameFresh {nst nst' : inductive.Nested} {inp out : parse.Input} {j aux : U32}
    (noneLocal : nst.local_names = none)
    (ht : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (h : inductive.Nested.auxiliary_name nst inp j = .ok (.Ok aux, nst', out)) :
    out = { inp with env := out.env } ∧
      NestedNameFrame inp.env out.env ∧ NestedName out.env aux ∧ nst'.local_names = none ∧
      ∀ rows, EnvRows out.env rows → rows aux = none := by
  have fieldsOut := (auxiliary_name_mapping noneLocal h).1
  unfold inductive.Nested.auxiliary_name at h
  iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, nst0⟩, fresh, h⟩ := bind_eq_ok h
  obtain ⟨returned, same⟩ := freshLocalNameNone noneLocal fresh
  rw [returned, same] at h
  obtain ⟨⟨nst1, s1, n⟩, call, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨fields, names, nested, absent⟩ := auxNameLoopFrame j _ _ _ call ht hc
  exact ⟨fields, names, nested, by rw [fieldsOut]; exact noneLocal, absent⟩

/-- `Nested.instantiate_params` mutates only the term store `t`. -/
theorem nestedInstantiateFields {ns : inductive.Nested} {inp out : parse.Input}
    {e : U32} {params : Slice U32} {r}
    (h : inductive.Nested.instantiate_params ns inp e params = .ok (r, out)) :
    out = { inp with t := out.t } := by
  have loopKeeps : ∀ (it : core.slice.iter.Iter U32) (s : parse.Input) (e0 : U32) res,
      inductive.Nested.instantiate_params_loop it s e0 = .ok res → res.2 = { s with t := res.2.t } := by
    partial_induct inductive.Nested.instantiate_params_loop
    intro loop ih it s e0 res run
    unwind run
    all_goals first
      | (cases Result.ok_injective run; rfl)
      | (have fields := ih _ _ _ _ run; exact fields)
  unfold inductive.Nested.instantiate_params at h
  unwind h
  exact loopKeeps _ _ _ _ h

/-- `Nested.bind` mutates only the term store `t`. -/
theorem nestedBindFields {ns : inductive.Nested} {inp out : parse.Input}
    {e r : U32} {lam : Bool}
    (h : inductive.Nested.bind ns inp e lam = .ok (r, out)) :
    out = { inp with t := out.t } := by
  unfold inductive.Nested.bind at h
  unwind h
  cases Result.ok_injective h
  rfl

private theorem auxCtorNameFrame {self next : inductive.Nested} {inp out : parse.Input}
    {j aux : U32} {idx : Usize} {cn : U32} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (noneLocal : self.local_names = none) (auxNamed : NestedName inp.env aux)
    (ht : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (h : inductive.Nested.add_auxiliary_ctor self inp j aux idx cn us params = .ok (r, next, out)) :
    out = { inp with t := out.t, env := out.env } ∧ NestedNameFrame inp.env out.env ∧
      next.local_names = none ∧ (∀ an, r = .Ok an → NestedName out.env an) := by
  unfold inductive.Nested.add_auxiliary_ctor at h
  obtain ⟨d, _, h⟩ := bind_eq_ok h
  cases d with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨rfl, .refl ht hc, noneLocal, fun _ accepted => by cases accepted⟩
  | Ok d =>
    iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, self1⟩, fresh, h⟩ := bind_eq_ok h
    obtain ⟨returned, same⟩ := freshLocalNameNone noneLocal fresh
    rw [returned, same] at h
    obtain ⟨choice, selected, h⟩ := bind_eq_ok h
    obtain ⟨⟨o, ev⟩, hr, selected⟩ := bind_eq_ok selected
    have ⟨frame, nested⟩ := replacePrefixNested _ _ _ _ _ hr ht hc auxNamed
    obtain ⟨r, ho, selected⟩ := bind_eq_ok selected
    cases o with
    | none =>
      change Result.ok (.Err (toStr "constructor is outside inductive namespace")) = Result.ok r at ho
      cases Result.ok_injective ho
      obtain ⟨_, _, selected⟩ := bind_eq_ok selected
      cases Result.ok_injective selected
      cases Result.ok_injective h
      exact ⟨rfl, frame, noneLocal, fun _ accepted => by cases accepted⟩
    | some new =>
      change Result.ok (.Ok new) = Result.ok r at ho
      cases Result.ok_injective ho
      cases Result.ok_injective selected
      obtain ⟨⟨copied, t⟩, _, h⟩ := bind_eq_ok h
      cases copied with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨rfl, frame, noneLocal, fun _ accepted => by cases accepted⟩
      | Ok ty =>
        obtain ⟨⟨prepared, inp1⟩, instantiate, h⟩ := bind_eq_ok h
        have first := nestedInstantiateFields instantiate
        cases prepared with
        | Err err =>
          have envEq : inp1.env = ev := congrArg parse.Input.env first
          cases Result.ok_injective h
          exact ⟨by rw [first], envEq.symm ▸ frame, noneLocal, fun _ accepted => by cases accepted⟩
        | Ok applied =>
          obtain ⟨⟨cty, inp2⟩, bindCall, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          have fields : inp2 = { inp with t := inp2.t, env := ev } := by
            rw [nestedBindFields bindCall, first]
          have envEq : inp2.env = ev := congrArg parse.Input.env fields
          split at h
          · obtain ⟨_, _, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            exact ⟨by rw [envEq]; exact fields, envEq.symm ▸ frame, noneLocal,
              fun _ accepted => by cases accepted⟩
          · iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            refine ⟨by rw [envEq]; exact fields, envEq.symm ▸ frame, noneLocal, ?_⟩
            intro an accepted
            cases core.result.Result.Ok.inj accepted
            exact envEq.symm ▸ nested _ rfl

private theorem auxCtorNames {self next : inductive.Nested} {inp out : parse.Input}
    {j aux : U32} {idx : Usize} {cn an : U32} {us params : Slice U32}
    (noneLocal : self.local_names = none) (auxNamed : NestedName inp.env aux)
    (ht : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (h : inductive.Nested.add_auxiliary_ctor self inp j aux idx cn us params = .ok (.Ok an, next, out)) :
    out = { inp with t := out.t, env := out.env } ∧ NestedNameFrame inp.env out.env ∧
      NestedName out.env an ∧ next.local_names = none := by
  obtain ⟨fields, names, localNames, named⟩ := auxCtorNameFrame noneLocal auxNamed ht hc h
  exact ⟨fields, names, named _ rfl, localNames⟩

private theorem auxCtorLoopNames (us params : Slice U32) (j aux : U32) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (self : inductive.Nested) (inp : parse.Input) (names : alloc.vec.Vec U32) r,
      inductive.Nested.add_auxiliary_loop us params it self inp j aux names = .ok r →
      self.local_names = none → NestedName inp.env aux →
      NameTablesOK inp.env → inp.env.compact_name_intern = none →
      let (next, out) := match r with
        | .inl (next, out, _) => (next, out)
        | .inr (_, next, out) => (next, out)
      out = { inp with t := out.t, env := out.env } ∧ NestedNameFrame inp.env out.env ∧
        next.local_names = none := by
  partial_induct inductive.Nested.add_auxiliary_loop
  intro loop ih it self inp names r h localNone namesAux tables compact
  obtain ⟨⟨item, it1⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none =>
    cases Result.ok_injective h
    exact ⟨rfl, .refl tables compact, localNone⟩
  | some item =>
    obtain ⟨idx, cn⟩ := item
    obtain ⟨⟨rs, self1, inp1⟩, ctorCall, h⟩ := bind_eq_ok h
    obtain ⟨fields1, names1, local1, _⟩ := auxCtorNameFrame localNone namesAux tables compact ctorCall
    cases rs with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨fields1, names1, local1⟩
    | Ok added =>
      obtain ⟨names1', push, h⟩ := bind_eq_ok h
      have tail := ih _ _ _ _ _ h local1
        (namesAux.mono names1.names) names1.tables names1.compact
      cases r with
      | inl built =>
        obtain ⟨next, out, more⟩ := built
        obtain ⟨fields2, names2, local2⟩ := tail
        exact ⟨by rw [fields2, fields1], names1.trans names2, local2⟩
      | inr stopped =>
        obtain ⟨err, next, out⟩ := stopped
        obtain ⟨fields2, names2, local2⟩ := tail
        exact ⟨by rw [fields2, fields1], names1.trans names2, local2⟩

private theorem auxCtorLoopError (us params : Slice U32) (j aux : U32) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (self : inductive.Nested) (inp : parse.Input) (names : alloc.vec.Vec U32) r,
      inductive.Nested.add_auxiliary_loop us params it self inp j aux names = .ok r →
      ∀ err, r = .inr err → ∃ code, err.1 = .Err code := by
  partial_induct inductive.Nested.add_auxiliary_loop
  intro loop ih it self inp names r h err rErr
  subst r
  obtain ⟨⟨item, it1⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none => cases Result.ok_injective h
  | some item =>
    obtain ⟨idx, cn⟩ := item
    obtain ⟨⟨rs, self1, inp1⟩, ctorCall, h⟩ := bind_eq_ok h
    cases rs with
    | Err code =>
      cases Result.ok_injective h
      exact ⟨code, rfl⟩
    | Ok added =>
      obtain ⟨newNames, _, h⟩ := bind_eq_ok h
      exact ih _ _ _ _ _ h err rfl

private theorem addAuxNames {self next : inductive.Nested} {inp out : parse.Input} {j : U32}
    {us params : Slice U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (localNone : self.local_names = none) (tables : NameTablesOK inp.env) (compact : inp.env.compact_name_intern = none)
    (h : inductive.Nested.add_auxiliary self inp j us params = .ok (r, next, out)) :
    out = { inp with t := out.t, env := out.env } ∧ NestedNameFrame inp.env out.env ∧
      next.local_names = none := by
  unfold inductive.Nested.add_auxiliary at h
  obtain ⟨entry, _, h⟩ := bind_eq_ok h
  cases entry with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨rfl, .refl tables compact, localNone⟩
  | Ok d =>
    obtain ⟨copy, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨⟨r, self1, inp1⟩, named, h⟩ := bind_eq_ok h
      cases r with
      | Err code =>
        unfold inductive.Nested.auxiliary_name at named
        iterate 2 obtain ⟨_, _, named⟩ := bind_eq_ok named
        obtain ⟨⟨_, _⟩, fresh, named⟩ := bind_eq_ok named
        obtain ⟨hr, _⟩ := freshLocalNameNone localNone fresh
        rw [hr] at named
        obtain ⟨⟨_, _, _⟩, _, named⟩ := bind_eq_ok named
        cases (Prod.mk.inj (Result.ok_injective named)).1
      | Ok n =>
        obtain ⟨fields1, names1, auxNamed, local1, absent⟩ := auxNameFresh localNone tables compact named
        iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨copied, t2⟩, _, h⟩ := bind_eq_ok h
        cases copied with
        | Err _ =>
          cases Result.ok_injective h
          exact ⟨by rw [fields1], names1, local1⟩
        | Ok applied =>
          obtain ⟨⟨prepared, inp2⟩, instantiate, h⟩ := bind_eq_ok h
          have fields2 := nestedInstantiateFields instantiate
          cases prepared with
          | Err _ =>
            have envEq : inp2.env = inp1.env := by rw [fields2]
            cases Result.ok_injective h
            exact ⟨by rw [fields2, fields1], envEq.symm ▸ names1, local1⟩
          | Ok prepared =>
            obtain ⟨⟨ty, inp3⟩, binder, h⟩ := bind_eq_ok h
            iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨result, auxCtors, h⟩ := bind_eq_ok h
            have fields3 := nestedBindFields binder
            have sameEnv : inp3.env = inp1.env := by rw [fields3, fields2]
            have tail := auxCtorLoopNames us params j n _ _ _ _ _ auxCtors
              local1 (sameEnv.symm ▸ auxNamed) (sameEnv.symm ▸ names1.tables) (sameEnv.symm ▸ names1.compact)
            cases result with
            | inr err =>
              obtain ⟨err, next, declined⟩ := err
              obtain ⟨fields4, names4, local4⟩ := tail
              cases Result.ok_injective h
              rw [sameEnv] at names4
              exact ⟨by rw [fields4, fields3, fields2, fields1], names1.trans names4, local4⟩
            | inl built =>
              obtain ⟨self2, inp4, auxctors⟩ := built
              obtain ⟨fields4, names4, local4⟩ := tail
              iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              rw [sameEnv] at names4
              exact ⟨by rw [fields4, fields3, fields2, fields1], names1.trans names4, local4⟩
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨rfl, .refl tables compact, localNone⟩

private abbrev NestedReplaceResult :=
  core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input

structure NestedInputNames (inp out : parse.Input) : Prop where
  fields : out = { inp with t := out.t, env := out.env }
  env : NestedNameFrame inp.env out.env

private theorem NestedInputNames.trans {a b c : parse.Input}
    (ab : NestedInputNames a b) (bc : NestedInputNames b c) : NestedInputNames a c :=
  ⟨by rw [bc.fields, ab.fields], ab.env.trans bc.env⟩

private theorem NestedInputNames.onlyTerms {a b : parse.Input}
    (ht : NameTablesOK a.env) (hc : a.env.compact_name_intern = none)
    (fields : b = { a with t := b.t }) : NestedInputNames a b := by
  have ee := congrArg parse.Input.env fields
  change b.env = a.env at ee
  refine ⟨?_, ee.symm ▸ NestedNameFrame.refl ht hc⟩
  rw [ee]
  exact fields

private theorem replaceUncachedLoopNames (e f n : U32) (empty : Bool) (np : Usize) (f1 n1 : U32)
    (empty1 : Bool) (np1 : Usize) (args : small_args.Arguments) (d : alloc.sync.Arc env.Decl)
    (all : alloc.vec.Vec U32) (i : U32) (v : alloc.vec.Vec U32) (i1 : U32) (i2 i3 : Usize) (v1 : alloc.vec.Vec U32)
    (b b1 : Bool) (i4 : Usize) (i5 i6 : U32) (b2 b3 : Bool) (o : Option (alloc.sync.Arc env.Identity))
    (us : smallvec.SmallVec (Array U32 4#usize) U32) (nested : U32) :
    ∀ (self : inductive.Nested) (input : parse.Input) (result : Option U32) («at» : Usize) (out : NestedReplaceResult),
      inductive.Nested.replace_uncached_loop self input e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
        b b1 i4 i5 i6 b2 b3 o us nested result «at» = .ok out →
      self.local_names = none → NameTablesOK input.env → input.env.compact_name_intern = none →
      NestedInputNames input out.2.2 ∧ out.2.1.local_names = none := by
  partial_induct inductive.Nested.replace_uncached_loop
  intro loop ih self inp result atIndex out run localNames tables compact
  dsimp only at run
  obtain ⟨step, branch, run⟩ := bind_eq_ok run
  split at branch
  · iterate 4 obtain ⟨_, _, branch⟩ := bind_eq_ok branch
    obtain ⟨⟨r, self1, inp1⟩, auxCall, branch⟩ := bind_eq_ok branch
    obtain ⟨fields1, names1, local1⟩ := addAuxNames localNames tables compact auxCall
    have entryFrame : NestedInputNames inp inp1 := ⟨fields1, names1⟩
    cases r with
    | Err code =>
      cases Result.ok_injective branch
      cases Result.ok_injective run
      exact ⟨entryFrame, local1⟩
    | Ok aux =>
      obtain ⟨⟨self2, inp2, result2⟩, select, branch⟩ := bind_eq_ok branch
      have ⟨fields2, env2, selfEq⟩ :
          inp2 = { inp1 with t := inp2.t } ∧ inp2.env = inp1.env ∧ self2 = self1 := by
        split at select
        · iterate 5 obtain ⟨_, _, select⟩ := bind_eq_ok select
          cases Result.ok_injective select
          exact ⟨rfl, rfl, rfl⟩
        · cases Result.ok_injective select
          exact ⟨rfl, rfl, rfl⟩
      simp only [lift, bind_ok] at branch
      cases Result.ok_injective branch
      obtain ⟨names2, local2⟩ := ih _ _ _ _ _ run (selfEq.symm ▸ local1)
        (env2.symm ▸ names1.tables) (env2.symm ▸ names1.compact)
      exact ⟨entryFrame.trans ((NestedInputNames.onlyTerms names1.tables names1.compact fields2).trans names2), local2⟩
  · obtain ⟨_, _, branch⟩ := bind_eq_ok branch
    cases Result.ok_injective branch
    cases Result.ok_injective run
    exact ⟨.onlyTerms tables compact rfl, localNames⟩

private theorem replaceUncachedLoopNamesCall {self : inductive.Nested} {input : parse.Input}
    {e f n : U32} {empty : Bool} {np : Usize} {f1 n1 : U32} {empty1 : Bool} {np1 : Usize}
    {args : small_args.Arguments} {d : alloc.sync.Arc env.Decl} {all : alloc.vec.Vec U32} {i : U32}
    {v : alloc.vec.Vec U32} {i1 : U32} {i2 i3 : Usize} {v1 : alloc.vec.Vec U32} {b b1 : Bool} {i4 : Usize}
    {i5 i6 : U32} {b2 b3 : Bool} {o : Option (alloc.sync.Arc env.Identity)}
    {us : smallvec.SmallVec (Array U32 4#usize) U32} {nested : U32} {result : Option U32} {«at» : Usize}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (h : inductive.Nested.replace_uncached_loop self input e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
        b b1 i4 i5 i6 b2 b3 o us nested result «at» = Result.ok out) :
    self.local_names = none → NameTablesOK input.env → input.env.compact_name_intern = none →
    NestedInputNames input out.2.2 ∧ out.2.1.local_names = none :=
  replaceUncachedLoopNames e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1 b b1 i4 i5 i6 b2 b3
    o us nested self input result «at» out h

private theorem NestedInputNames.moreTerms {a b : parse.Input} {t : term.Terms}
    (ab : NestedInputNames a b) : NestedInputNames a { b with t } :=
  ab.trans (.onlyTerms ab.env.tables ab.env.compact rfl)

private theorem NestedInputNames.beforeTerms {a b : parse.Input} {t : term.Terms}
    (tables : NameTablesOK a.env) (compact : a.env.compact_name_intern = none)
    (ab : NestedInputNames { a with t } b) : NestedInputNames a b :=
  (NestedInputNames.onlyTerms (a := a) (b := { a with t }) tables compact rfl).trans ab

private def NestedNamesSpec
    (fn : inductive.Nested → parse.Input → U32 → Result NestedReplaceResult) : Prop :=
  ∀ self inp e out, fn self inp e = .ok out →
    self.local_names = none → NameTablesOK inp.env → inp.env.compact_name_intern = none →
    NestedInputNames inp out.2.2 ∧ out.2.1.local_names = none

private theorem replaceBinaryNames {replace : inductive.Nested → parse.Input → U32 → Result NestedReplaceResult}
    (ih : NestedNamesSpec replace) (mk : U32 → U32 → expr_ast.Node)
    (self : inductive.Nested) (inp : parse.Input) (a b : U32) (out : NestedReplaceResult)
    (run : (do
      let (r, self1, input1) ← replace self inp a
      match r with
      | .Ok val =>
        let (r1, self2, input2) ← replace self1 input1 b
        match r1 with
        | .Ok val1 =>
          let (i, t) ← term.Terms.node input2.t (mk val val1)
          Result.ok (core.result.Result.Ok i, self2, { input2 with t })
        | .Err _ => Result.ok (r1, self2, input2)
      | .Err _ => Result.ok (r, self1, input1)) = .ok out)
    (localNames : self.local_names = none) (tables : NameTablesOK inp.env) (compact : inp.env.compact_name_intern = none) :
    NestedInputNames inp out.2.2 ∧ out.2.1.local_names = none := by
  obtain ⟨⟨r1, state1, inp1⟩, step1, run⟩ := bind_eq_ok run
  obtain ⟨before, local1⟩ := ih _ _ _ _ step1 localNames tables compact
  cases r1 with
  | Err err => cases Result.ok_injective run; exact ⟨before, local1⟩
  | Ok val1 =>
    obtain ⟨⟨r2, state2, inp2⟩, step2, run⟩ := bind_eq_ok run
    obtain ⟨after, local2⟩ := ih _ _ _ _ step2 local1 before.env.tables before.env.compact
    cases r2 with
    | Err err => cases Result.ok_injective run; exact ⟨before.trans after, local2⟩
    | Ok val2 =>
      obtain ⟨⟨i, t⟩, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact ⟨(before.trans after).moreTerms, local2⟩

/-- A single `Nested.replace` call without a local name supply (`local_names = none`) establishes `NestedInputNames` and keeps `local_names = none` whenever `NameTablesOK` holds and compact name interning is off (`compact_name_intern = none`). This holds for every `.ok` return, including when the inner kernel result is `.Err`, so callers can use `.env.total` to carry `NameMapTotal` across the call before the next child's literal test. -/
theorem nestedReplaceNames :
    ∀ self inp e (out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input),
      inductive.Nested.replace self inp e = .ok out →
      self.local_names = none → NameTablesOK inp.env → inp.env.compact_name_intern = none →
      NestedInputNames inp out.2.2 ∧ out.2.1.local_names = none := by
  refine inductive.Nested.replace.fixpoint_induct NestedNamesSpec NestedNamesSpec
    (by unfold NestedNamesSpec; admissible_call_eq_ok)
    (by unfold NestedNamesSpec; admissible_call_eq_ok) ?_ ?_
  · intro uncached ih self inp e out run localNames tables compact
    unwind run
    all_goals first
      | (cases Result.ok_injective run; exact ⟨.onlyTerms tables compact rfl, localNames⟩)
      | (have pass := ih _ _ _ _ (by assumption) localNames tables compact
         cases Result.ok_injective run
         exact pass)
  · intro replace ih self inp e out run localNames tables compact
    obtain ⟨hit, hhit, run⟩ := bind_eq_ok run
    cases hit with
    | none =>
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
      obtain ⟨nv, _, run⟩ := bind_eq_ok run
      cases nv with
      | App a b => exact replaceBinaryNames ih .App self inp a b out run localNames tables compact
      | Lam a b => exact replaceBinaryNames ih .Lam self inp a b out run localNames tables compact
      | Pi a b => exact replaceBinaryNames ih .Pi self inp a b out run localNames tables compact
      | Proj n i a =>
        obtain ⟨⟨r, _, _⟩, call, run⟩ := bind_eq_ok run
        obtain ⟨pass, local1⟩ := ih _ _ _ _ call localNames tables compact
        cases r with
        | Err _ => cases Result.ok_injective run; exact ⟨pass, local1⟩
        | Ok _ =>
          obtain ⟨_, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          exact ⟨pass.moreTerms, local1⟩
      | Let a b c =>
        obtain ⟨⟨r, _, _⟩, first, run⟩ := bind_eq_ok run
        obtain ⟨pass1, local1⟩ := ih _ _ _ _ first localNames tables compact
        cases r with
        | Err _ => cases Result.ok_injective run; exact ⟨pass1, local1⟩
        | Ok _ =>
          obtain ⟨⟨r, _, _⟩, second, run⟩ := bind_eq_ok run
          obtain ⟨pass2, local2⟩ := ih _ _ _ _ second local1 pass1.env.tables pass1.env.compact
          cases r with
          | Err _ => cases Result.ok_injective run; exact ⟨pass1.trans pass2, local2⟩
          | Ok _ =>
            obtain ⟨⟨r, _, _⟩, third, run⟩ := bind_eq_ok run
            obtain ⟨pass3, local3⟩ := ih _ _ _ _ third local2 pass2.env.tables pass2.env.compact
            cases r with
            | Err _ => cases Result.ok_injective run; exact ⟨(pass1.trans pass2).trans pass3, local3⟩
            | Ok _ =>
              obtain ⟨_, _, run⟩ := bind_eq_ok run
              cases Result.ok_injective run
              exact ⟨((pass1.trans pass2).trans pass3).moreTerms, local3⟩
      | _ =>
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact ⟨.onlyTerms tables compact rfl, localNames⟩
    | some hit =>
      unwind run
      all_goals first
        | exact False.elim (vis_not_ok run)
        | (cases Result.ok_injective run; exact ⟨.onlyTerms tables compact rfl, localNames⟩)
        | (have pass := replaceUncachedLoopNamesCall run localNames tables compact
           exact ⟨pass.1.beforeTerms tables compact, pass.2⟩)

theorem replaceCtorsNames {self next : inductive.Nested} {inp out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.Nested.replace_ctors self inp = .ok (r, next, out))
    (localNames : self.local_names = none) (tables : NameTablesOK inp.env)
    (compact : inp.env.compact_name_intern = none) :
    NestedInputNames inp out ∧ next.local_names = none := by
  have work : ∀ (self : inductive.Nested) (inp : parse.Input) (idx : Usize) r,
      inductive.Nested.replace_ctors_loop self inp idx = .ok r →
      self.local_names = none → NameTablesOK inp.env → inp.env.compact_name_intern = none →
      NestedInputNames inp r.2.2 ∧ r.2.1.local_names = none := by
    partial_induct inductive.Nested.replace_ctors_loop
    intro loop ih self inp idx r h localNames tables compact
    dsimp only at h
    split at h
    · iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨.onlyTerms tables compact rfl, localNames⟩
      · obtain ⟨⟨prepared, inp1⟩, instantiate, h⟩ := bind_eq_ok h
        have pass1 := NestedInputNames.onlyTerms tables compact (nestedInstantiateFields instantiate)
        cases prepared with
        | Err _ =>
          cases Result.ok_injective h
          exact ⟨pass1, localNames⟩
        | Ok applied =>
          obtain ⟨⟨replaced, state, inp2⟩, replace, h⟩ := bind_eq_ok h
          obtain ⟨pass2, local2⟩ :=
            nestedReplaceNames _ _ _ _ replace localNames pass1.env.tables pass1.env.compact
          cases replaced with
          | Err _ =>
            cases Result.ok_injective h
            exact ⟨pass1.trans pass2, local2⟩
          | Ok rewritten =>
            obtain ⟨⟨_, inp3⟩, bindCall, h⟩ := bind_eq_ok h
            have pass3 := NestedInputNames.onlyTerms pass2.env.tables pass2.env.compact (nestedBindFields bindCall)
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
            obtain ⟨nextIdx, _, h⟩ := bind_eq_ok h
            obtain ⟨pass4, local4⟩ := ih _ _ _ _ h local2 pass3.env.tables pass3.env.compact
            exact ⟨((pass1.trans pass2).trans pass3).trans pass4, local4⟩
    · cases Result.ok_injective h
      exact ⟨.onlyTerms tables compact rfl, localNames⟩
  exact work _ _ _ _ h localNames tables compact

private theorem nestedRecNames {inp out : parse.Input} {nst : inductive.Nested} {inds : Slice inductive.Ind}
    {recnames : Slice U32} {names : alloc.vec.Vec U32} {map : alloc.vec.Vec (U32 × U32)}
    (h : inductive.Nested.recursor_names nst inp inds recnames = .ok (.Ok (names, map), out))
    (ht : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (hlen : inds.val.length ≤ recnames.val.length)
    (good : ∀ n ∈ recnames.val, RecGood inp.env n) :
    out = { inp with env := out.env } ∧ NestedNameFrame inp.env out.env ∧
      nst.inds.val.length ≤ names.val.length ∧ (∀ n ∈ names.val, RecGood out.env n) ∧
      (∀ p ∈ map.val, RecGood out.env p.2) := by
  unfold inductive.Nested.recursor_names at h
  obtain ⟨prior, hprior, h⟩ := bind_eq_ok h
  obtain ⟨tail, htail, h⟩ := bind_eq_ok h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  obtain ⟨enumerated, henum, h⟩ := bind_eq_ok h
  have priorEq : prior.val = recnames.val := by
    unfold alloc.slice.Slice.to_vec at hprior
    obtain ⟨copy, step, hprior⟩ := bind_eq_ok hprior
    cases Result.ok_injective hprior
    have spec := Slice.clone_spec (s := recnames) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
    rw [step, WP.spec_ok] at spec
    exact (congrArg Slice.val spec).symm
  obtain ⟨fields, frame, len, hn, hm⟩ := nestedRecNamesLoop _ _ _ _ _ _ _ h _ _ rfl ht hc
    (by simpa only [priorEq] using good) (by simp [alloc.vec.Vec.new])
  refine ⟨fields, frame, ?_, hn, hm⟩
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at henum
  cases Result.ok_injective henum
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexRangeFromUsizeSlice at htail
  dsimp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index] at htail
  split at htail
  · rename_i fit
    cases Result.ok_injective htail
    change prior.val.length + (nst.inds.slice.drop inds.len).val.length = names.val.length at len
    simp [Slice.drop, Slice.from_val, priorEq] at len
    have fit' : inds.val.length ≤ nst.inds.val.length := by simpa [Slice.len, alloc.vec.Vec.val] using fit
    simp [alloc.vec.Vec.val] at len ⊢
    omega
  · simp at htail

/-- Recursor-name allocation keeps the input's declarations, including on a name collision. -/
theorem nestedRecursorNameFrame {inp out : parse.Input} {nst : inductive.Nested}
    {inds : Slice inductive.Ind} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32))
      (error_ast.Error error.Diagnostic)}
    (h : inductive.Nested.recursor_names nst inp inds recnames = .ok (r, out))
    (tables : NameTablesOK inp.env) (compact : inp.env.compact_name_intern = none)
    {rows : U32 → Option env.Decl} (rowMap : EnvRows inp.env rows) :
    out = { inp with env := out.env } ∧ NestedInputNames inp out ∧
    ∀ names map, r = .Ok (names, map) →
      names.val = recnames.val ++ map.val.map Prod.fst ∧ ∀ p ∈ map.val, rows p.2 = none := by
  have work : ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind))
      (s : parse.Input) (names : alloc.vec.Vec U32) (map : alloc.vec.Vec (U32 × U32)) result,
      inductive.Nested.recursor_names_loop inds it nst s names map = .ok result →
      NameTablesOK s.env → s.env.compact_name_intern = none → EnvRows s.env rows →
      (names.val = recnames.val ++ map.val.map Prod.fst) → (∀ p ∈ map.val, rows p.2 = none) →
      result.2 = { s with env := result.2.env } ∧ NestedNameFrame s.env result.2.env ∧
      ∀ finalNames finalMap, result.1 = .Ok (finalNames, finalMap) →
        finalNames.val = recnames.val ++ finalMap.val.map Prod.fst ∧
          ∀ p ∈ finalMap.val, rows p.2 = none := by
    partial_induct inductive.Nested.recursor_names_loop
    intro loop ih it s names map result run nt cn er acc fresh
    obtain ⟨⟨next, nextIt⟩, hNext, run⟩ := bind_eq_ok run
    cases next with
    | none =>
      cases Result.ok_injective run
      refine ⟨rfl, .refl nt cn, ?_⟩
      intro finalNames finalMap accepted
      cases core.result.Result.Ok.inj accepted
      exact ⟨acc, fresh⟩
    | some entry =>
      obtain ⟨idx, member⟩ := entry
      obtain ⟨⟨old, firstEnv⟩, holdName, run⟩ := bind_eq_ok run
      obtain ⟨_, start, run⟩ := bind_eq_ok run
      iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨_, digits, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨_, render, run⟩ := bind_eq_ok run
      obtain ⟨⟨new, nextEnv⟩, hnewName, run⟩ := bind_eq_ok run
      have oldPrefix : sbv "rec" <+: bv (toStr "rec") := by
        rw [bv_strOfString (strOfString_toStr (lit_fits "rec" (by decide)))]
      obtain ⟨first, _⟩ := recNameFrame nt cn oldPrefix holdName
      obtain ⟨second, _⟩ := recNameFrame first.tables first.compact
        (recNameSuffix start digits render) hnewName
      have both := first.trans second
      obtain ⟨taken, hTaken, run⟩ := bind_eq_ok run
      split at run
      · obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact ⟨rfl, both, fun _ _ accepted => by cases accepted⟩
      · rename_i notTaken
        have free : rows new = none := taken_false_rows (er.kept both.declarations)
          (by have eq : taken = false := Bool.eq_false_of_not_eq_true notTaken; simpa only [eq] using hTaken)
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
        simp only [Aeneas.Std.uncurry_apply_pair] at run
        split at run
        · obtain ⟨_, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          exact ⟨rfl, both, fun _ _ accepted => by cases accepted⟩
        · obtain ⟨_, _, run⟩ := bind_eq_ok run
          obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
          simp only [Aeneas.Std.uncurry_apply_pair] at run
          split at run
          · obtain ⟨_, _, run⟩ := bind_eq_ok run
            cases Result.ok_injective run
            exact ⟨rfl, both, fun _ _ accepted => by cases accepted⟩
          · obtain ⟨names', pushNames, run⟩ := bind_eq_ok run
            obtain ⟨map', pushMap, run⟩ := bind_eq_ok run
            have namesEq := vecPushValues pushNames
            have mapEq := vecPushValues pushMap
            have appended : names'.val = recnames.val ++ map'.val.map Prod.fst := by
              simp only [namesEq, mapEq, acc, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
            have freeMap : ∀ p ∈ map'.val, rows p.2 = none := by
              intro p mem
              rw [mapEq, List.mem_append, List.mem_singleton] at mem
              rcases mem with mem | rfl
              · exact fresh _ mem
              · exact free
            obtain ⟨shape, frame, final⟩ := ih _ _ _ _ _ run both.tables both.compact
              (er.kept both.declarations) appended freeMap
            exact ⟨shape, both.trans frame, final⟩
  unfold inductive.Nested.recursor_names at h
  obtain ⟨prior, hprior, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  have priorEq : prior.val = recnames.val := by
    unfold alloc.slice.Slice.to_vec at hprior
    obtain ⟨copy, step, hprior⟩ := bind_eq_ok hprior
    cases Result.ok_injective hprior
    have spec := Slice.clone_spec (s := recnames) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
    rw [step, WP.spec_ok] at spec
    exact (congrArg Slice.val spec).symm
  obtain ⟨shape, frame, final⟩ := work _ _ _ _ _ h tables compact rowMap
    (by simpa [alloc.vec.Vec.new] using priorEq) (by simp [alloc.vec.Vec.new])
  change out = { inp with env := out.env } at shape
  exact ⟨shape, ⟨by rw [shape], frame⟩, final⟩

theorem NestedInputNames.cached {inp out : parse.Input}
    (pass : NestedInputNames inp out) (cache : CachedContextOK inp) : CachedContextOK out := by
  have ctx : out.context = inp.context := by rw [pass.fields]
  have views : out.views = inp.views := by rw [pass.fields]
  have generations : out.generations = inp.generations := by rw [pass.fields]
  obtain ⟨known, dead, bound, consistent⟩ := cache
  refine ⟨?_, ctx.symm ▸ dead, by rwa [ctx, generations], ?_⟩
  · intro i text answer listed actual
    rw [ctx, resolve_nonlive_env dead]
    exact known i text answer listed (by rw [← ctx]; exact actual)
  · intro text fixed answer spelled
    have same := spelling_eq_of_name_lookup (inp := inp) (inp' := out) views
      pass.env.declarations.1 (pass.env.spelling text fixed)
    rw [ctx, resolve_nonlive_env dead]
    exact consistent text fixed answer (by rw [← same]; exact spelled)

private theorem NestedInputNames.envOK {inp out : parse.Input} {rows : U32 → Option env.Decl}
    (pass : NestedInputNames inp out)
    (env : EnvOK out.t inp.env inp.context rows) : EnvOK out.t out.env out.context rows := by
  have ctx : out.context = inp.context := by rw [pass.fields]
  rw [ctx]
  exact env.intern pass.env.declarations pass.env.growth (fun _ => ⟨pass.env.tables.1, pass.env.names⟩)
    (fun _ text n lookup _ => pass.env.tables.2.2.2.2.2.1 text n lookup) pass.env.nameMapFlat

theorem NestedInputNames.rowsKept {inp out : parse.Input}
    (pass : NestedInputNames inp out) : RowsKept inp.env out.env := by
  intro n d hit
  exact ⟨d, by rwa [pass.env.declarations.1], .refl _⟩

private theorem NestedInputNames.route {inp out : parse.Input}
    (pass : NestedInputNames inp out) (route : SpellingRouteTotal inp) : SpellingRouteTotal out :=
  route.of_frame (by rw [pass.fields]) pass.env.spelling

/-! ### Parameter scope and level copying -/

private theorem checkerLocalBase {a b : check.Checker} {ty result : U32}
    {value binder : Option U32}
    (call : check.Checker.local a ty value binder = .ok (result, b)) :
    b.en.t.scope.base_len = a.en.t.scope.base_len := by
  unfold check.Checker.local at call
  obtain ⟨⟨idx, en⟩, push, call⟩ := bind_eq_ok call
  have keep : en.t = a.en.t := by
    unfold nbe.Engine.push_local at push
    unwind push
    cases Result.ok_injective push
    rfl
  unwind call using [terms_node_base_len]
  all_goals
    cases Result.ok_injective call
    rwa [← keep]

private theorem checkedLocalBase {G : Ghost} {Δ : Ctx} {a b : check.Checker}
    {ty out : U32} {binder : Option U32}
    (inv : Inv (engineWorld a.en) G Δ a.en)
    (call : check.Checker.checked_local a ty binder = .ok (.Ok out, b)) :
    b.en.t.scope.base_len = a.en.t.scope.base_len := by
  unfold check.Checker.checked_local at call
  obtain ⟨⟨r, checked⟩, infer, call⟩ := bind_eq_ok call
  cases r with
  | Err err => cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok _ =>
    unfold nbe.Engine.infer_term at infer
    obtain ⟨⟨value, en⟩, hinfer, infer⟩ := bind_eq_ok infer
    cases value with
    | Err fail =>
      obtain ⟨_, eq⟩ := verdict_err (f := fail) infer
      cases eq
    | Ok val =>
      obtain ⟨_, hchecked⟩ := verdict_ok (v := val) infer
      subst checked
      have root : EnvRep (EngineRd a.en) nbe.ROOT CEnv.empty := envRep_root_id inv.cache.substRoots
      have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
      obtain ⟨_, engine, _⟩ := engine_infer_sound (engineWorld a.en) inv root CEnv.Below.root allows hinfer
      obtain ⟨⟨u, b'⟩, localCall, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact (checkerLocalBase localCall).trans (congrArg (fun t => t.scope.base_len) engine.sameT)

/-- Constant handle `c` appears at a `.const` node inside raw term `r` (projection owners are
untouched by nested discovery). -/
def RawConstHeadIn (c : U32) : RawTerm → Prop
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => False
  | .const n _ => n = c
  | .app a b | .lam a b | .pi a b => RawConstHeadIn c a ∨ RawConstHeadIn c b
  | .letE a b d => RawConstHeadIn c a ∨ RawConstHeadIn c b ∨ RawConstHeadIn c d
  | .proj _ _ a => RawConstHeadIn c a

private def RawBad (g : LitGate) (Allow : U32 → Prop) : RawTerm → Prop
  | .bound _ | .free _ | .sort _ => False
  | .const c _ => ¬ Allow c
  | .natLit _ => g.nat = true
  | .strLit _ => g.str = true
  | .app a b | .lam a b | .pi a b => RawBad g Allow a ∨ RawBad g Allow b
  | .letE a b c => RawBad g Allow a ∨ RawBad g Allow b ∨ RawBad g Allow c
  | .proj _ _ a => RawBad g Allow a

private theorem rawBad_iff {g : LitGate} {Allow : U32 → Prop} : ∀ {r : RawTerm},
    RawBad g Allow r ↔ RawHasLit g r ∨ ∃ c, RawConstHeadIn c r ∧ ¬ Allow c
  | .bound _ | .free _ | .sort _ => by simp [RawBad, RawHasLit, RawConstHeadIn]
  | .const c _ => by simp [RawBad, RawHasLit, RawConstHeadIn]
  | .natLit _ => by simp [RawBad, RawHasLit, RawConstHeadIn]
  | .strLit _ => by simp [RawBad, RawHasLit, RawConstHeadIn]
  | .app a b | .lam a b | .pi a b => by
    simp only [RawBad, RawHasLit, RawConstHeadIn, rawBad_iff]
    constructor
    · rintro ((h | ⟨c, hc, hna⟩) | (h | ⟨c, hc, hna⟩))
      · exact .inl (.inl h)
      · exact .inr ⟨c, .inl hc, hna⟩
      · exact .inl (.inr h)
      · exact .inr ⟨c, .inr hc, hna⟩
    · rintro ((h | h) | ⟨c, hc | hc, hna⟩)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr ⟨c, hc, hna⟩)
      · exact .inr (.inr ⟨c, hc, hna⟩)
  | .letE a b c => by
    simp only [RawBad, RawHasLit, RawConstHeadIn, rawBad_iff]
    constructor
    · rintro ((h | ⟨k, hk, hna⟩) | (h | ⟨k, hk, hna⟩) | (h | ⟨k, hk, hna⟩))
      · exact .inl (.inl h)
      · exact .inr ⟨k, .inl hk, hna⟩
      · exact .inl (.inr (.inl h))
      · exact .inr ⟨k, .inr (.inl hk), hna⟩
      · exact .inl (.inr (.inr h))
      · exact .inr ⟨k, .inr (.inr hk), hna⟩
    · rintro ((h | h | h) | ⟨k, hk | hk | hk, hna⟩)
      · exact .inl (.inl h)
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr (.inl h))
      · exact .inl (.inr ⟨k, hk, hna⟩)
      · exact .inr (.inl (.inr ⟨k, hk, hna⟩))
      · exact .inr (.inr (.inr ⟨k, hk, hna⟩))
  | .proj _ _ a => rawBad_iff (r := a)

private theorem not_rawBad_iff {g : LitGate} {Allow : U32 → Prop} {r : RawTerm} :
    ¬ RawBad g Allow r ↔ ¬ RawHasLit g r ∧ ∀ c, RawConstHeadIn c r → Allow c := by
  rw [rawBad_iff, not_or]
  refine and_congr Iff.rfl ⟨fun h c hc => Classical.byContradiction (fun hna => h ⟨c, hc, hna⟩),
    fun h ⟨c, hc, hna⟩ => hna (h c hc)⟩

private theorem rawBad_off {r : RawTerm} : ¬ RawBad ⟨false, false⟩ (fun _ => True) r :=
  not_rawBad_iff.mpr ⟨rawHasLit_off, fun _ _ => trivial⟩

private theorem rawBad_shift {g : LitGate} {Allow : U32 → Prop} {c n : Nat} :
    ∀ {r : RawTerm}, RawBad g Allow (RawTerm.shift c n r) → RawBad g Allow r
  | .bound k, h => by simp only [RawTerm.shift] at h; split at h <;> exact h
  | .free _, h | .sort _, h | .const _ _, h | .natLit _, h | .strLit _, h => h
  | .app _ _, h | .lam _ _, h | .pi _ _, h => h.elim (fun h => .inl (rawBad_shift h)) (fun h => .inr (rawBad_shift h))
  | .letE _ _ _, h => h.elim (fun h => .inl (rawBad_shift h))
      (fun h => h.elim (fun h => .inr (.inl (rawBad_shift h))) (fun h => .inr (.inr (rawBad_shift h))))
  | .proj _ _ a, h => rawBad_shift (r := a) h

private theorem rawBad_substBlock {g : LitGate} {Allow : U32 → Prop} {vs : List RawTerm} {d : Nat} :
    ∀ {r : RawTerm}, RawBad g Allow (RawTerm.substBlock vs d r) → RawBad g Allow r ∨ ∃ v ∈ vs, RawBad g Allow v
  | .bound k, h => by
    simp only [RawTerm.substBlock] at h
    split at h
    · exact False.elim h
    · split at h
      · rename_i hge hlt
        exact .inr ⟨vs[vs.length - 1 - (k - d)]'(by omega), List.getElem_mem (by omega), rawBad_shift h⟩
      · exact False.elim h
  | .free _, h | .sort _, h | .const _ _, h | .natLit _, h | .strLit _, h => .inl h
  | .app a b, h => by
    rcases h with h | h
    · rcases rawBad_substBlock h with h | h; exact .inl (.inl h); exact .inr h
    · rcases rawBad_substBlock h with h | h; exact .inl (.inr h); exact .inr h
  | .lam a b, h | .pi a b, h => by
    rcases h with h | h
    · rcases rawBad_substBlock h with h | h; exact .inl (.inl h); exact .inr h
    · rcases rawBad_substBlock h with h | h; exact .inl (.inr h); exact .inr h
  | .letE a b c, h => by
    rcases h with h | h | h
    · rcases rawBad_substBlock h with h | h; exact .inl (.inl h); exact .inr h
    · rcases rawBad_substBlock h with h | h; exact .inl (.inr (.inl h)); exact .inr h
    · rcases rawBad_substBlock h with h | h; exact .inl (.inr (.inr h)); exact .inr h
  | .proj _ _ a, h => rawBad_substBlock (r := a) h

private theorem rawBad_close {g : LitGate} {Allow : U32 → Prop} {x : U32} {d : Nat} :
    ∀ {r : RawTerm}, RawBad g Allow (RawTerm.close x d r) → RawBad g Allow r
  | .bound _, h | .sort _, h | .const _ _, h | .natLit _, h | .strLit _, h => h
  | .free y, h => by simp only [RawTerm.close] at h; split at h <;> exact h
  | .app a b, h | .lam a b, h | .pi a b, h => h.elim (fun h => .inl (rawBad_close h)) (fun h => .inr (rawBad_close h))
  | .letE a b c, h => h.elim (fun h => .inl (rawBad_close h))
      (fun h => h.elim (fun h => .inr (.inl (rawBad_close h))) (fun h => .inr (.inr (rawBad_close h))))
  | .proj _ _ a, h => rawBad_close (r := a) h

private theorem rawBad_bindRaw {g : LitGate} {Allow : U32 → Prop} {lam : Bool} :
    ∀ {pqs : List (U32 × RawTerm)} {r : RawTerm},
      RawBad g Allow (bindRaw lam pqs r) → RawBad g Allow r ∨ ∃ q ∈ pqs, RawBad g Allow q.2
  | [], _, h => .inl h
  | q :: qs, r, h => by
    cases lam <;> simp only [bindRaw] at h
    · rcases h with h | h
      · exact .inr ⟨q, List.mem_cons_self, h⟩
      · rcases rawBad_bindRaw (rawBad_close h) with hr | ⟨p, hp, hpB⟩
        · exact .inl hr
        · exact .inr ⟨p, List.mem_cons_of_mem _ hp, hpB⟩
    · rcases h with h | h
      · exact .inr ⟨q, List.mem_cons_self, h⟩
      · rcases rawBad_bindRaw (rawBad_close h) with hr | ⟨p, hp, hpB⟩
        · exact .inl hr
        · exact .inr ⟨p, List.mem_cons_of_mem _ hp, hpB⟩

private theorem rawBad_foldl_app {g : LitGate} {Allow : U32 → Prop} :
    ∀ {xs : List RawTerm} {f : RawTerm},
      RawBad g Allow (xs.foldl .app f) → RawBad g Allow f ∨ ∃ x ∈ xs, RawBad g Allow x
  | [], _, h => .inl h
  | x :: xs, f, h => by
    simp only [List.foldl_cons] at h
    rcases rawBad_foldl_app (xs := xs) (f := .app f x) h with (hf | hx) | ⟨y, hy, h⟩
    · exact .inl hf
    · exact .inr ⟨x, List.mem_cons_self, hx⟩
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

private theorem rawBad_spine_head {g : LitGate} {Allow : U32 → Prop} :
    ∀ {r : RawTerm}, RawBad g Allow (RawTerm.spine r).1 → RawBad g Allow r
  | .app _ _, h => .inl (rawBad_spine_head h)
  | .bound _, h | .free _, h | .sort _, h | .const _ _, h | .lam _ _, h | .pi _ _, h
  | .letE _ _ _, h | .natLit _, h | .strLit _, h | .proj _ _ _, h => h

private theorem rawBad_spine_arg {g : LitGate} {Allow : U32 → Prop} :
    ∀ {r a : RawTerm}, a ∈ (RawTerm.spine r).2 → RawBad g Allow a → RawBad g Allow r
  | .app f x, a, hm, ha => by
    simp only [RawTerm.spine, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact .inl (rawBad_spine_arg hm ha)
    · exact .inr ha
  | .bound _, _, hm, _ | .free _, _, hm, _ | .sort _, _, hm, _ | .const _ _, _, hm, _
  | .lam _ _, _, hm, _ | .pi _ _, _, hm, _ | .letE _ _ _, _, hm, _ | .natLit _, _, hm, _
  | .strLit _, _, hm, _ | .proj _ _ _, _, hm, _ => by simp [RawTerm.spine] at hm

private theorem rawBad_unannotate {g : LitGate} {Allow : U32 → Prop} {unary binary : List (Option U32)}
    {r r' : RawTerm} (h : Unannotates unary binary r r') : RawBad g Allow r' → RawBad g Allow r := by
  induction h with
  | done _ _ => exact id
  | unary _ _ ih => exact fun hb => .inr (ih hb)
  | binary _ _ ih => exact fun hb => .inl (.inr (ih hb))

private def RawScopedBad (nodes : scope_backend.Storage) (g : LitGate) (Allow : U32 → Prop)
    (e : U32) (F : Nat → Prop) : Prop :=
  ∃ raw, RawTermDenotes (termCell nodes) e raw ∧ (∀ i, FreeIn i raw → F i.val) ∧ ¬ RawBad g Allow raw

private theorem RawScopedBad.mono {a b : scope_backend.Storage} {g : LitGate} {Allow : U32 → Prop}
    {e : U32} {F G : Nat → Prop} (h : RawScopedBad a g Allow e F) (hx : TermArenasExtend a b)
    (hFG : ∀ i, F i → G i) : RawScopedBad b g Allow e G :=
  let ⟨r, hr, hf, hb⟩ := h
  ⟨r, hr.mono hx.cells, fun i hi => hFG _ (hf i hi), hb⟩

private theorem RawScopedBad.toLit {nodes : scope_backend.Storage} {g : LitGate} {Allow : U32 → Prop}
    {e : U32} {F : Nat → Prop} (h : RawScopedBad nodes g Allow e F) : RawScopedLit nodes g e F :=
  let ⟨r, hr, hf, hb⟩ := h
  ⟨r, hr, hf, (not_rawBad_iff.mp hb).1⟩

private theorem RawScopedBad.of_off {nodes : scope_backend.Storage} {e : U32} {F : Nat → Prop}
    (h : RawScoped nodes e F) : RawScopedBad nodes ⟨false, false⟩ (fun _ => True) e F :=
  let ⟨r, hr, hf⟩ := h
  ⟨r, hr, hf, rawBad_off⟩

private theorem RawScopedBad.of_scoped_noBad {nodes : scope_backend.Storage} {g : LitGate}
    {Allow : U32 → Prop} {e : U32} {F : Nat → Prop} (h : RawScoped nodes e F)
    (hnb : ∀ r, RawTermDenotes (termCell nodes) e r → ¬ RawBad g Allow r) :
    RawScopedBad nodes g Allow e F :=
  let ⟨r, hr, hf⟩ := h
  ⟨r, hr, hf, hnb r hr⟩

private theorem rawScopedBad_const_allow {nodes : scope_backend.Storage} {g : LitGate}
    {Allow : U32 → Prop} {f n : U32} {empty : Bool} {F : Nat → Prop}
    (hwf : TermStoreWF nodes)
    (hs : RawScopedBad nodes g Allow f F)
    (hv : scope_backend.Storage.view_node nodes f = .ok (.Const n empty)) : Allow n := by
  obtain ⟨r, hr, _, hnb⟩ := hs
  obtain ⟨cell, hcell⟩ := rawTermDenotes_cell hr
  obtain ⟨p, ls, native, _, _, _, rfl, _⟩ := view_node_cell hwf.packed hwf.extra hv hcell
  obtain ⟨_, rfl⟩ := raw_inv hcell hr
  exact (not_rawBad_iff.mp hnb).2 n rfl

/-- A literal parameter telescope opened with consecutive locals and the domains stripped
by the checker's final gadget cache. -/
def RawParamOpenAt (gs : Option inductive.Gadgets) : RawTerm → Nat → List (U32 × RawTerm) → Prop
  | _, _, [] => True
  | .pi a b, k, q :: qs =>
      q.1.val = k ∧ (∃ g, gs = some g ∧ Unannotates g.unary.val g.binary.val a q.2) ∧
      RawParamOpenAt gs (b.substOne (.free q.1) 0) (k + 1) qs
  | _, _, _ :: _ => False

private theorem rawParamOpenAt_noBad {gL : LitGate} {Allow : U32 → Prop} {gs : Option inductive.Gadgets} :
    ∀ {r : RawTerm} {k : Nat} {tail : List (U32 × RawTerm)},
      RawParamOpenAt gs r k tail → ¬ RawBad gL Allow r → ∀ q ∈ tail, ¬ RawBad gL Allow q.2
  | _, _, [], _, _, _, hq => by cases hq
  | .pi a b, k, q :: qs, ⟨_, ⟨_, _, hun⟩, hrest⟩, hnb, q', hq' => by
    have hnba : ¬ RawBad gL Allow a := fun h => hnb (.inl h)
    have hnbb : ¬ RawBad gL Allow b := fun h => hnb (.inr h)
    rcases List.mem_cons.mp hq' with rfl | hmem
    · exact fun hb => hnba (rawBad_unannotate hun hb)
    · refine rawParamOpenAt_noBad hrest (fun hb => ?_) q' hmem
      rcases rawBad_substBlock (by simpa [RawTerm.substOne] using hb) with hb | ⟨a0, ha0, hba⟩
      · exact hnbb hb
      · simp only [List.mem_singleton] at ha0; subst ha0; cases hba
  | .bound _, _, _ :: _, h, _, _, _ | .free _, _, _ :: _, h, _, _, _ | .sort _, _, _ :: _, h, _, _, _
  | .const _ _, _, _ :: _, h, _, _, _ | .app _ _, _, _ :: _, h, _, _, _ | .lam _ _, _, _ :: _, h, _, _, _
  | .letE _ _ _, _, _ :: _, h, _, _, _ | .proj _ _ _, _, _ :: _, h, _, _, _ | .natLit _, _, _ :: _, h, _, _, _
  | .strLit _, _, _ :: _, h, _, _, _ => by cases h

/-- A successful parameter walk appends the requested literal prefix to the scoped telescope
and preserves the checker frame, the free locals and the gadget cache or its first lookup. -/
theorem paramLocalsScopedFrame {rows : U32 → Option env.Decl} :
    ∀ (iter : core.ops.range.Range Usize) (ck : check.Checker) (ty : U32)
      (params : alloc.vec.Vec U32)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker),
      inductive.param_locals_loop iter ck ty params = Result.ok out →
      ∀ params' ck', out = (.Ok params', ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en →
        GadgetsInv ck.en.t rows ck.gadgets →
        ∀ qs, RawScoped ck.en.t.scope ty (paramsF qs) →
        OpenedRun ck.en.t.scope ck.en.locals params.val qs → ValueFree ck.en.locals qs →
        TeleScoped (fun _ => False) qs →
        ∃ G' qs', QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧
          OpenedRun ck'.en.t.scope ck'.en.locals params'.val qs' ∧ ValueFree ck'.en.locals qs' ∧ TeleScoped (fun _ => False) qs' ∧
          ck'.en.t.scope.base_len = ck.en.t.scope.base_len ∧ GadgetsStep ck ck' ∧
          ∃ tail, qs' = qs ++ tail ∧ tail.length = iter.«end».val - iter.start.val ∧
            ck'.en.locals.val.length = ck.en.locals.val.length + tail.length ∧
            ∀ r, RawTermDenotes (termCell ck.en.t.scope) ty r →
              RawParamOpenAt ck'.gadgets r ck.en.locals.val.length tail := by
  partial_induct inductive.param_locals_loop
  intro loop ih iter ck ty params out h params' ck' hout G Δ hi ho hg qs hty hopened hfree teleScoped
  subst hout
  obtain ⟨⟨item, it⟩, nextEq, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  have range := range_next_cases nextEq
  cases item with
  | none =>
    obtain ⟨hparams, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hparams
    rcases range with ⟨le, _, _⟩ | ⟨_, bad, _⟩
    · exact ⟨G, qs, .refl hi ho, hg, hopened, hfree, teleScoped, rfl, .inl rfl,
        [], (List.append_nil _).symm, (Nat.sub_eq_zero_of_le le).symm, rfl, fun _ _ => trivial⟩
    · cases bad
  | some _ =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨view, hview, h⟩ := bind_eq_ok h
    cases view with
    | Pi a b =>
      obtain ⟨raw, hraw, hf⟩ := hty
      obtain ⟨node, hcell⟩ := rawTermDenotes_cell hraw
      have hp := view_node_cell ho.store.terms.store.packed ho.store.terms.store.extra hview hcell
      subst node
      obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw
      obtain ⟨⟨domain, ckU⟩, hu, h⟩ := bind_eq_ok h
      obtain ⟨g, rfl, hs, hn, hstrip⟩ := unannotated_ok ho.store.terms.store hu
      have hgU := gadgets_after ho.store.terms.store ho.env.table hg hs hn
      obtain ⟨ra', ha', hun⟩ := hstrip ra ha
      obtain ⟨⟨r, ckL⟩, hl, h⟩ := bind_eq_ok h
      cases r with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok v =>
        obtain ⟨x, hx, hloc, -, hxN, -, hxcell, -, -, -, hgL, G1, hq1, -⟩ :=
          checked_local_ok (ck := { ck with gadgets := some g }) hi ho hl
        have post : QuotePost rows G Δ ck.en ckL.en G1 := hq1
        obtain ⟨p, hpush, h⟩ := bind_eq_ok h
        obtain ⟨⟨body, t⟩, hsubst, h⟩ := bind_eq_ok h
        have slot : ckL.en.locals.val[x.val]? = some (domain, none) := by
          rw [hloc, hx]
          simp
        have hv : VarOK ckL.en.t.scope ckL.en.locals v (x, ra') := ⟨domain, none, hxcell, slot, ha'.mono hxN.cells⟩
        have past (q : U32 × RawTerm) (hq : q ∈ qs) : q.1.val < x.val := by
          obtain ⟨_, _, hqv⟩ := List.Forall₂.mem_right hopened.1 _ hq
          rw [hx]
          exact hqv.lt_len
        have opened : OpenedRun ckL.en.t.scope ckL.en.locals p.val (qs ++ [(x, ra')]) := by
          rw [Layered.Nbe.vec_push hpush]
          exact (hopened.grow hxN post.locals).push hv past
        have free : ValueFree ckL.en.locals (qs ++ [(x, ra')]) := by
          intro q hq t v hentry
          rw [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · exact hfree.grow' hopened post.locals q hq t v hentry
          · rw [slot] at hentry
            exact (Prod.mk.inj (Option.some.inj hentry)).2.symm
        obtain ⟨hq2, hbody⟩ := subst_post post.inv post.outer (by rw [hloc]; simp)
          (hb.mono hxN.cells) (.free hxcell) hsubst
        have hg2 : GadgetsInv t rows ckL.gadgets := hgU.of_eq hgL
          (hxN.trans hq2.xN) (post.xL.trans hq2.xL)
        have tele : TeleScoped (fun _ => False) (qs ++ [(x, ra')]) :=
          TeleScoped.append teleScoped ⟨fun i hi => hf i (.inl (freeIn_unannotates hun hi)), trivial⟩
        have bodyScoped : RawScoped t.scope body (paramsF (qs ++ [(x, ra')])) := by
          refine ⟨_, hbody, fun i hi => ?_⟩
          rcases freeIn_substBlock hi with inBody | ⟨value, mem, isFree⟩
          · rcases hf i (.inr inBody) with bad | ⟨q, hq, nameEq⟩
            · exact bad.elim
            · exact .inr ⟨q, List.mem_append_left _ hq, nameEq⟩
          · have eq := List.mem_singleton.mp mem
            subst value
            exact .inr ⟨(x, ra'), List.mem_append_right _ List.mem_cons_self,
              congrArg UScalar.val isFree⟩
        obtain ⟨G', qs', hq3, hg', hop', hfree', tele', base', step, tail, eq, len, localLen, literal⟩ := ih _ _ _ _ _ h _ _ rfl G1 Δ hq2.inv hq2.outer hg2
          _ bodyScoped (opened.grow hq2.xN hq2.locals) (free.grow' opened hq2.locals) tele
        have final := (post.trans hq2).trans hq3
        have cache : ck'.gadgets = some g := step.keep hgL
        refine ⟨G', qs', final, hg', hop', hfree', tele',
          base'.trans ((terms_subst_base_len hsubst).trans (checkedLocalBase (a := { ck with gadgets := some g }) hi hl)),
          .of_call hs hn cache ho.store.terms.store final.outer.store.terms.store final.xN final.xL final.env final.context,
          (x, ra') :: tail, by rw [eq, List.append_assoc]; rfl, ?_, ?_, ?_⟩
        · rcases range with ⟨_, bad, _⟩ | ⟨lt, _, start, last⟩
          · cases bad
          · rw [List.length_cons, len, start, last]
            omega
        · simp only [hloc, List.length_append, List.length_singleton] at localLen
          rw [List.length_cons]
          omega
        · intro r hr
          cases hraw.functional hr
          have rest := literal _ hbody
          simp only [hloc, List.length_append, List.length_singleton] at rest
          exact ⟨hx, ⟨g, cache, hun⟩, rest⟩
    | _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1



private theorem cachedPresent {inp : parse.Input} {rows : U32 → Option env.Decl}
    (env : EnvOK inp.t inp.env inp.context rows) (cached : CachedContextOK inp)
    (names : NameMapTotal inp.env) (route : SpellingRouteTotal inp)
    {text : Str} (fixed : SpellingText text) {n : U32}
    (resolve : synthetic.resolve inp.env inp.context text = .ok (some n)) : (rows n).isSome := by
  obtain ⟨entry, spell⟩ := spelling_returns env.table names route fixed
  have he := Result.ok_injective ((cached.2.2.2 text fixed entry spell).symm.trans resolve)
  subst entry
  exact (spelling_positive env.table spell).2.1

private theorem sliceCloneValues {α : Type} {inst : core.clone.Clone α} {s : Slice α}
    {v : alloc.vec.Vec α} (clone : ∀ a, inst.clone a = .ok a)
    (h : alloc.slice.Slice.to_vec inst s = .ok v) : v.val = s.val := by
  unfold alloc.slice.Slice.to_vec at h
  obtain ⟨s', hs', h⟩ := bind_eq_ok h
  unfold Slice.clone at hs'
  obtain ⟨l, hl, hs'⟩ := bind_eq_ok hs'
  obtain ⟨l2, hl2, p⟩ := Leap.Image.spec_eq_ok (List.clone_spec (l := s.val) (clone := inst.clone)
    (fun a _ => clone a))
  rw [hl] at hl2
  cases Result.ok_injective hl2
  cases Result.ok_injective hs'
  cases Result.ok_injective h
  simp [p.1]
  rfl

/-- The first former, checker calls, saved locals and initial registry of a successful
nested block setup. -/
theorem nestedNewCall {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {nst : inductive.Nested}
    {skip : alloc.vec.Vec U32} {localNames : Option U32}
    (h : inductive.Nested.new_inner inp cfg checks inds ctors skip localNames = Result.ok (.Ok nst, out, checksOut)) :
    ∃ (i : inductive.Ind) (t : term.Terms) (selected rest : nbe.Store) (first last : check.Checker),
      inds.val[0]? = some i ∧ term.Terms.param_levels inp.t (alloc.vec.Vec.deref i.d.params) = .ok (nst.levels, t) ∧
      parse.Input.stage_store { inp with t } checks inp.context = .ok (selected, rest) ∧
      check.Checker.with_safety cfg t inp.env inp.context selected i.d.params i.d.unsafe_ = .ok first ∧
      inductive.param_locals first i.d.ty i.params = .ok (.Ok nst.params, last) ∧
      nst.locals.val = last.en.locals.val ∧ nst.local_binders = last.en.local_binders ∧
      out = { inp with t := last.en.t } ∧ checksOut = last.en.s ∧
      nst.unsafe_ = i.d.unsafe_ ∧ nst.local_names = localNames ∧ nst.mapping.val = [] ∧
      alloc.slice.Slice.to_vec inductive.Ind.Insts.CoreCloneClone inds = .ok nst.inds ∧
      alloc.slice.Slice.to_vec inductive.Ctor.Insts.CoreCloneClone ctors = .ok nst.ctors ∧
      nst.replaced.contents.entries = [] ∧ nst.ps = i.d.params ∧ nst.np = i.params ∧
      nst.groups.val = [] ∧ nst.ctor_mapping.val = [] ∧ nst.skip_containers = skip ∧
      nst.ind_names.val = inds.val.map (·.d.name) := by
  unfold inductive.Nested.new_inner at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  have same := Result.ok_injective (hi1.symm.trans hi)
  subst i1
  obtain ⟨ps, hps, h⟩ := bind_eq_ok h
  rw [vec_clone_ok (fun _ => rfl)] at hps
  cases Result.ok_injective hps
  obtain ⟨⟨levels, t⟩, hlevels, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  have same := Result.ok_injective (hi2.symm.trans hi)
  subst i2
  obtain ⟨context, hctx, h⟩ := bind_eq_ok h
  have contextEq := input_context_eq hctx
  subst context
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨⟨selected, rest⟩, hstage, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, _⟩, htake, h⟩ := bind_eq_ok h
  cases take_terms htake
  obtain ⟨params, hparams, h⟩ := bind_eq_ok h
  rw [vec_clone_ok (fun _ => rfl)] at hparams
  cases Result.ok_injective hparams
  obtain ⟨first, hfirst, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  have same := Result.ok_injective (hi3.symm.trans hi)
  subst i3
  obtain ⟨⟨p, last⟩, hlast, h⟩ := bind_eq_ok h
  obtain ⟨savedLocals, hlocals, h⟩ := bind_eq_ok h
  obtain ⟨locals, hlocal, h⟩ := bind_eq_ok h
  obtain ⟨binders, hbind, h⟩ := bind_eq_ok h
  rw [vec_clone_ok (fun _ => rfl)] at hbind
  cases Result.ok_injective hbind
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at h
  cases p with
  | Err err => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok args =>
    obtain ⟨families, hfamilies, h⟩ := bind_eq_ok h
    obtain ⟨iter, iterRead, h⟩ := bind_eq_ok h
    unfold core.slice.Slice.iter at iterRead
    cases Result.ok_injective iterRead
    obtain ⟨mapped, mapRun, h⟩ := bind_eq_ok h
    simp only [core.iter.traits.iterator.Iterator.map.default] at mapRun
    cases Result.ok_injective mapRun
    obtain ⟨formerNames, collected, h⟩ := bind_eq_ok h
    obtain ⟨constructors, hctors, h⟩ := bind_eq_ok h
    obtain ⟨_, memo, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨i, t, selected, rest, first, last,
      by simpa using slice_index_usize_val hi, hlevels, hstage, hfirst, hlast, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, hfamilies, hctors, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · unfold nbe.Engine.impl.locals at hlocals
      cases Result.ok_injective hlocals
      have eq := sliceCloneValues (fun _ => rfl) hlocal
      simpa only [vec_deref_val] using eq
    · unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at memo
      obtain ⟨_, _, memo⟩ := bind_eq_ok memo
      cases Result.ok_injective memo
      rfl
    · simpa [sliceRest] using collect_map_slice (g := fun ind : inductive.Ind => ind.d.name)
        (fun _ _ => ⟨(), rfl⟩) collected

private theorem openedNodup {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} (opened : OpenedRun nodes locals vs qs) :
    vs.Nodup := by
  obtain ⟨paired, order⟩ := opened
  induction paired with
  | nil => exact .nil
  | @cons v q vs qs first paired ih =>
    rw [List.pairwise_cons] at order
    refine List.nodup_cons.mpr ⟨fun hv => ?_, ih order.2⟩
    obtain ⟨r, mem, next⟩ := List.Forall₂.mem_right paired.flip v hv
    obtain ⟨_, _, cell1, _, _⟩ := first
    obtain ⟨_, _, cell2, _, _⟩ := next
    have eq := expr_ast.Node.Free.inj (Option.some.inj (cell1.symm.trans cell2))
    exact (Nat.ne_of_lt (order.1 r mem)) (congrArg UScalar.val eq)

private theorem openRunBound {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} (opened : OpenedRun nodes locals vs qs)
    (wf : TermStoreWF nodes) : vs.length < 2 ^ 32 := by
  have bounded : (vs.map UScalar.val).Nodup :=
    (openedNodup opened).map (fun _ _ he => UScalar.eq_of_val_eq he)
  have short : (vs.map UScalar.val).length ≤ (List.range (termLen nodes)).length := by
    apply List.Nodup.length_le_of_subset bounded
    intro k hk
    obtain ⟨v, hmem, rfl⟩ := List.mem_map.mp hk
    exact List.mem_range.mpr (opened.lt_arena wf _ hmem)
  simp only [List.length_map, List.length_range] at short
  change vs.length ≤ arenaLen nodes.packed at short
  have bound : arenaLen nodes.packed ≤ 2 ^ 32 - 1 := by
    simpa [U32.max, U32.numBits] using wf.packedBound
  omega

private theorem nestedNewInv {cfg : limits.Config} {W0 : Nbe.World} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {nst : inductive.Nested}
    {rows : U32 → Option env.Decl} {G : Ghost} {vs : NativeVerdicts} {skip : alloc.vec.Vec U32} {localNames : Option U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hi : InstOK inp.t) (env : EnvOK inp.t inp.env inp.context rows)
    (names : NameMapTotal inp.env) (route : SpellingRouteTotal inp) (cached : CachedContextOK inp)
    (tables : NameTablesOK inp.env)
    (holder : HolderOK inp.t inp.env checks.verdict_known checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (hW0 : WorldExtends W0 (staticWorld inp.t inp.env inp.context inp.context.known))
    (store : StoreInv W0 G { checks with native := vs } inp.env)
    (closed : ∀ i ∈ inds.val, TermClosed inp.t i.d.ty)
    (h : inductive.Nested.new_inner inp cfg checks inds ctors skip localNames = Result.ok (.Ok nst, out, checksOut)) :
    out = { inp with t := out.t } ∧ TermsGrow inp.t out.t ∧
    (∃ pqs, NestedRestoreAt out.t.scope nst pqs ∧
      ∀ gL (Allow : U32 → Prop),
        (∀ i ∈ inds.val, ∀ r, RawTermDenotes (termCell inp.t.scope) i.d.ty r → ¬ RawBad gL Allow r) →
        ∀ q ∈ pqs, ¬ RawBad gL Allow q.2) ∧
    out.t.scope.base_len = inp.t.scope.base_len ∧
    HolderOK out.t out.env checksOut.verdict_known checksOut.native ∧
    checksOut.verdict_known = inp.context.known ∧
    ∃ G', StoreInv (staticWorld out.t out.env inp.context inp.context.known) G' checksOut out.env := by
  obtain ⟨i, t, selected, rest, first, last, mem, hlevels, hstage, hfirst, hlast, hlocals, _,
    hout, hstore, _, _, hmap, _, _, _, _, _⟩ := nestedNewCall h
  obtain ⟨scope, hokT, hwT, hiT, level⟩ := (terms_param_levels_steps hlevels).ok hok hlw hi
  have node : TermArenasExtend inp.t.scope t.scope := by rw [scope]; exact .refl _
  have envT := env.grow node hlw.mem hwT.mem level
  have hknown := known_new_nonlive (ev := inp.env) cached.2.1
  obtain ⟨htFirst, heFirst, hcFirst, hkFirst, _, _, _, _⟩ := checker_with_safety_fields hfirst
  have hk : first.en.known = inp.context.known := Result.ok_injective (hkFirst.symm.trans hknown)
  have hew := engineWorld_eq_staticWorld htFirst heFirst hcFirst hk
  have firstEnv : EnvOK first.en.t first.en.env first.en.context rows := by rwa [htFirst, heFirst, hcFirst]
  have firstKnown : KnownOK first.en.env first.en.context first.en.known := by
    rw [heFirst, hcFirst, hk]
    exact cached.1.knownOK
  have nat : NatReservedOK (engineWorld first.en) := by
    apply natReservedOK_engine firstEnv firstKnown
    intro text fixed n resolves
    rw [heFirst, hcFirst] at resolves
    exact cachedPresent env cached names route fixed resolves
  have worldGrow := staticWorld_extends_grow cached.2.1 env envT node level (.refl _) (.refl _)
    (fun _ _ h => h) (kn := inp.context.known)
  obtain ⟨vs0, hent⟩ : ∃ vs0 : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global,
      vs0.contents.entries = [] := by
    have hspec := KernelModel.map_clear_spec checks.native
    rw [show std.collections.hash.map.HashMap.clear checks.native = Result.ok _ from rfl, WP.spec_ok] at hspec
    exact ⟨_, hspec⟩
  have worldStore := store.mono_world_with_native (hW0.trans worldGrow) (vs := vs0)
    (fun _ _ hm => by simp [hent] at hm)
  have growHolder := holder.grow node level (.refl _) (.refl _) (rowsKept_refl _)
  have growBase := base.grow node level (.refl _) (.refl _) (rowsKept_refl _)
  let entry : GenerationCheckInput { inp with t } checks rows :=
    ⟨hokT, hwT, hiT, envT, envT.live_of_nameTables tables, cached.2.1, cached.2.2.1, cached.1,
      (fun _ => hew ▸ nat), (fun _ => ⟨G, vs0, worldStore⟩), growHolder, growBase⟩
  obtain ⟨G0, selectedInv, _, provenance⟩ := entry.stage hstage
  obtain ⟨G1, Δ, inv, outer, _, _, _, _, _, _, _, _, _, gadgets⟩ :=
    checker_with_safety_ok hfirst hokT hwT hiT envT hknown cached.1.knownOK (worldOf_static _ _ _ _)
      (fun _ _ => hew ▸ nat) selectedInv
  have start : RawScoped first.en.t.scope i.d.ty (paramsF []) :=
    RawScoped.of_closed (closed i (List.mem_of_getElem? mem)) (htFirst.symm ▸ node)
  unfold inductive.param_locals at hlast
  obtain ⟨G2, qs, post, _, opened, _, tele, baseT, _, tail, hqsEq, _, _, hRawOpen⟩ :=
    paramLocalsScopedFrame _ _ _ _ _ hlast _ _ rfl G1 Δ inv outer (gadgets.2.symm ▸ gadgetsInv_none)
      (List.nil : List (U32 × RawTerm)) start ⟨.nil, .nil⟩ (by simp [ValueFree]) trivial
  have xN : TermArenasExtend inp.t.scope last.en.t.scope := node.trans (htFirst ▸ post.xN)
  have xL : ArenaExtends inp.t.u.levels last.en.t.u.levels := level.trans (htFirst ▸ post.xL)
  have grow : TermsGrow inp.t last.en.t :=
    fun _ _ _ => ⟨post.outer.store, post.outer.levels, post.outer.inst, xN, xL⟩
  have envLast := post.env.trans heFirst
  have ctxLast := post.context.trans hcFirst
  have knownLast := post.known.trans hk
  have worldLast := engineWorld_eq_staticWorld rfl envLast ctxLast knownLast
  have outInv := post.inv.toStoreInv
  rw [worldLast, envLast] at outInv
  have key := (stage_store_from hstage).1
  have frame := checker_with_safety_store hfirst (by rw [key]; exact hknown)
  have native := post.native.trans frame.1
  have vk := post.verdictKnown.trans frame.2
  have fromOld := (VerdictsFrom.of_eq _ native vk).trans provenance
  rw [hout, hstore]
  refine ⟨rfl, grow, ?_, ?_, ?_, vk.trans key, G2, outInv⟩
  · have openedSaved : OpenedRun last.en.t.scope nst.locals nst.params.val qs := by
      have eq : nst.locals = last.en.locals := by ext; simp [hlocals]
      rwa [eq]
    refine ⟨qs, ⟨openRunBound opened post.outer.store.terms.store, openedSaved, tele, by rw [hmap]; simp⟩,
      fun gL Allow hIndNL q hq => ?_⟩
    rw [hqsEq, List.nil_append] at hq
    have hiMem : i ∈ inds.val := List.mem_of_getElem? mem
    obtain ⟨r0, hr0, _⟩ := closed i hiMem
    exact rawParamOpenAt_noBad (hRawOpen r0 (hr0.mono (htFirst.symm ▸ node).cells)) (hIndNL i hiMem r0 hr0) q hq
  · exact baseT.trans (by rw [htFirst, scope])
  · intro ctx heads n positive
    rcases fromOld n positive with ⟨hit, same⟩ | ⟨hit, same⟩
    · exact (holder.grow xN xL (.refl _) (.refl _) (rowsKept_refl _)) ctx (same ▸ heads) n hit
    · exact (base.grow xN xL (.refl _) (.refl _) (rowsKept_refl _)) ctx (same ▸ heads) n hit

private theorem nestedNewTemplateGrowth {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {nst : inductive.Nested}
    {skip : alloc.vec.Vec U32} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hi : InstOK inp.t) (env : EnvOK inp.t inp.env inp.context rows)
    (names : NameMapTotal inp.env) (route : SpellingRouteTotal inp) (cached : CachedContextOK inp)
    (tables : NameTablesOK inp.env)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (closed : ∀ i ∈ inds.val, TermClosed inp.t i.d.ty)
    (defaultStore : nbe.Store.Insts.CoreDefaultDefault.default = .ok checks)
    (call : inductive.Nested.new_template inp cfg checks inds ctors skip = .ok (.Ok nst, out, checksOut)) :
    out = { inp with t := out.t } ∧ TermsGrow inp.t out.t ∧ NestedRestoreOK out.t nst ∧
      out.t.scope.base_len = inp.t.scope.base_len ∧ nst.local_names.isSome ∧
      alloc.slice.Slice.to_vec inductive.Ctor.Insts.CoreCloneClone ctors = .ok nst.ctors ∧
      nst.replaced.contents.entries = [] := by
  obtain ⟨store, _, _, noVerdicts⟩ :=
    store_default_inv (W := staticWorld inp.t inp.env inp.context inp.context.known) (env := inp.env) defaultStore
  have holder : HolderOK inp.t inp.env checks.verdict_known checks.native := by
    intro _ _ n h
    rw [noVerdicts] at h
    cases h
  change inductive.Nested.new_inner inp cfg checks inds ctors skip (some core.num.U32.MAX) =
    .ok (.Ok nst, out, checksOut) at call
  obtain ⟨shape, grow, ⟨pqs, restore, _⟩, baseLen, _, _, _⟩ :=
    nestedNewInv (vs := checks.native) hok hlw hi env names route cached tables holder base (.refl _) store closed call
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, localNames, _, _, ctors', memo, -⟩ := nestedNewCall call
  exact ⟨shape, grow, ⟨pqs, restore⟩, baseLen, by rw [localNames]; rfl, ctors', memo⟩

private theorem setNestedCountLoop (nested : Usize) (orig : List inductive.Ind) :
    ∀ (it : core.slice.iter.IterMut inductive.Ind)
      (back : core.slice.iter.IterMut inductive.Ind → core.slice.iter.IterMut inductive.Ind)
      (out : core.slice.iter.IterMut inductive.Ind),
      inductive.Nested.set_nested_count_loop it back nested = .ok out →
      it.slice.val = orig → ∀ expected,
      (∀ final : core.slice.iter.IterMut inductive.Ind, final.slice.val.length = orig.length →
        (∀ j (hj : j < orig.length), it.i ≤ j →
          final.slice.val[j]? = some { orig[j]'hj with nested }) →
        (back final).slice.val = expected) →
      out.slice.val = expected := by
  partial_induct inductive.Nested.set_nested_count_loop
  intro loop ih it back out h same expected mk
  unfold core.slice.iter.IteratorIterMut.next at h
  dsimp only at h
  split at h
  · rename_i hlt
    have indexed : it.i < orig.length := by rw [← same]; simpa [Slice.len] using hlt
    simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    refine ih _ _ _ h same expected fun final length values => ?_
    apply mk _ (by simp [Slice.setAtNat, Slice.from_val, length])
    intro j hj before
    simp only [Slice.setAtNat, Slice.from_val]
    by_cases atJ : it.i = j
    · subst j
      rw [List.getElem?_set_self (by omega)]
      have eq : it.slice[it.i] = orig[it.i] := List.getElem_of_eq same _
      rw [eq]
    · rw [List.getElem?_set_ne atJ]
      exact values j hj (show it.i + 1 ≤ j by omega)
  · rename_i exhausted
    simp only [bind_ok] at h
    cases Result.ok_injective h
    apply mk it (by rw [same])
    intro j hj before
    have : it.i < it.slice.len := by simp [Slice.len, same]; omega
    exact (exhausted this).elim

theorem setNestedCount {before after : inductive.Nested} {nested : Usize}
    (h : inductive.Nested.set_nested_count before nested = .ok after) :
    after = { before with inds := after.inds } ∧
      after.inds.val = before.inds.val.map (fun d => { d with nested }) := by
  unfold inductive.Nested.set_nested_count at h
  simp only [MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    core.slice.Slice.iter_mut, bind_ok] at h
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  simp only [bind_ok] at h
  obtain ⟨res, loop, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨rfl, ?_⟩
  have values := setNestedCountLoop nested before.inds.val _ _ _ loop rfl
    (before.inds.val.map (fun d => { d with nested })) (fun final length read => by
      apply List.ext_getElem?
      intro i
      by_cases existsIndex : i < before.inds.val.length
      · rw [read i existsIndex (Nat.zero_le _)]
        simp [existsIndex]
      · have tooLarge : before.inds.val.length ≤ i := by omega
        rw [List.getElem?_eq_none (by rwa [length]), List.getElem?_eq_none (by simpa using tooLarge)])
  simpa [alloc.vec.Vec.val, alloc.vec.Vec.deref, Slice.from_val] using values

private theorem nestedInstantiateScopedLit {gL : LitGate} {Allow : U32 → Prop}
    {self : inductive.Nested} {inp out : parse.Input}
    {e result : U32} {params : Slice U32} {allowed : Nat → Prop}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (scopedInput : RawScopedBad inp.t.scope gL Allow e allowed)
    (scopedParams : ∀ p ∈ params.val, RawScopedBad inp.t.scope gL Allow p allowed)
    (h : inductive.Nested.instantiate_params self inp e params = .ok (.Ok result, out)) :
    RestoreStep inp out ∧ RawScopedBad out.t.scope gL Allow result allowed := by
  have work : ∀ it inp e r, inductive.Nested.instantiate_params_loop it inp e = .ok r →
      ∀ value, r.1 = .Ok value →
      StoreOK inp.t.u.levels inp.t.scope →
      RawScopedBad inp.t.scope gL Allow e allowed →
      (∀ p ∈ sliceRest it, RawScopedBad inp.t.scope gL Allow p allowed) →
      RestoreStep inp r.2 ∧ RawScopedBad r.2.t.scope gL Allow value allowed := by
    partial_induct inductive.Nested.instantiate_params_loop
    intro loop ih it inp e r h value success hok scopedInput scopedParams
    obtain ⟨⟨next, it1⟩, hNext, h⟩ := bind_eq_ok h
    obtain ⟨first, rest⟩ := slice_next_rest hNext
    cases next with
    | none =>
      cases Result.ok_injective h
      cases core.result.Result.Ok.inj success
      exact ⟨.refl hok, scopedInput⟩
    | some p =>
      have mem : p ∈ sliceRest it := List.mem_of_mem_head? first.symm
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
      obtain ⟨node, read, h⟩ := bind_eq_ok h
      cases node with
      | Pi a b =>
        obtain ⟨raw, hraw, hfree, hnl⟩ := scopedInput
        obtain ⟨n, cell⟩ := rawTermDenotes_cell hraw
        cases view_node_cell hok.terms.store.packed hok.terms.store.extra read cell
        obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv cell hraw
        obtain ⟨⟨e1, t⟩, substCall, h⟩ := bind_eq_ok h
        obtain ⟨rp, readParam, freeParam, hnlp⟩ := scopedParams p mem
        obtain ⟨same, hok1, extend, sub⟩ := terms_subst_ok hok hb readParam substCall
        have body : RawScopedBad t.scope gL Allow e1 allowed := by
          refine ⟨_, sub, fun j hi => ?_, fun hl => ?_⟩
          · rcases freeIn_substBlock hi with free | ⟨v, fromParam, free⟩
            · exact hfree j (.inr free)
            · cases List.mem_singleton.mp fromParam
              exact freeParam j free
          · rcases rawBad_substBlock hl with hl | ⟨v, fromParam, hl⟩
            · exact hnl (.inr hl)
            · cases List.mem_singleton.mp fromParam
              exact hnlp hl
        obtain ⟨fields, scopedOut⟩ := ih _ _ _ _ h _ success hok1 body
          (fun q hq => (scopedParams q (sliceRest_tail_mem rest hq)).mono extend (fun _ x => x))
        exact ⟨(RestoreStep.terms ⟨hok1, extend, same⟩).trans fields, scopedOut⟩
      | _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        cases success
  unfold inductive.Nested.instantiate_params at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  exact work _ inp e _ h result rfl hok scopedInput (by simpa [sliceRest] using scopedParams)

private theorem nestedInstantiateScoped {self : inductive.Nested} {inp out : parse.Input}
    {e result : U32} {params : Slice U32} {allowed : Nat → Prop}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (scopedInput : RawScoped inp.t.scope e allowed)
    (scopedParams : ∀ p ∈ params.val, RawScoped inp.t.scope p allowed)
    (h : inductive.Nested.instantiate_params self inp e params = .ok (.Ok result, out)) :
    RestoreStep inp out ∧ RawScoped out.t.scope result allowed :=
  let ⟨hst, hr⟩ := nestedInstantiateScopedLit (gL := ⟨false, false⟩) (Allow := fun _ => True) hok
    (RawScopedBad.of_off scopedInput) (fun p hp => RawScopedBad.of_off (scopedParams p hp)) h
  ⟨hst, hr.toLit.toScoped⟩

private def LevelCopyStep (self : inductive.LevelCopy) (t : term.Terms)
    (out : U32 × inductive.LevelCopy × term.Terms) : Prop :=
  LevelSteps t out.2.2 ∧ out.2.1.ls = self.ls ∧ out.2.1.copied = self.copied ∧
  (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
    out.1.val < arenaLen out.2.2.u.levels)

private theorem levelCopyMax {self : inductive.LevelCopy} {t : term.Terms} {a b : U32}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (ha : a.val < arenaLen t.u.levels) (hb : b.val < arenaLen t.u.levels)
    (run : inductive.LevelCopy.mk_max self t a b = .ok out) :
    LevelCopyStep self t out := by
  unfold inductive.LevelCopy.mk_max at run
  obtain ⟨⟨b1, k1⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨b2, k2⟩, -, run⟩ := bind_eq_ok run
  simp only [Aeneas.Std.uncurry_apply_pair] at run
  obtain ⟨bz, -, run⟩ := bind_eq_ok run
  obtain ⟨s, hs, run⟩ := bind_eq_ok run
  cases s with
  | inr res =>
    have hres : res = (a, self, t) ∨ res = (b, self, t) := by
      cases bz with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs; cases Result.ok_injective hs
      | true =>
        simp only [↓reduceIte] at hs
        obtain ⟨b3, -, hs⟩ := bind_eq_ok hs
        cases b3 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs; cases Result.ok_injective hs
        | true =>
          simp only [↓reduceIte] at hs
          split at hs <;> (cases Result.ok_injective hs; first | exact .inl rfl | exact .inr rfl)
    cases Result.ok_injective run
    rcases hres with rfl | rfl
    · exact ⟨.refl, rfl, rfl, fun _ _ _ => ha⟩
    · exact ⟨.refl, rfl, rfl, fun _ _ _ => hb⟩
  | inl _ =>
    dsimp only at run
    obtain ⟨bEq, -, run⟩ := bind_eq_ok run
    cases bEq with
    | true => simp only [↓reduceIte] at run; cases Result.ok_injective run; exact ⟨.refl, rfl, rfl, fun _ _ _ => ha⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨b3, -, run⟩ := bind_eq_ok run
      cases b3 with
      | true => simp only [↓reduceIte] at run; cases Result.ok_injective run; exact ⟨.refl, rfl, rfl, fun _ _ _ => hb⟩
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨b4, -, run⟩ := bind_eq_ok run
      cases b4 with
      | true => simp only [↓reduceIte] at run; cases Result.ok_injective run; exact ⟨.refl, rfl, rfl, fun _ _ _ => ha⟩
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, -, run⟩ := bind_eq_ok run
      obtain ⟨u, -, run⟩ := bind_eq_ok run
      obtain ⟨s1, hs1, run⟩ := bind_eq_ok run
      cases s1 with
      | inr res =>
        have hres : res = (b, self, t) := by
          cases u with
          | Max x y =>
            dsimp only at hs1
            obtain ⟨b6, -, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · cases Result.ok_injective hs1; rfl
            · obtain ⟨b7, -, hs1⟩ := bind_eq_ok hs1
              split at hs1
              · cases Result.ok_injective hs1; rfl
              · cases Result.ok_injective hs1
          | _ => cases Result.ok_injective hs1
        cases Result.ok_injective run
        subst hres; exact ⟨.refl, rfl, rfl, fun _ _ _ => hb⟩
      | inl _ =>
        obtain ⟨_, -, run⟩ := bind_eq_ok run
        obtain ⟨u1, -, run⟩ := bind_eq_ok run
        obtain ⟨s2, hs2, run⟩ := bind_eq_ok run
        cases s2 with
        | inr res =>
          have hres : res = (a, self, t) := by
            cases u1 with
            | Max x y =>
              dsimp only at hs2
              obtain ⟨b6, -, hs2⟩ := bind_eq_ok hs2
              split at hs2
              · cases Result.ok_injective hs2; rfl
              · obtain ⟨b7, -, hs2⟩ := bind_eq_ok hs2
                split at hs2
                · cases Result.ok_injective hs2; rfl
                · cases Result.ok_injective hs2
            | _ => cases Result.ok_injective hs2
          cases Result.ok_injective run
          subst hres; exact ⟨.refl, rfl, rfl, fun _ _ _ => ha⟩
        | inl _ =>
          dsimp only at run
          obtain ⟨b6, -, run⟩ := bind_eq_ok run
          split at run
          · split at run
            · cases Result.ok_injective run; exact ⟨.refl, rfl, rfl, fun _ _ _ => ha⟩
            · cases Result.ok_injective run; exact ⟨.refl, rfl, rfl, fun _ _ _ => hb⟩
          · obtain ⟨⟨l11, t1⟩, hlev, run⟩ := bind_eq_ok run
            cases Result.ok_injective run
            refine ⟨.step .refl hlev, rfl, rfl, fun hok hlw hi => ?_⟩
            obtain ⟨_, _, hw, _, _, read⟩ := terms_level_ok hok hlw hi hlev
            exact hw.mem.some_lt read

private theorem levelCopyIsNotZeroFields (t : term.Terms) :
    ∀ (self : inductive.LevelCopy) (l : U32) (out : Bool × inductive.LevelCopy),
      inductive.LevelCopy.is_not_zero self t l = .ok out →
      out.2.ls = self.ls ∧ out.2.copied = self.copied := by
  partial_induct inductive.LevelCopy.is_not_zero
  intro loop ih self l out run
  unwind run
  all_goals
    cases Result.ok_injective run
    first
    | exact ⟨rfl, rfl⟩
    | have next := ih _ _ _ (by assumption)
      exact next
    | have first := ih self _ _ (by assumption)
      have next := ih _ _ _ (by assumption)
      exact ⟨next.1.trans first.1, next.2.trans first.2⟩

private theorem levelCopyIMax {self : inductive.LevelCopy} {t : term.Terms} {a b : U32}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (ha : a.val < arenaLen t.u.levels) (hb : b.val < arenaLen t.u.levels)
    (run : inductive.LevelCopy.mk_imax self t a b = .ok out) :
    LevelCopyStep self t out := by
  unfold inductive.LevelCopy.mk_imax at run
  obtain ⟨⟨positive, self1⟩, test, run⟩ := bind_eq_ok run
  obtain ⟨ls, memo⟩ := levelCopyIsNotZeroFields _ _ _ _ test
  have maxFrame (call : inductive.LevelCopy.mk_max self1 t a b = .ok out) : LevelCopyStep self t out := by
    obtain ⟨step, ls1, memo1, bound⟩ := levelCopyMax ha hb call
    exact ⟨step, ls1.trans ls, memo1.trans memo, bound⟩
  unwind run
  all_goals first
    | exact maxFrame run
    | (cases Result.ok_injective run
       first
       | exact ⟨.refl, ls, memo, fun _ _ _ => ha⟩
       | exact ⟨.refl, ls, memo, fun _ _ _ => hb⟩
       | refine ⟨.step .refl (by assumption), ls, memo, fun hok hlw hi => ?_⟩
         obtain ⟨_, _, hw, _, _, read⟩ := terms_level_ok hok hlw hi (by assumption)
         exact hw.mem.some_lt read)

private def LevelCopyTracked (t : term.Terms) (copy : inductive.LevelCopy) : Prop :=
  (∀ l ∈ copy.ls.val, l.val < arenaLen t.u.levels) ∧
  (∀ k l changed, (k, (l, changed)) ∈ copy.copied.contents.entries → l.val < arenaLen t.u.levels)

private theorem LevelCopyTracked.mono {t t' : term.Terms} {copy : inductive.LevelCopy}
    (h : LevelCopyTracked t copy) (w : LevelArenaWF t.u.levels) (w' : LevelArenaWF t'.u.levels)
    (x : ArenaExtends t.u.levels t'.u.levels) : LevelCopyTracked t' copy := by
  have le := arenaLen_le_of_extends w.mem w'.mem x
  exact ⟨fun l mem => (h.1 l mem).trans_le le, fun k l b mem => (h.2 k l b mem).trans_le le⟩

private theorem LevelCopyTracked.congr {t : term.Terms} {a b : inductive.LevelCopy}
    (h : LevelCopyTracked t a) (ls : b.ls = a.ls) (memo : b.copied = a.copied) : LevelCopyTracked t b := by
  unfold LevelCopyTracked at *
  rwa [ls, memo]

private theorem LevelCopyTracked.insert {t : term.Terms} {copy : inductive.LevelCopy}
    {k l : U32} {changed : Bool} {memo old}
    (h : LevelCopyTracked t copy) (bound : l.val < arenaLen t.u.levels)
    (insert : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher copy.copied k (l, changed) = .ok (old, memo)) :
    LevelCopyTracked t { copy with copied := memo } := by
  refine ⟨h.1, fun key value flag mem => ?_⟩
  rcases hashmap_insert_mem_u32 insert _ _ mem with ⟨_, equal⟩ | prior
  · have eq := (Prod.mk.inj equal).1
    rw [eq]
    exact bound
  · exact h.2 key value flag prior

private theorem levelCopyLevel :
    ∀ (self : inductive.LevelCopy) (t : term.Terms) (l : U32) (out : (U32 × Bool) × inductive.LevelCopy × term.Terms),
      inductive.LevelCopy.level self t l = .ok out →
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t → LevelCopyTracked t self →
      LevelSteps t out.2.2 ∧ LevelCopyTracked out.2.2 out.2.1 ∧ out.1.1.val < arenaLen out.2.2.u.levels := by
  partial_induct inductive.LevelCopy.level
  intro loop ih self t l out h hok hlw hi tracked
  obtain ⟨hit, lookup, h⟩ := bind_eq_ok h
  cases hit with
  | some entry =>
    obtain ⟨l', flag⟩ := entry
    cases Result.ok_injective h
    exact ⟨.refl, tracked, tracked.2 l l' flag (hashmap_get_mem_u32 lookup)⟩
  | none =>
    simp only [lift, bind_ok] at h
    obtain ⟨node, read, h⟩ := bind_eq_ok h
    have readCell := index_cell_iff.mp read
    rw [cast_usize_val] at readCell
    have lbound := hlw.mem.some_lt readCell
    cases node with
    | Zero =>
      obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨.refl, tracked.insert lbound ins, lbound⟩
    | Param p =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨idx, _⟩, _, h⟩ := bind_eq_ok h
      cases idx with
      | none =>
        obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨.refl, tracked.insert lbound ins, lbound⟩
      | some i =>
        obtain ⟨value, readParam, h⟩ := bind_eq_ok h
        have bound := tracked.1 value (List.mem_of_getElem? (slice_index_usize_val readParam))
        obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨.refl, tracked.insert bound ins, bound⟩
    | Succ a =>
      obtain ⟨⟨⟨a1, changed⟩, copy1, t1⟩, call, h⟩ := bind_eq_ok h
      obtain ⟨steps, kept, bound⟩ := ih _ _ _ _ call hok hlw hi tracked
      obtain ⟨_, hok1, hw1, hi1, hx1⟩ := steps.ok hok hlw hi
      by_cases yes : changed = true
      · simp only [yes] at h
        obtain ⟨⟨value, t2⟩, level, h⟩ := bind_eq_ok h
        obtain ⟨_, _, hw2, _, hx2, cell⟩ := terms_level_ok hok1 hw1 hi1 level
        have outBound := hw2.mem.some_lt cell
        obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨.step steps level, (kept.mono hw1 hw2 hx2).insert outBound ins, outBound⟩
      · simp only [yes] at h
        have oldBound := lbound.trans_le (arenaLen_le_of_extends hlw.mem hw1.mem hx1)
        obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨steps, kept.insert oldBound ins, oldBound⟩
    | Max a b | IMax a b =>
      obtain ⟨⟨⟨a1, changedA⟩, copy1, t1⟩, callA, h⟩ := bind_eq_ok h
      obtain ⟨stepsA, keptA, boundA⟩ := ih _ _ _ _ callA hok hlw hi tracked
      obtain ⟨_, hok1, hw1, hi1, hx1⟩ := stepsA.ok hok hlw hi
      obtain ⟨⟨⟨b1, changedB⟩, copy2, t2⟩, callB, h⟩ := bind_eq_ok h
      obtain ⟨stepsB, keptB, boundB⟩ := ih _ _ _ _ callB hok1 hw1 hi1 keptA
      obtain ⟨_, hok2, hw2, hi2, hx2⟩ := stepsB.ok hok1 hw1 hi1
      have boundA2 := boundA.trans_le (arenaLen_le_of_extends hw1.mem hw2.mem hx2)
      have oldBound := lbound.trans_le (arenaLen_le_of_extends hlw.mem hw2.mem (hx1.trans hx2))
      by_cases yesA : changedA = true
      · simp only [yesA, ↓reduceIte] at h
        obtain ⟨⟨r, copy3, t3⟩, call, h⟩ := bind_eq_ok h
        have step : LevelCopyStep copy2 t2 (r, copy3, t3) := by
          first
          | exact levelCopyMax boundA2 boundB call
          | exact levelCopyIMax boundA2 boundB call
        obtain ⟨steps, ls, memo, bounded⟩ := step
        obtain ⟨_, _, hw3, _, hx3⟩ := steps.ok hok2 hw2 hi2
        have outBound := bounded hok2 hw2 hi2
        obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨(stepsA.trans stepsB).trans steps,
          ((keptB.mono hw2 hw3 hx3).congr ls memo).insert outBound ins, outBound⟩
      · simp only [yesA] at h
        by_cases yesB : changedB = true
        · simp only [yesB] at h
          obtain ⟨⟨r, copy3, t3⟩, call, h⟩ := bind_eq_ok h
          have step : LevelCopyStep copy2 t2 (r, copy3, t3) := by
            first
            | exact levelCopyMax boundA2 boundB call
            | exact levelCopyIMax boundA2 boundB call
          obtain ⟨steps, ls, memo, bounded⟩ := step
          obtain ⟨_, _, hw3, _, hx3⟩ := steps.ok hok2 hw2 hi2
          have outBound := bounded hok2 hw2 hi2
          obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact ⟨(stepsA.trans stepsB).trans steps,
            ((keptB.mono hw2 hw3 hx3).congr ls memo).insert outBound ins, outBound⟩
        · simp only [yesB] at h
          obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact ⟨stepsA.trans stepsB, keptB.insert oldBound ins, oldBound⟩


private theorem levelCopyMany (e c c1 : U32) (empty empty1 : Bool)
    (us : smallvec.SmallVec (Array U32 4#usize) U32)
    (memo : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ∀ (it : core.slice.iter.Iter U32) (t : term.Terms) (copy : inductive.LevelCopy)
      (acc : alloc.vec.Vec U32) (out : term.Terms × inductive.LevelCopy × alloc.vec.Vec U32),
      inductive.copy_levels.go_loop it t e copy memo c empty c1 empty1 us acc = .ok out →
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t → LevelCopyTracked t copy →
      (∀ l ∈ acc.val, l.val < arenaLen t.u.levels) →
      LevelSteps t out.1 ∧ LevelCopyTracked out.1 out.2.1 ∧
        ∀ l ∈ out.2.2.val, l.val < arenaLen out.1.u.levels := by
  partial_induct inductive.copy_levels.go_loop
  intro loop ih it t copy acc out h hok hw hi tracked bounded
  obtain ⟨⟨step, it1⟩, _, h⟩ := bind_eq_ok h
  cases step with
  | none => cases Result.ok_injective h; exact ⟨.refl, tracked, bounded⟩
  | some l =>
    obtain ⟨⟨⟨value, changed⟩, copy1, t1⟩, copyLevel, h⟩ := bind_eq_ok h
    obtain ⟨steps, kept, bound⟩ := levelCopyLevel _ _ _ _ copyLevel hok hw hi tracked
    obtain ⟨_, hok1, hw1, hi1, hx1⟩ := steps.ok hok hw hi
    obtain ⟨acc1, push, h⟩ := bind_eq_ok h
    have bounded1 : ∀ l ∈ acc1.val, l.val < arenaLen t1.u.levels := by
      intro l mem
      rw [Layered.Nbe.vec_push push, List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact (bounded _ mem).trans_le (arenaLen_le_of_extends hw.mem hw1.mem hx1)
      · exact bound
    obtain ⟨steps1, kept1, allBound⟩ := ih _ _ _ _ _ h hok1 hw1 hi1 kept bounded1
    exact ⟨steps.trans steps1, kept1, allBound⟩

private abbrev CopyExprMemo := std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private def CopyExprMemoOKLit (nodes : scope_backend.Storage) (gL : LitGate) (Allow : U32 → Prop)
    (F : Nat → Prop) (memo : CopyExprMemo) : Prop :=
  ∀ k v, (k, v) ∈ memo.contents.entries → RawScopedBad nodes gL Allow v F

private abbrev CopyExprMemoOK (nodes : scope_backend.Storage) (F : Nat → Prop) (memo : CopyExprMemo) : Prop :=
  ∀ k v, (k, v) ∈ memo.contents.entries → RawScoped nodes v F

private theorem CopyExprMemoOK.mono {a b : scope_backend.Storage} {F : Nat → Prop} {memo : CopyExprMemo}
    (h : CopyExprMemoOK a F memo) (grow : TermArenasExtend a b) : CopyExprMemoOK b F memo :=
  fun k v mem => (h k v mem).mono grow fun _ x => x

private theorem CopyExprMemoOK.insert {nodes : scope_backend.Storage} {F : Nat → Prop} {memo memo' : CopyExprMemo}
    {k v : U32} {old}
    (h : CopyExprMemoOK nodes F memo) (valid : RawScoped nodes v F)
    (insert : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher memo k v = .ok (old, memo')) :
    CopyExprMemoOK nodes F memo' := by
  intro k1 v1 mem
  rcases hashmap_insert_mem_u32 insert _ _ mem with ⟨_, rfl⟩ | prior
  · exact valid
  · exact h k1 v1 prior

private theorem CopyExprMemoOKLit.mono {a b : scope_backend.Storage} {gL : LitGate} {Allow : U32 → Prop}
    {F : Nat → Prop} {memo : CopyExprMemo}
    (h : CopyExprMemoOKLit a gL Allow F memo) (grow : TermArenasExtend a b) : CopyExprMemoOKLit b gL Allow F memo :=
  fun k v mem => (h k v mem).mono grow fun _ x => x

private theorem CopyExprMemoOKLit.insert {nodes : scope_backend.Storage} {gL : LitGate} {Allow : U32 → Prop}
    {F : Nat → Prop} {memo memo' : CopyExprMemo}
    {k v : U32} {old}
    (h : CopyExprMemoOKLit nodes gL Allow F memo) (valid : RawScopedBad nodes gL Allow v F)
    (insert : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher memo k v = .ok (old, memo')) :
    CopyExprMemoOKLit nodes gL Allow F memo' := by
  intro k' v' mem
  rcases hashmap_insert_mem_u32 insert _ _ mem with ⟨_, rfl⟩ | prior
  · exact valid
  · exact h _ _ prior

private theorem nestedNodeScopedLit {gL : LitGate} {Allow : U32 → Prop} {t t' : term.Terms}
    {node : expr_ast.Node} {out : U32} {raw : RawTerm}
    {F : Nat → Prop}
    (hok : StoreOK t.u.levels t.scope)
    (view : RawOfNode (termCell t.scope) node raw)
    (allowed : ∀ i, FreeIn i raw → F i.val) (hnl : ¬ RawBad gL Allow raw)
    (h : term.Terms.node t node = .ok (out, t')) :
    ScopeGrow t t' ∧ RawScopedBad t'.scope gL Allow out F := by
  obtain ⟨hst, extend, _, _⟩ := terms_node_store_ok hok h
  obtain ⟨_, _, _, read⟩ := node_raw hok.terms.store view h
  exact ⟨⟨hst, extend, terms_node_scopeOnly h⟩, raw, read, allowed, hnl⟩

private theorem nestedNodeScoped {t t' : term.Terms} {node : expr_ast.Node} {out : U32} {raw : RawTerm}
    {F : Nat → Prop} (hok : StoreOK t.u.levels t.scope) (view : RawOfNode (termCell t.scope) node raw)
    (allowed : ∀ i, FreeIn i raw → F i.val) (h : term.Terms.node t node = .ok (out, t')) :
    ScopeGrow t t' ∧ RawScoped t'.scope out F :=
  let ⟨hg, hr⟩ := nestedNodeScopedLit (gL := ⟨false, false⟩) (Allow := fun _ => True) hok view allowed rawBad_off h
  ⟨hg, hr.toLit.toScoped⟩

private theorem constantScopedLit {gL : LitGate} {Allow : U32 → Prop} {t t' : term.Terms}
    {n i : U32} {us : Slice U32} {F : Nat → Prop}
    (hok : StoreOK t.u.levels t.scope) (hAl : Allow n) (h : term.Terms.constant t n us = .ok (i, t')) :
    ScopeGrow t t' ∧ RawScopedBad t'.scope gL Allow i F := by
  obtain ⟨store, extend, _, raw⟩ := constant_store_ok hok h
  exact ⟨⟨store, extend, constant_scope h⟩, _, raw, fun _ impossible => impossible.elim, fun hl => hl hAl⟩

private theorem constantScoped {t t' : term.Terms} {n i : U32} {us : Slice U32} {F : Nat → Prop}
    (hok : StoreOK t.u.levels t.scope) (h : term.Terms.constant t n us = .ok (i, t')) :
    ScopeGrow t t' ∧ RawScoped t'.scope i F :=
  let ⟨hg, hr⟩ := constantScopedLit (gL := ⟨false, false⟩) (Allow := fun _ => True) hok trivial h
  ⟨hg, hr.toLit.toScoped⟩

private theorem appsScopedLit {gL : LitGate} {Allow : U32 → Prop} {t t' : term.Terms}
    {f i : U32} {args : Slice U32} {F : Nat → Prop}
    (hok : StoreOK t.u.levels t.scope) (head : RawScopedBad t.scope gL Allow f F)
    (arguments : ∀ a ∈ args.val, RawScopedBad t.scope gL Allow a F) (h : term.Terms.apps t f args = .ok (i, t')) :
    ScopeGrow t t' ∧ RawScopedBad t'.scope gL Allow i F := by
  obtain ⟨raw, read, allowed, hnlH⟩ := head
  obtain ⟨argTerms, pairs, values⟩ := forall₂_choose
    (R := fun x y => RawTermDenotes (termCell t.scope) x y)
    (Q := fun y => (∀ j, FreeIn j y → F j.val) ∧ ¬ RawBad gL Allow y) arguments
  obtain ⟨hst, extend, _, reader⟩ := apps_store_ok hok read pairs h
  refine ⟨⟨hst, extend, apps_scope h⟩, _, reader, fun j hj => ?_, fun hl => ?_⟩
  · rcases freeIn_foldl_app hj with hj | ⟨x, hx, hj⟩
    · exact allowed j hj
    · exact (values x hx).1 j hj
  · rcases rawBad_foldl_app hl with hl | ⟨x, hx, hl⟩
    · exact hnlH hl
    · exact (values x hx).2 hl

private theorem appsScoped {t t' : term.Terms} {f i : U32} {args : Slice U32} {F : Nat → Prop}
    (hok : StoreOK t.u.levels t.scope) (head : RawScoped t.scope f F)
    (arguments : ∀ a ∈ args.val, RawScoped t.scope a F) (h : term.Terms.apps t f args = .ok (i, t')) :
    ScopeGrow t t' ∧ RawScoped t'.scope i F :=
  let ⟨hg, hr⟩ := appsScopedLit (gL := ⟨false, false⟩) (Allow := fun _ => True) hok (RawScopedBad.of_off head)
    (fun a ha => RawScopedBad.of_off (arguments a ha)) h
  ⟨hg, hr.toLit.toScoped⟩


private abbrev CopyExprOut := U32 × term.Terms × inductive.LevelCopy × CopyExprMemo

private def CopyExprRun (gL : LitGate) (Allow : U32 → Prop) (t : term.Terms) (F : Nat → Prop) (out : CopyExprOut) : Prop :=
  TermsGrow t out.2.1 ∧ LevelCopyTracked out.2.1 out.2.2.1 ∧
  CopyExprMemoOKLit out.2.1.scope gL Allow F out.2.2.2 ∧ RawScopedBad out.2.1.scope gL Allow out.1 F

private theorem LevelSteps.termsGrow {t t' : term.Terms} (h : LevelSteps t t') : TermsGrow t t' := by
  intro hok hw hi
  obtain ⟨eq, hok1, hw1, hi1, hx1⟩ := h.ok hok hw hi
  exact ⟨hok1, hw1, hi1, by rw [eq]; exact .refl _, hx1⟩

private theorem copyExprFinish {gL : LitGate} {Allow : U32 → Prop} {t : term.Terms} {node : expr_ast.Node}
    {lc : inductive.LevelCopy} {memo : CopyExprMemo} {e : U32}
    {F : Nat → Prop} {out : CopyExprOut}
    (hok : StoreOK t.u.levels t.scope) (record : LevelCopyTracked t lc)
    (kept : CopyExprMemoOKLit t.scope gL Allow F memo) (source : RawScopedBad t.scope gL Allow e F)
    (build : ∃ raw, RawOfNode (termCell t.scope) node raw ∧ (∀ j, FreeIn j raw → F j.val) ∧ ¬ RawBad gL Allow raw)
    (h : (do
      let b ← scope_backend.Storage.same_node t.scope e node
      if b then
        let (_, updated) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher memo e e
        Result.ok (e, t, lc, updated)
      else
        let (r, t1) ← term.Terms.node t node
        let (_, updated) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher memo e r
        Result.ok (r, t1, lc, updated)) = .ok out) :
    CopyExprRun gL Allow t F out := by
  obtain ⟨same, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨⟨_, _⟩, inserted, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨.refl _, record, kept.insert source inserted, source⟩
  · obtain ⟨⟨r, t1⟩, step, h⟩ := bind_eq_ok h
    obtain ⟨raw, nodeRaw, scopedNode, hnlNode⟩ := build
    obtain ⟨grow, result⟩ := nestedNodeScopedLit hok nodeRaw scopedNode hnlNode step
    obtain ⟨⟨_, _⟩, inserted, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have same := ScopeOnly.u grow.2.2
    exact ⟨grow.termsGrow, by
      change LevelCopyTracked t1 lc
      unfold LevelCopyTracked at *
      rwa [same], (kept.mono grow.2.1).insert result inserted, result⟩

private def CopyExprReady (gL : LitGate) (Allow : U32 → Prop) (t : term.Terms) (F : Nat → Prop)
    (out : term.Terms × inductive.LevelCopy × CopyExprMemo × expr_ast.Node) : Prop :=
  TermsGrow t out.1 ∧ LevelCopyTracked out.1 out.2.1 ∧ CopyExprMemoOKLit out.1.scope gL Allow F out.2.2.1 ∧
    ∃ raw, RawOfNode (termCell out.1.scope) out.2.2.2 raw ∧ (∀ j, FreeIn j raw → F j.val) ∧ ¬ RawBad gL Allow raw

private def CopyExprCallable (go : term.Terms → U32 → inductive.LevelCopy → CopyExprMemo → Result CopyExprOut)
    (gL : LitGate) (Allow : U32 → Prop) (F : Nat → Prop) : Prop :=
  ∀ t e copy memo out, go t e copy memo = .ok out →
    StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
    LevelCopyTracked t copy → CopyExprMemoOKLit t.scope gL Allow F memo →
    RawScopedBad t.scope gL Allow e F → CopyExprRun gL Allow t F out

private def CopyExprOutcome (gL : LitGate) (Allow : U32 → Prop) (t : term.Terms) (F : Nat → Prop)
    (out : Sum (term.Terms × inductive.LevelCopy × CopyExprMemo × expr_ast.Node) CopyExprOut) : Prop :=
  match out with
  | .inl out => CopyExprReady gL Allow t F out
  | .inr out => CopyExprRun gL Allow t F out

private theorem copyExprBinary {gL : LitGate} {Allow : U32 → Prop}
    {loop : term.Terms → U32 → inductive.LevelCopy → CopyExprMemo → Result CopyExprOut}
    {F : Nat → Prop} (ih : CopyExprCallable loop gL Allow F)
    (mk : U32 → U32 → expr_ast.Node) (mkRaw : RawTerm → RawTerm → RawTerm)
    (node : ∀ nodes a b ra rb, RawTermDenotes nodes a ra → RawTermDenotes nodes b rb →
      RawOfNode nodes (mk a b) (mkRaw ra rb))
    (frees : ∀ i ra rb, FreeIn i (mkRaw ra rb) → FreeIn i ra ∨ FreeIn i rb)
    (hlit : ∀ ra rb, RawBad gL Allow (mkRaw ra rb) → RawBad gL Allow ra ∨ RawBad gL Allow rb)
    {t : term.Terms} {a b : U32} {copy : inductive.LevelCopy} {memo : CopyExprMemo}
    {out : Sum (term.Terms × inductive.LevelCopy × CopyExprMemo × expr_ast.Node) CopyExprOut}
    (h : (do
      let (a1, t1, copy1, memo1) ← loop t a copy memo
      let (b1, t2, copy2, memo2) ← loop t1 b copy1 memo1
      Result.ok (Sum.inl (t2, copy2, memo2, mk a1 b1))) = .ok out)
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hi : InstOK t)
    (tracked : LevelCopyTracked t copy) (memoOK : CopyExprMemoOKLit t.scope gL Allow F memo)
    (aOK : RawScopedBad t.scope gL Allow a F) (bOK : RawScopedBad t.scope gL Allow b F) :
    CopyExprOutcome gL Allow t F out := by
  obtain ⟨⟨a1, t1, copy1, memo1⟩, callA, h⟩ := bind_eq_ok h
  obtain ⟨growA, copyA, memoA, termA⟩ := ih _ _ _ _ _ callA hok hw hi tracked memoOK aOK
  obtain ⟨hok1, hw1, hi1, hx1, _⟩ := growA hok hw hi
  obtain ⟨⟨b1, t2, copy2, memo2⟩, callB, h⟩ := bind_eq_ok h
  obtain ⟨growB, copyB, memoB, termB⟩ := ih _ _ _ _ _ callB hok1 hw1 hi1 copyA memoA
    (bOK.mono hx1 (fun _ x => x))
  cases Result.ok_injective h
  obtain ⟨ra, ha, fa, hnla⟩ := termA
  obtain ⟨rb, hb, fb, hnlb⟩ := termB
  have hx2 := (growB hok1 hw1 hi1).2.2.2.1
  exact ⟨growA.trans growB, copyB, memoB, _, node _ _ _ _ _ (ha.mono hx2.cells) hb,
    fun j occ => (frees _ _ _ occ).elim (fa j) (fb j), fun hl => (hlit _ _ hl).elim hnla hnlb⟩


private theorem copyExprConstReady {gL : LitGate} {Allow : U32 → Prop} {t : term.Terms} {e c : U32} {empty : Bool}
    {copy : inductive.LevelCopy} {memo : CopyExprMemo} {F : Nat → Prop}
    {out : term.Terms × inductive.LevelCopy × expr_ast.universe_args.UniverseArgs}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hi : InstOK t)
    (tracked : LevelCopyTracked t copy) (memoOK : CopyExprMemoOKLit t.scope gL Allow F memo)
    (hAl : Allow c)
    (h : (if empty then
      do
        let ua ← expr_ast.universe_args.UniverseArgs.new (alloc.vec.Vec.new U32)
        Result.ok (t, copy, ua)
      else
        do
          let us ← scope_backend.Storage.const_universe_args t.scope e
          let i ← smallvec.SmallVec.len (ArrayT4.Insts.SmallvecArray U32) us
          let acc := alloc.vec.Vec.with_capacity U32 i
          let it ← SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
            (ArrayT4.Insts.SmallvecArray U32) us
          let (t1, copy1, args) ← inductive.copy_levels.go_loop it t e copy memo c empty c empty us acc
          let ua ← expr_ast.universe_args.UniverseArgs.new args
          Result.ok (t1, copy1, ua)) = .ok out) :
    CopyExprReady gL Allow t F (out.1, out.2.1, memo, .Const c out.2.2) := by
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨.refl _, tracked, memoOK, _, rfl, fun _ occ => occ.elim, fun hl => hl hAl⟩
  · obtain ⟨us, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨it, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, copy1, args⟩, copied, h⟩ := bind_eq_ok h
    obtain ⟨grow, tracked1, _⟩ := levelCopyMany _ _ _ _ _ _ _ _ _ _ _ _ copied hok hw hi tracked
      (by change ∀ l ∈ ([] : List U32), l.val < arenaLen t.u.levels; simp)
    obtain ⟨hs, _, _, _, _⟩ := grow.ok hok hw hi
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨grow.termsGrow, tracked1, hs.symm ▸ memoOK, _, rfl, fun _ occ => occ.elim, fun hl => hl hAl⟩

private theorem copyExprScoped (gL : LitGate) (Allow : U32 → Prop) (F : Nat → Prop) :
    CopyExprCallable inductive.copy_levels.go gL Allow F := by
  unfold CopyExprCallable
  partial_induct inductive.copy_levels.go
  intro loop ih t e copy memo out run hok hw hi tracked memoOK source
  have ih' : CopyExprCallable loop gL Allow F := ih
  obtain ⟨hit, lookup, run⟩ := bind_eq_ok run
  cases hit with
  | some value =>
    cases Result.ok_injective run
    exact ⟨.refl _, tracked, memoOK, memoOK _ _ (hashmap_get_mem_u32 lookup)⟩
  | none =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
    obtain ⟨view, read, run⟩ := bind_eq_ok run
    obtain ⟨stage, select, run⟩ := bind_eq_ok run
    have certificate : CopyExprOutcome gL Allow t F stage := by
      obtain ⟨raw, decoded, freeness, hnl⟩ := source
      obtain ⟨cell, readCell⟩ := rawTermDenotes_cell decoded
      cases view with
      | «Sort» level =>
        obtain ⟨⟨⟨l1, changed⟩, copy1, t1⟩, step, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        obtain ⟨grown, tracked1, _⟩ := levelCopyLevel _ _ _ _ step hok hw hi tracked
        have hs := (grown.ok hok hw hi).1
        exact ⟨grown.termsGrow, tracked1, hs.symm ▸ memoOK, _, rfl, fun _ absent => absent.elim, fun hl => hl⟩
      | Const c empty =>
        obtain ⟨⟨t1, copy1, args⟩, levels, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        have hAlC : Allow c := rawScopedBad_const_allow hok.terms.store ⟨raw, decoded, freeness, hnl⟩ read
        exact copyExprConstReady (e := e) (c := c) (empty := empty) hok hw hi tracked memoOK hAlC levels
      | App a b | Lam a b | Pi a b =>
        cases view_node_cell hok.terms.store.packed hok.terms.store.extra read readCell
        obtain ⟨ra, rb, rfl, hA, hB⟩ := raw_inv readCell decoded
        have ha : RawScopedBad t.scope gL Allow a F := ⟨_, hA, fun j occurs => freeness j (.inl occurs), fun hl => hnl (.inl hl)⟩
        have hb : RawScopedBad t.scope gL Allow b F := ⟨_, hB, fun j occurs => freeness j (.inr occurs), fun hl => hnl (.inr hl)⟩
        first
        | refine copyExprBinary ih' .App .app (fun _ _ _ _ _ h1 h2 => ⟨_, _, rfl, h1, h2⟩)
            (fun _ _ _ h => h) (fun _ _ h => h) ?_ hok hw hi tracked memoOK ha hb
          exact select
        | refine copyExprBinary ih' .Lam .lam (fun _ _ _ _ _ h1 h2 => ⟨_, _, rfl, h1, h2⟩)
            (fun _ _ _ h => h) (fun _ _ h => h) ?_ hok hw hi tracked memoOK ha hb
          exact select
        | refine copyExprBinary ih' .Pi .pi (fun _ _ _ _ _ h1 h2 => ⟨_, _, rfl, h1, h2⟩)
            (fun _ _ _ h => h) (fun _ _ h => h) ?_ hok hw hi tracked memoOK ha hb
          exact select
      | Let a b c =>
        cases view_node_cell hok.terms.store.packed hok.terms.store.extra read readCell
        obtain ⟨ra, rb, rc, rfl, hA, hB, hC⟩ := raw_inv readCell decoded
        have ha : RawScopedBad t.scope gL Allow a F := ⟨_, hA, fun j occurs => freeness j (.inl occurs), fun hl => hnl (.inl hl)⟩
        have hb : RawScopedBad t.scope gL Allow b F := ⟨_, hB, fun j occurs => freeness j (.inr (.inl occurs)), fun hl => hnl (.inr (.inl hl))⟩
        have hc : RawScopedBad t.scope gL Allow c F := ⟨_, hC, fun j occurs => freeness j (.inr (.inr occurs)), fun hl => hnl (.inr (.inr hl))⟩
        obtain ⟨⟨a1, t1, copy1, memo1⟩, callA, select⟩ := bind_eq_ok select
        obtain ⟨growA, keepA, memoA, termA⟩ := ih' _ _ _ _ _ callA hok hw hi tracked memoOK ha
        obtain ⟨hok1, hw1, hi1, hx1, _⟩ := growA hok hw hi
        obtain ⟨⟨b1, t2, copy2, memo2⟩, callB, select⟩ := bind_eq_ok select
        obtain ⟨growB, keepB, memoB, termB⟩ := ih' _ _ _ _ _ callB hok1 hw1 hi1 keepA memoA
          (hb.mono hx1 (fun _ x => x))
        obtain ⟨hok2, hw2, hi2, hx2, _⟩ := growB hok1 hw1 hi1
        obtain ⟨⟨c1, t3, copy3, memo3⟩, callC, select⟩ := bind_eq_ok select
        obtain ⟨growC, keepC, memoC, termC⟩ := ih' _ _ _ _ _ callC hok2 hw2 hi2 keepB memoB
          (hc.mono (hx1.trans hx2) (fun _ x => x))
        obtain ⟨_, _, _, hx3, _⟩ := growC hok2 hw2 hi2
        cases Result.ok_injective select
        obtain ⟨ra1, ha1, fa1, hnla1⟩ := termA
        obtain ⟨rb1, hb1, fb1, hnlb1⟩ := termB
        obtain ⟨rc1, hc1, fc1, hnlc1⟩ := termC
        exact ⟨(growA.trans growB).trans growC, keepC, memoC, _,
          ⟨_, _, _, rfl, ha1.mono (hx2.trans hx3).cells, hb1.mono hx3.cells, hc1⟩,
          fun j occ => occ.elim (fa1 j) (fun sum => sum.elim (fb1 j) (fc1 j)),
          fun hl => hl.elim hnla1 (fun sum => sum.elim hnlb1 hnlc1)⟩
      | Proj n i a =>
        cases view_node_cell hok.terms.store.packed hok.terms.store.extra read readCell
        obtain ⟨ra, rfl, ha⟩ := raw_inv readCell decoded
        obtain ⟨⟨a1, t1, copy1, memo1⟩, call, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        obtain ⟨grow, keep, memoValid, rawScoped⟩ :=
          ih' _ _ _ _ _ call hok hw hi tracked memoOK ⟨_, ha, freeness, hnl⟩
        obtain ⟨ra1, ha1, fa1, hnla1⟩ := rawScoped
        exact ⟨grow, keep, memoValid, _, ⟨_, rfl, ha1⟩, fa1, hnla1⟩
      | _ =>
        cases Result.ok_injective select
        exact ⟨.refl _, tracked, memoOK, raw, decoded, freeness, hnl⟩
    cases stage with
    | inr reused =>
      cases Result.ok_injective run
      exact certificate
    | inl built =>
      obtain ⟨t1, copy1, memo1, node⟩ := built
      obtain ⟨grow, keep, memoValid, rebuild⟩ := certificate
      obtain ⟨hok1, _, _, hx1, _⟩ := grow hok hw hi
      obtain ⟨grow1, keep1, memoValid1, scoped1⟩  := copyExprFinish (e := e) (lc := copy1) (memo := memo1) (node := node) hok1 keep memoValid
        (source.mono hx1 (fun _ x => x)) rebuild run
      exact ⟨grow.trans grow1, keep1, memoValid1, scoped1⟩

/-- Whenever the default constructor for `HashMap U32 V` (with `FxBuildHasher` and the global allocator) returns `.ok memo`, `memo.contents.entries` is empty (`[]`). Used when initializing memo maps in `copy_levels` and template construction. -/
theorem newHashEmpty {V : Type} {memo : std.collections.hash.map.HashMap U32 V
    rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 V
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = .ok memo) : memo.contents.entries = [] := by
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem copyLevelsScopedLit {gL : LitGate} {Allow : U32 → Prop} {t t' : term.Terms}
    {e r : U32} {ps ls : Slice U32} {F : Nat → Prop}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hi : InstOK t)
    (bounds : ∀ l ∈ ls.val, l.val < arenaLen t.u.levels)
    (source : RawScopedBad t.scope gL Allow e F)
    (h : inductive.copy_levels t e ps ls = .ok (.Ok r, t')) :
    TermsGrow t t' ∧ RawScopedBad t'.scope gL Allow r F := by
  unfold inductive.copy_levels at h
  simp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · obtain ⟨empty, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h
      exact ⟨.refl _, source⟩
    · obtain ⟨copy, created, h⟩ := bind_eq_ok h
      obtain ⟨memo, memoNew, h⟩ := bind_eq_ok h
      have tracked : LevelCopyTracked t copy := by
        unfold inductive.LevelCopy.new at created
        obtain ⟨first, hfirst, created⟩ := bind_eq_ok created
        obtain ⟨zero, _, created⟩ := bind_eq_ok created
        cases Result.ok_injective created
        refine ⟨bounds, fun _ _ _ mem => ?_⟩
        simp [newHashEmpty hfirst] at mem
      have memoOK : CopyExprMemoOKLit t.scope gL Allow F memo := by
        intro k v hmem
        simp [newHashEmpty memoNew] at hmem
      obtain ⟨⟨value, final, copy1, memo1⟩, step, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨grow, _, _, result⟩ := copyExprScoped gL Allow F _ _ _ _ _ step hok hw hi tracked memoOK source
      exact ⟨grow, result⟩

/-- Successful level copying extends the term store and preserves the source expression's free-variable scope. -/
theorem copyLevelsScoped {t t' : term.Terms} {e r : U32} {ps ls : Slice U32} {F : Nat → Prop}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hi : InstOK t)
    (bounds : ∀ l ∈ ls.val, l.val < arenaLen t.u.levels)
    (source : RawScoped t.scope e F)
    (h : inductive.copy_levels t e ps ls = .ok (.Ok r, t')) :
    TermsGrow t t' ∧ RawScoped t'.scope r F :=
  let ⟨hg, hr⟩ := copyLevelsScopedLit (gL := ⟨false, false⟩) (Allow := fun _ => True) hok hw hi bounds
    (RawScopedBad.of_off source) h
  ⟨hg, hr.toLit.toScoped⟩


private theorem piArityLoopBound (t : term.Terms) (hwf : TermStoreWF t.scope) :
    ∀ e arity result, inductive.pi_arity_loop t e arity = .ok result →
      ∀ raw, RawTermDenotes (termCell t.scope) e raw →
      ∃ path : List U32, path.Nodup ∧
        (∀ p ∈ path, ∃ r, RawTermDenotes (termCell t.scope) p r ∧ sizeOf r ≤ sizeOf raw) ∧
        result.val ≤ arity.val + path.length := by
  partial_induct inductive.pi_arity_loop
  intro loop ih e arity result run raw denotes
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
  obtain ⟨view, read, run⟩ := bind_eq_ok run
  cases view with
  | Pi a b =>
    obtain ⟨n, cell⟩ := rawTermDenotes_cell denotes
    cases view_node_cell hwf.packed hwf.extra read cell
    obtain ⟨ra, rb, rfl, readA, readB⟩ := raw_inv cell denotes
    simp only [lift, bind_ok] at run
    obtain ⟨path, nodup, readings, count⟩ := ih _ _ _ run _ readB
    refine ⟨e :: path, List.nodup_cons.mpr ⟨?_, nodup⟩, ?_, ?_⟩
    · intro collision
      obtain ⟨old, hOld, hsize⟩ := readings e collision
      rw [RawTermDenotes.functional hOld denotes] at hsize
      simp only [RawTerm.pi.sizeOf_spec] at hsize
      omega
    · intro p belongs
      rcases List.mem_cons.mp belongs with rfl | prior
      · exact ⟨_, denotes, le_rfl⟩
      · obtain ⟨r, hr, hsize⟩ := readings p prior
        exact ⟨r, hr, hsize.trans (by simp [RawTerm.pi.sizeOf_spec])⟩
    · rw [Usize.wrapping_add_val_eq] at count
      have le := Nat.mod_le (arity.val + (1#usize).val) (UScalar.size UScalarTy.Usize)
      simp only [List.length_cons]
      have one : (1#usize).val = 1 := by simp
      rw [one] at count le
      omega
  | _ =>
    cases Result.ok_injective run
    exact ⟨[], .nil, by simp, by simp⟩

private theorem piArityBound {t : term.Terms} {e : U32} {arity : Usize} {F : Nat → Prop}
    (hok : StoreOK t.u.levels t.scope) (source : RawScoped t.scope e F)
    (h : inductive.pi_arity t e = .ok arity) : arity.val ≤ U32.max := by
  obtain ⟨raw, read, _⟩ := source
  obtain ⟨path, nodup, readings, count⟩ := piArityLoopBound t hok.terms.store _ _ _ h _ read
  have mapped : (path.map UScalar.val).Nodup := nodup.map (fun _ _ h => UScalar.eq_of_val_eq h)
  have short : (path.map UScalar.val).length ≤ (List.range (termLen t.scope)).length := by
    apply List.Nodup.length_le_of_subset mapped
    intro k present
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp present
    obtain ⟨r, read, _⟩ := readings p mem
    exact List.mem_range.mpr (rawTermDenotes_lt hok.terms.store read)
  simp only [List.length_map, List.length_range] at short
  exact (by simpa using count : arity.val ≤ path.length).trans (short.trans hok.terms.store.packedBound)

/-! ### Constructor replacement -/

private theorem nestedBindBad {gL : LitGate} {Allow : U32 → Prop} {nst : inductive.Nested}
    {inp inp' : parse.Input} {e r : U32} {pqs : List (U32 × RawTerm)}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hn : NestedRestoreAtLit inp.t.scope gL nst pqs)
    (hpqs : ∀ q ∈ pqs, ¬ RawBad gL Allow q.2)
    (he : RawScopedBad inp.t.scope gL Allow e (paramsF pqs))
    (h : inductive.Nested.bind nst inp e false = .ok (r, inp')) :
    RestoreStep inp inp' ∧ RawScopedBad inp'.t.scope gL Allow r (fun _ => False) := by
  have heLit := he.toLit
  obtain ⟨rb, hrb, _, hnb⟩ := he
  obtain ⟨hstep, r', hr', hf', _⟩ := nested_bind_lit hok hn heLit h
  obtain ⟨_, hraw⟩ := nested_bind_raw hok hn.1 hn.2.1.1 hrb h
  refine ⟨hstep, _, hraw, ?_, fun hbad => ?_⟩
  · rw [RawTermDenotes.functional hraw hr']
    exact hf'
  · rcases rawBad_bindRaw hbad with hbad | ⟨q, hq, hbad⟩
    · exact hnb hbad
    · exact hpqs q hq hbad

private theorem NestedName.not_reserved {ev : env.Environment} {n : U32}
    (h : NestedName ev n) {text : Str} (cell : arenaCell ev.names n.val = some text)
    (res : text ∈ reservedTexts) : False := by
  obtain ⟨_, text', cell', hnt⟩ := h
  have eq : text' = text := Option.some.inj (cell'.symm.trans cell)
  exact (eq ▸ hnt).not_spelling (reserveIsSpelling res)


private theorem auxCtorTermFacts {u : Bool} {gL : LitGate} {Allow : U32 → Prop} {self next : inductive.Nested} {inp out : parse.Input}
    {j aux : U32} {idx : Usize} {cn an : U32} {us params : Slice U32}
    {pqs : List (U32 × RawTerm)} {rows : U32 → Option env.Decl}
    (envOK : EnvOK inp.t inp.env inp.context rows)
    (rowsNL : ∀ n d, rows n = some d → Allow n → ((∃ p ni cs r rf nst' all rs idx, d.kind = .Inductive p ni cs r rf nst' all rs idx) ∨ (∃ j0 dj p ni cs r rf nst' all rs idx, rows j0 = some dj ∧ Allow j0 ∧ dj.kind = .Inductive p ni cs r rf nst' all rs idx ∧ n ∈ cs.val)) → ∀ r, RawTermDenotes (termCell inp.t.scope) d.ty r → ¬ RawBad gL Allow r)
    (hAllowCn : Allow cn)
    (hCtorCn : ∃ j0 dj p ni cs r rf nst' all rs idx, rows j0 = some dj ∧ Allow j0 ∧ dj.kind = .Inductive p ni cs r rf nst' all rs idx ∧ cn ∈ cs.val)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hw : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (restorable : NestedRestoreAtLit inp.t.scope gL self pqs) (hpqs : ∀ q ∈ pqs, ¬ RawBad gL Allow q.2)
    (safe : self.unsafe_ = u)
    (noneLocal : self.local_names = none) (auxNamed : NestedName inp.env aux)
    (tables : NameTablesOK inp.env) (compact : inp.env.compact_name_intern = none)
    (levels : ∀ l ∈ us.val, l.val < arenaLen inp.t.u.levels)
    (scopedArgs : ∀ p ∈ params.val, RawScopedBad inp.t.scope gL Allow p (paramsF pqs))
    (h : inductive.Nested.add_auxiliary_ctor self inp j aux idx cn us params = .ok (.Ok an, next, out)) :
    TermsGrow inp.t out.t ∧
      ∃ (ctor : inductive.Ctor) (m : alloc.vec.Vec (U32 × U32 × U32)),
        next = { self with ctors := next.ctors, ctor_mapping := m } ∧
        next.ctors.val = self.ctors.val ++ [ctor] ∧
        (DeclFacts out.t out.env ctor.d ∧ ctor.fields.val ≤ 2 ^ 32 ∧ ctor.d.unsafe_ = u) ∧
        (∀ r, RawTermDenotes (termCell out.t.scope) ctor.d.ty r → ¬ RawBad gL Allow r) ∧
        ctor.induct = aux ∧ ctor.d.params = self.ps ∧ ctor.d.«partial» = false ∧
        ctor.d.identity = none ∧ NestedName out.env ctor.d.name := by
  obtain ⟨_, names, named, _⟩ := auxCtorNames noneLocal auxNamed tables compact h
  unfold inductive.Nested.add_auxiliary_ctor at h
  obtain ⟨d, read, h⟩ := bind_eq_ok h
  cases d with
  | Err err => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok d =>
    have row := (env_get_rows envOK.table cn d).mp read
    obtain ⟨cd, cloned, h⟩ := bind_eq_ok h
    have same := decl_clone_eq cloned
    subst cd
    iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, self1⟩, fresh, h⟩ := bind_eq_ok h
    obtain ⟨returned, same⟩ := freshLocalNameNone noneLocal fresh
    rw [returned, same] at h
    obtain ⟨choice, selected, h⟩ := bind_eq_ok h
    obtain ⟨⟨o, ev⟩, _, selected⟩ := bind_eq_ok selected
    obtain ⟨r, ho, selected⟩ := bind_eq_ok selected
    cases o with
    | none =>
      change Result.ok (.Err (toStr "constructor is outside inductive namespace")) = Result.ok r at ho
      cases Result.ok_injective ho
      obtain ⟨_, _, selected⟩ := bind_eq_ok selected
      cases Result.ok_injective selected
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | some new =>
      change Result.ok (.Ok new) = Result.ok r at ho
      cases Result.ok_injective ho
      cases Result.ok_injective selected
      obtain ⟨⟨copied, t⟩, copyCall, h⟩ := bind_eq_ok h
      cases copied with
      | Err err => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok ty =>
        obtain ⟨growCopy, copiedScoped⟩ := copyLevelsScopedLit hok hw hi levels
          (RawScopedBad.of_scoped_noBad (RawScoped.of_closed (envOK.tyClosed cn d row) (.refl _)) (rowsNL cn d row hAllowCn (.inr hCtorCn))) copyCall
        obtain ⟨hok1, hw1, hi1, hx1, _⟩ := growCopy hok hw hi
        obtain ⟨⟨prepared, inp1⟩, instantiate, h⟩ := bind_eq_ok h
        cases prepared with
        | Err err => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok applied =>
          obtain ⟨instStep, instScope⟩ := nestedInstantiateScopedLit hok1 copiedScoped
            (fun p mem => (scopedArgs _ mem).mono hx1 (fun _ x => x)) instantiate
          obtain ⟨⟨cty, inp2⟩, bindCall, h⟩ := bind_eq_ok h
          have restore1 := restorable.mono (hx1.trans instStep.grow.2.1)
          obtain ⟨bindStep, closed⟩ := nestedBindBad instStep.grow.1 restore1 hpqs instScope bindCall
          obtain ⟨arity, hArity, h⟩ := bind_eq_ok h
          have arityBound := piArityBound bindStep.grow.1 closed.toLit.toScoped hArity
          have growth := growCopy.trans (instStep.grow.termsGrow.trans bindStep.grow.termsGrow)
          split at h
          · obtain ⟨_, _, h⟩ := bind_eq_ok h
            cases (Prod.mk.inj (Result.ok_injective h)).1
          · rename_i ge
            obtain ⟨ps, psEq, h⟩ := bind_eq_ok h
            rw [vec_clone_ok (fun _ => rfl)] at psEq
            obtain ⟨fields, sub, h⟩ := bind_eq_ok h
            obtain ⟨ctors, push, h⟩ := bind_eq_ok h
            obtain ⟨mapping, _, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            have below : fields.val ≤ 2 ^ 32 := by
              rw [← Result.ok_injective sub]
              change (UScalar.wrapping_sub arity self.np).val ≤ 2 ^ 32
              rw [Leap.Refinement.Models.uscalar_wrapping_sub_val]
              · have := U32.max_eq
                omega
              · exact Nat.le_of_not_gt ge
            have nameIn : an.val < arenaLen out.env.names := by
              obtain ⟨_, text, cell, _⟩ := named
              exact names.tables.1.some_lt cell
            obtain ⟨rCty, hrCty, hfCty, hnlCty⟩ := closed
            refine ⟨growth, _, _, rfl, Layered.Nbe.vec_push push,
              ⟨⟨termClosed_of_scoped ⟨rCty, hrCty, hfCty⟩, ?_, nameIn⟩, below, safe⟩,
              (fun r' hr' => by rw [RawTermDenotes.functional hr' hrCty]; exact hnlCty),
              rfl, (Result.ok_injective psEq).symm, rfl, rfl, named⟩
            exact fun _ cell res => (named.not_reserved cell res).elim

private def NestedIndOK (u : Bool) (gL : LitGate) (Allow : U32 → Prop) (inp : parse.Input) (ind : inductive.Ind) : Prop :=
  DeclFacts inp.t inp.env ind.d ∧ ind.d.unsafe_ = u ∧
    ∀ r, RawTermDenotes (termCell inp.t.scope) ind.d.ty r → ¬ RawBad gL Allow r

private def NestedCtorOK (u : Bool) (gL : LitGate) (Allow : U32 → Prop) (PartC : Prop) (inp : parse.Input) (ctor : inductive.Ctor) : Prop :=
  DeclFacts inp.t inp.env ctor.d ∧ ctor.fields.val ≤ 2 ^ 32 ∧ ctor.d.unsafe_ = u ∧
    (∀ r, RawTermDenotes (termCell inp.t.scope) ctor.d.ty r → ¬ RawBad gL Allow r) ∧
    (PartC → ctor.d.«partial» = false)

private structure NestedPrepared (u : Bool) (gL : LitGate) (Allow : U32 → Prop) (PartC : Prop) (rows : U32 → Option env.Decl)
    (nst : inductive.Nested) (inp : parse.Input) (pqs : List (U32 × RawTerm)) : Prop where
  store : StoreOK inp.t.u.levels inp.t.scope
  level : LevelArenaWF inp.t.u.levels
  inst : InstOK inp.t
  env : EnvOK inp.t inp.env inp.context rows
  rowsNL : ∀ n d, rows n = some d → Allow n → ((∃ p ni cs r rf nst' all rs idx, d.kind = .Inductive p ni cs r rf nst' all rs idx) ∨ (∃ j0 dj p ni cs r rf nst' all rs idx, rows j0 = some dj ∧ Allow j0 ∧ dj.kind = .Inductive p ni cs r rf nst' all rs idx ∧ n ∈ cs.val)) → ∀ r, RawTermDenotes (termCell inp.t.scope) d.ty r → ¬ RawBad gL Allow r
  rowsInd : ∀ n d p ni cs r rf nst' all rs idx, rows n = some d → Allow n →
    d.kind = .Inductive p ni cs r rf nst' all rs idx → (∀ j ∈ all.val, Allow j) ∧ ∀ c ∈ cs.val, Allow c
  freshAllow : ∀ n, rows n = none → Allow n
  tables : NameTablesOK inp.env
  compact : inp.env.compact_name_intern = none
  locals : nst.local_names = none
  safe : nst.unsafe_ = u
  restore : NestedRestoreAtLit inp.t.scope gL nst pqs
  pqsBad : ∀ q ∈ pqs, ¬ RawBad gL Allow q.2
  mapAllow : ∀ p ∈ nst.mapping.val, Allow p.1
  inds : ∀ i ∈ nst.inds.val, NestedIndOK u gL Allow inp i
  ctors : ∀ c ∈ nst.ctors.val, NestedCtorOK u gL Allow PartC inp c
  memo : CopyExprMemoOKLit inp.t.scope gL Allow (paramsF pqs) nst.replaced

private theorem NestedPrepared.advance {u gL Allow PartC rows self inp out pqs}
    (prior : NestedPrepared u gL Allow PartC rows self inp pqs) (frame : NestedInputNames inp out) (grow : TermsGrow inp.t out.t) :
    NestedPrepared u gL Allow PartC rows self out pqs := by
  obtain ⟨hok, hw, hi, hx, hl⟩ := grow prior.store prior.level prior.inst
  refine ⟨hok, hw, hi, frame.envOK (prior.env.grow hx prior.level.mem hw.mem hl), ?_, prior.rowsInd,
    prior.freshAllow, frame.env.tables, frame.env.compact, prior.locals, prior.safe, prior.restore.mono hx,
    prior.pqsBad, prior.mapAllow, ?_, ?_, prior.memo.mono hx⟩
  · intro n d hr hAl hk r' hr'
    obtain ⟨r0, hr0, _⟩ := prior.env.tyClosed n d hr
    rw [RawTermDenotes.functional hr' (hr0.mono hx.cells)]
    exact prior.rowsNL n d hr hAl hk r0 hr0
  · intro i mem
    obtain ⟨facts, safe, hnl⟩ := prior.inds i mem
    obtain ⟨r0, hr0, _⟩ := facts.1
    exact ⟨facts.grow hx prior.tables.1 frame.env.tables.1 frame.env.names, safe, fun r' hr' => by
      rw [RawTermDenotes.functional hr' (hr0.mono hx.cells)]; exact hnl r0 hr0⟩
  · intro c mem
    obtain ⟨facts, bound, safe, hnl, hpart⟩ := prior.ctors c mem
    obtain ⟨r0, hr0, _⟩ := facts.1
    exact ⟨facts.grow hx prior.tables.1 frame.env.tables.1 frame.env.names, bound, safe,
      (fun r' hr' => by rw [RawTermDenotes.functional hr' (hr0.mono hx.cells)]; exact hnl r0 hr0), hpart⟩

private theorem NestedPrepared.withCtor {u gL Allow PartC rows self next inp pqs} {ctor : inductive.Ctor}
    {m : alloc.vec.Vec (U32 × U32 × U32)}
    (prior : NestedPrepared u gL Allow PartC rows self inp pqs)
    (fields : next = { self with ctors := next.ctors, ctor_mapping := m })
    (appended : next.ctors.val = self.ctors.val ++ [ctor])
    (good : NestedCtorOK u gL Allow PartC inp ctor) : NestedPrepared u gL Allow PartC rows next inp pqs := by
  let cs := next.ctors
  have eq : next = { self with ctors := cs, ctor_mapping := m } := fields
  have hc : cs.val = self.ctors.val ++ [ctor] := appended
  rw [eq]
  refine { prior with ctors := ?_ }
  intro c mem
  change c ∈ cs.val at mem
  rw [hc, List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | rfl
  · exact prior.ctors _ mem
  · exact good

private theorem auxCtorLoopPrepared (gL : LitGate) (Allow : U32 → Prop) (PartC : Prop) (us params : Slice U32) (j aux : U32)
    {u : Bool} (rows : U32 → Option env.Decl) (pqs : List (U32 × RawTerm)) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (self : inductive.Nested) (inp : parse.Input) (names : alloc.vec.Vec U32) r,
      inductive.Nested.add_auxiliary_loop us params it self inp j aux names = .ok r →
      ∀ next out more, r = .inl (next, out, more) →
      NestedPrepared u gL Allow PartC rows self inp pqs → NestedName inp.env aux →
      (∀ cn ∈ sliceRest it.iter, Allow cn ∧ ∃ j0 dj p ni cs r rf nst' all rs idx, rows j0 = some dj ∧ Allow j0 ∧ dj.kind = .Inductive p ni cs r rf nst' all rs idx ∧ cn ∈ cs.val) →
      (∀ l ∈ us.val, l.val < arenaLen inp.t.u.levels) →
      (∀ p ∈ params.val, RawScopedBad inp.t.scope gL Allow p (paramsF pqs)) →
      TermsGrow inp.t out.t ∧ NestedInputNames inp out ∧ NestedPrepared u gL Allow PartC rows next out pqs ∧
        next = { self with ctors := next.ctors, ctor_mapping := next.ctor_mapping } ∧
        ∃ cs, next.ctors.val = self.ctors.val ++ cs ∧
          ∀ c ∈ cs, c.induct = aux ∧ c.d.params = self.ps ∧ c.d.«partial» = false ∧
            c.d.identity = none ∧ NestedName out.env c.d.name := by
  partial_induct inductive.Nested.add_auxiliary_loop
  intro loop ih it self inp names r h next out more success prior named csAllow levels scopedArgs
  subst r
  obtain ⟨⟨item, it1⟩, hnext, h⟩ := bind_eq_ok h
  cases item with
  | none =>
    cases Result.ok_injective h
    exact ⟨.refl _, .onlyTerms prior.tables prior.compact rfl, prior, rfl, [], by simp⟩
  | some item =>
    obtain ⟨idx, cn⟩ := item
    have ⟨⟨hAllowCn, hCtorCn⟩, hRestAllow⟩ :
        (Allow cn ∧ ∃ j0 dj p ni cs r rf nst' all rs idx, rows j0 = some dj ∧ Allow j0 ∧ dj.kind = .Inductive p ni cs r rf nst' all rs idx ∧ cn ∈ cs.val) ∧
        ∀ x ∈ sliceRest it1.iter, Allow x ∧ ∃ j0 dj p ni cs r rf nst' all rs idx, rows j0 = some dj ∧ Allow j0 ∧ dj.kind = .Inductive p ni cs r rf nst' all rs idx ∧ x ∈ cs.val := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
      obtain ⟨⟨o, iter1⟩, hiter, hnext⟩ := bind_eq_ok hnext
      cases o with
      | none => cases Result.ok_injective hnext
      | some v =>
        obtain ⟨_, _, hnext⟩ := bind_eq_ok hnext
        obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective hnext)
        cases h2
        have hvc : v = cn := (Prod.mk.inj (Option.some.inj h1)).2
        subst hvc
        obtain ⟨first, rest⟩ := slice_next_rest hiter
        exact ⟨csAllow v (List.mem_of_mem_head? first.symm), fun x hx => csAllow x (sliceRest_tail_mem rest hx)⟩
    obtain ⟨⟨rs, self1, inp1⟩, ctorCall, h⟩ := bind_eq_ok h
    cases rs with
    | Err _ => cases Result.ok_injective h
    | Ok added =>
      obtain ⟨grow, ctor, map, fields, appended, good, goodNL, parent, ps, part, ident, display⟩ :=
        auxCtorTermFacts prior.env prior.rowsNL hAllowCn hCtorCn prior.store
          prior.level prior.inst prior.restore prior.pqsBad prior.safe prior.locals named prior.tables prior.compact
          levels scopedArgs ctorCall
      obtain ⟨inpFields, names1, _, local1⟩ := auxCtorNames prior.locals named prior.tables prior.compact ctorCall
      have frame1 : NestedInputNames inp inp1 := ⟨inpFields, names1⟩
      have prior1 := (prior.advance frame1 grow).withCtor fields appended ⟨good.1, good.2.1, good.2.2, goodNL, fun _ => part⟩
      obtain ⟨_, hw1, _, hx1, hl1⟩ := grow prior.store prior.level prior.inst
      obtain ⟨names1', push, h⟩ := bind_eq_ok h
      obtain ⟨grow2, frame2, prior2, fields2, cs, suffix, ctorInfo⟩ := ih _ _ _ _ _ h _ _ _ rfl prior1 (named.mono frame1.env.names) hRestAllow
        (fun l mem => (levels l mem).trans_le (arenaLen_le_of_extends prior.level.mem hw1.mem hl1))
        (fun p mem => (scopedArgs p mem).mono hx1 (fun _ x => x))
      refine ⟨grow.trans grow2, frame1.trans frame2, prior2, ?_, ctor :: cs, ?_, ?_⟩
      · conv_lhs => rw [fields2, fields]
      · rw [suffix, appended, List.append_assoc, List.singleton_append]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨parent, ps, part, ident, display.mono frame2.env.names⟩
        · have eq : self1.ps = self.ps := by rw [fields]
          rw [← eq]
          exact ctorInfo c hc

private theorem NestedPrepared.withMap {u gL Allow PartC rows self inp pqs} {aux nested : U32}
    {mapping : alloc.vec.Vec (U32 × U32)}
    (prior : NestedPrepared u gL Allow PartC rows self inp pqs)
    (push : alloc.vec.Vec.push self.mapping (aux, nested) = .ok mapping)
    (valid : RawScopedLit inp.t.scope gL nested (paramsF pqs))
    (hAux : Allow aux) :
    NestedPrepared u gL Allow PartC rows { self with mapping } inp pqs := by
  obtain ⟨bounds, opened, tele, hPqsNL, previous⟩ := prior.restore
  refine { prior with restore := ⟨bounds, opened, tele, hPqsNL, ?_⟩, mapAllow := ?_ }
  · intro p mem
    change p ∈ mapping.val at mem
    rw [Layered.Nbe.vec_push push, List.mem_append, List.mem_singleton] at mem
    rcases mem with mem | rfl
    · exact previous _ mem
    · exact valid
  · intro p mem
    change p ∈ mapping.val at mem
    rw [Layered.Nbe.vec_push push, List.mem_append, List.mem_singleton] at mem
    rcases mem with mem | rfl
    · exact prior.mapAllow _ mem
    · exact hAux

private theorem NestedPrepared.withInd {u gL Allow PartC rows self inp pqs} {i : inductive.Ind}
    {inds : alloc.vec.Vec inductive.Ind} {indNames : alloc.vec.Vec U32}
    (prior : NestedPrepared u gL Allow PartC rows self inp pqs)
    (push : alloc.vec.Vec.push self.inds i = .ok inds) (valid : NestedIndOK u gL Allow inp i) :
    NestedPrepared u gL Allow PartC rows { self with inds, ind_names := indNames } inp pqs := by
  refine { prior with inds := ?_ }
  intro i' mem
  change i' ∈ inds.val at mem
  rw [Layered.Nbe.vec_push push, List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | rfl
  · exact prior.inds _ mem
  · exact valid

private def ZeroArgs (t : term.Terms) (xs : List U32) : Prop :=
  ∀ p ∈ xs, ∃ r, RawTermDenotes (termCell t.scope) p r ∧ r.looseBound = 0

private theorem ZeroArgs.mono {t t' : term.Terms} {xs : List U32}
    (h : ZeroArgs t xs) (grow : TermArenasExtend t.scope t'.scope) : ZeroArgs t' xs := by
  intro p hp
  obtain ⟨r, read, zero⟩ := h p hp
  exact ⟨r, read.mono grow.cells, zero⟩

/-- The parameter scan returning false excludes loose indices in every checked argument. -/
theorem checkedZeroArgs {t : term.Terms} {xs : Slice U32} {F : Nat → Prop}
    {it last : core.slice.iter.Iter U32} {test : Bool}
    (store : StoreOK t.u.levels t.scope) (scope : ∀ p ∈ xs.val, RawScoped t.scope p F)
    (start : core.slice.Slice.iter xs = .ok it)
    (run : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      inductive.Nested.replace_uncached.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool
      it t = .ok (test, last)) (no : test ≠ true) :
    ∀ p ∈ xs.val, ∃ r, RawTermDenotes (termCell t.scope) p r ∧ r.looseBound = 0 := by
  rw [Bool.eq_false_of_not_eq_true no] at run
  have every := any_false (Q := fun p => scope_backend.Storage.short_bound_at t.scope p = .ok 0#u16)
    (p0 := t) slice_pops (fun p b t' step => by
      simp only [inductive.Nested.replace_uncached.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut,
        term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at step
      obtain ⟨sb, read, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      refine ⟨rfl, fun hn => ?_⟩
      have le := of_decide_eq_false hn
      have eq : sb = 0#u16 := by scalar_tac
      exact eq ▸ read) _ _ _ run rfl
  unfold core.slice.Slice.iter at start
  cases Result.ok_injective start
  intro p hp
  obtain ⟨r, read, _⟩ := scope p hp
  have zero := every p (by simpa [sliceRest] using hp)
  exact ⟨r, read, (short_bound_at_loose store.terms zero read (by decide)).symm⟩

private def SavedSpine (t : term.Terms) (v : U32) : Prop :=
  ∃ (n : U32) (us : List U32) (args : List RawTerm),
    RawTermDenotes (termCell t.scope) v (args.foldl .app (.const n us)) ∧ ∀ a ∈ args, a.looseBound = 0

private theorem savedSpineOfApps {t t1 t2 : term.Terms} {n f v : U32} {us args : Slice U32}
    (store : StoreOK t.u.levels t.scope) (head : term.Terms.constant t n us = .ok (f, t1))
    (apps : term.Terms.apps t1 f args = .ok (v, t2)) (zero : ZeroArgs t args.val) :
    SavedSpine t2 v := by
  obtain ⟨hok, ext, _, read⟩ := constant_store_ok store head
  obtain ⟨rs, pairs, bounds⟩ := forall₂_choose (zero.mono (t' := t1) ext)
  exact ⟨n, us.val, rs, (apps_store_ok hok read pairs apps).2.2.2, bounds⟩

private def savedContext (a : inductive.Nested) :=
  (a.ps, a.np, a.levels, a.params, a.locals)

private inductive ReplaceSteps (rows : U32 → Option env.Decl) :
    inductive.Nested → parse.Input → inductive.Nested → parse.Input → Prop where
  | keep {a b : inductive.Nested} {s t : parse.Input}
      (arena : TermArenasExtend s.t.scope t.t.scope) (names : ArenaExtends s.env.names t.env.names)
      (inds : b.inds = a.inds) (ctors : b.ctors = a.ctors) (mapping : b.mapping = a.mapping)
      (ps : savedContext b = savedContext a) : ReplaceSteps rows a s b t
  | add {a b : inductive.Nested} {s t : parse.Input}
      (arena : TermArenasExtend s.t.scope t.t.scope) (names : ArenaExtends s.env.names t.env.names)
      (i : inductive.Ind) (v : U32) (cs : List inductive.Ctor)
      (inds : b.inds.val = a.inds.val ++ [i]) (ctors : b.ctors.val = a.ctors.val ++ cs)
      (mapping : b.mapping.val = a.mapping.val ++ [(i.d.name, v)]) (ps : savedContext b = savedContext a)
      (spine : SavedSpine t.t v) (fresh : ∀ j ∈ a.inds.val, j.d.name ≠ i.d.name)
      (absent : rows i.d.name = none) (display : NestedName t.env i.d.name)
      (params : i.d.params = a.ps) (part : i.d.«partial» = false)
      (suffix : ∀ c ∈ cs, c.induct = i.d.name ∧ c.d.params = a.ps ∧ c.d.«partial» = false ∧
        c.d.identity = none ∧ NestedName t.env c.d.name) : ReplaceSteps rows a s b t
  | trans {a b c s t u} (first : ReplaceSteps rows a s b t) (last : ReplaceSteps rows b t c u) :
      ReplaceSteps rows a s c u

private theorem ReplaceSteps.refl {rows a s} : ReplaceSteps rows a s a s :=
  .keep (.refl _) (.refl _) rfl rfl rfl rfl

private theorem SavedSpine.mono {t t' : term.Terms} {v : U32}
    (h : SavedSpine t v) (grow : TermArenasExtend t.scope t'.scope) : SavedSpine t' v := by
  obtain ⟨n, us, args, read, bound⟩ := h
  exact ⟨n, us, args, read.mono grow.cells, bound⟩


private theorem addAuxPrepared {u gL Allow PartC} {self next : inductive.Nested} {inp out : parse.Input} {j aux : U32}
    {us params : Slice U32} {rows : U32 → Option env.Decl} {pqs : List (U32 × RawTerm)}
    (prior : NestedPrepared u gL Allow PartC rows self inp pqs) (hAllowJ : Allow j)
    (levels : ∀ l ∈ us.val, l.val < arenaLen inp.t.u.levels)
    (scopedArgs : ∀ p ∈ params.val, RawScopedBad inp.t.scope gL Allow p (paramsF pqs))
    (h : inductive.Nested.add_auxiliary self inp j us params = .ok (.Ok aux, next, out)) :
    TermsGrow inp.t out.t ∧ NestedInputNames inp out ∧
      NestedPrepared u gL Allow PartC rows next out pqs ∧ self.ctors.val <+: next.ctors.val ∧ Allow aux ∧
      (ZeroArgs inp.t params.val → ReplaceSteps rows self inp next out ∧
        ∃ v, (aux, v) ∈ next.mapping.val) := by
  unfold inductive.Nested.add_auxiliary at h
  obtain ⟨entry, hget, h⟩ := bind_eq_ok h
  cases entry with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok d =>
    have row := (env_get_rows prior.env.table j d).mp hget
    obtain ⟨copy, cloned, h⟩ := bind_eq_ok h
    have same := decl_clone_eq cloned
    subst copy
    split at h
    · rename_i p ni cs r rf nst' all rs idx hkind
      have hCsAllow : ∀ cn ∈ cs.val, Allow cn := (prior.rowsInd j d p ni cs r rf nst' all rs idx row hAllowJ hkind).2
      obtain ⟨⟨r, self1, inp1⟩, named, h⟩ := bind_eq_ok h
      cases r with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok n =>
        obtain ⟨fields1, names1, auxNamed, local1, absent⟩ := auxNameFresh prior.locals prior.tables prior.compact named
        have hAllowN : Allow n := prior.freshAllow n (absent rows (prior.env.table.kept names1.declarations))
        obtain ⟨selfFields, fresh⟩ := auxiliary_name_mapping prior.locals named
        have pass1 : NestedInputNames inp inp1 := ⟨by rw [fields1], names1⟩
        have eqT : inp1.t = inp.t := by rw [fields1]
        have grow1 : TermsGrow inp.t inp1.t := by rw [eqT]; exact .refl _
        have prior1 : NestedPrepared u gL Allow PartC rows self1 inp1 pqs := by
          rw [selfFields]
          have next := prior.advance pass1 grow1
          exact ⟨next.store, next.level, next.inst, next.env, next.rowsNL, next.rowsInd, next.freshAllow,
            next.tables, next.compact, next.locals, next.safe, next.restore, next.pqsBad, next.mapAllow,
            next.inds, next.ctors, next.memo⟩
        obtain ⟨⟨head, tHead⟩, const, h⟩ := bind_eq_ok h
        obtain ⟨growHead, rawHead⟩ := constantScopedLit (F := paramsF pqs) prior1.store hAllowJ const
        obtain ⟨⟨nested, t1⟩, apps, h⟩ := bind_eq_ok h
        obtain ⟨growApp, rawApp⟩ := appsScopedLit growHead.1 rawHead
          (fun p mem => (scopedArgs p mem).mono (by rw [← eqT]; exact growHead.2.1) (fun _ x => x)) apps
        obtain ⟨mapping, push, h⟩ := bind_eq_ok h
        have priorApp0 := prior1.advance (NestedInputNames.onlyTerms (b := { inp1 with t := t1 })
          prior1.tables prior1.compact rfl) ((growHead.trans growApp).termsGrow)
        have priorApp := priorApp0.withMap push rawApp.toLit hAllowN
        have level1 : t1.u = inp.t.u := (ScopeOnly.u (growHead.trans growApp).2.2).trans (congrArg term.Terms.u eqT)
        have hx01 : TermArenasExtend inp.t.scope t1.scope := by rw [← eqT]; exact (growHead.trans growApp).2.1
        have oldScoped : RawScopedBad t1.scope gL Allow d.ty (paramsF pqs) :=
          RawScopedBad.of_scoped_noBad (RawScoped.of_closed (prior.env.tyClosed j d row) hx01)
            (fun r' hr' => by
              obtain ⟨r0, hr0, _⟩ := prior.env.tyClosed j d row
              rw [RawTermDenotes.functional hr' (hr0.mono hx01.cells)]
              exact prior.rowsNL j d row hAllowJ (.inl ⟨p, ni, cs, r, rf, nst', all, rs, idx, hkind⟩) r0 hr0)
        obtain ⟨⟨copied, t2⟩, copyCall, h⟩ := bind_eq_ok h
        cases copied with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok applied =>
          obtain ⟨growCopy, copiedScope⟩ := copyLevelsScopedLit priorApp.store priorApp.level priorApp.inst
            (by rwa [level1]) oldScoped copyCall
          obtain ⟨hok2, hw2, _, hx2, hl2⟩ := growCopy priorApp.store priorApp.level priorApp.inst
          have terms1 : TermsGrow inp.t t1 := grow1.trans ((growHead.trans growApp).termsGrow)
          obtain ⟨_, _, _, hx1, _⟩ := terms1 prior.store prior.level prior.inst
          obtain ⟨⟨prepared, inp2⟩, instantiate, h⟩ := bind_eq_ok h
          cases prepared with
          | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
          | Ok prepared =>
            obtain ⟨instStep, instScope⟩ := nestedInstantiateScopedLit hok2 copiedScope
              (fun p mem => (scopedArgs p mem).mono (hx1.trans hx2) (fun _ x => x)) instantiate
            obtain ⟨⟨ty, inp3⟩, binder, h⟩ := bind_eq_ok h
            have restore1 := priorApp.restore.mono (hx2.trans instStep.grow.2.1)
            obtain ⟨bindStep, closed⟩ := nestedBindBad instStep.grow.1 restore1 priorApp.pqsBad instScope binder
            have fields3 : inp3 = { inp1 with t := inp3.t } := by rw [bindStep.1, instStep.1]
            have pass3 := NestedInputNames.onlyTerms prior1.tables prior1.compact fields3
            have grow3 := growCopy.trans (instStep.grow.termsGrow.trans bindStep.grow.termsGrow)
            have prior3 := priorApp.advance
              (NestedInputNames.onlyTerms (a := { inp1 with t := t1 }) priorApp.tables priorApp.compact (by rw [fields3]))
              grow3
            have allTerms := terms1.trans grow3
            obtain ⟨_, hw3, _, hx3, hl3⟩ := allTerms prior.store prior.level prior.inst
            obtain ⟨it0, hit0, h⟩ := bind_eq_ok h
            obtain ⟨itE, hitE, h⟩ := bind_eq_ok h
            have hItAllow : ∀ cn ∈ sliceRest itE.iter,
                Allow cn ∧ ∃ j0 dj p ni cs r rf nst' all rs idx, rows j0 = some dj ∧ Allow j0 ∧ dj.kind = .Inductive p ni cs r rf nst' all rs idx ∧ cn ∈ cs.val := by
              unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hitE
              cases Result.ok_injective hitE
              unfold core.slice.Slice.iter at hit0
              cases Result.ok_injective hit0
              intro cn hcn
              have hcn' : cn ∈ cs.val := by simpa [sliceRest, vec_deref_val] using hcn
              exact ⟨hCsAllow cn hcn', j, d, p, ni, cs, r, rf, nst', all, rs, idx, row, hAllowJ, hkind, hcn'⟩
            obtain ⟨result, auxCtors, h⟩ := bind_eq_ok h
            cases result with
            | inr err =>
              obtain ⟨error, equal⟩ := auxCtorLoopError _ _ _ _ _ _ _ _ _ auxCtors _ rfl
              cases Result.ok_injective h
              cases equal
            | inl built =>
              obtain ⟨self2, inp4, auxctors⟩ := built
              have evEq : inp3.env = inp1.env := by rw [fields3]
              obtain ⟨grow4, pass4, prior4, stateEq, cs, added, ctorInfo⟩ :=
                auxCtorLoopPrepared gL Allow PartC us params j n rows pqs _ _ _ _ _ auxCtors _ _ _ rfl prior3
                  (evEq.symm ▸ auxNamed) hItAllow
                  (fun l mem => (levels l mem).trans_le (arenaLen_le_of_extends prior.level.mem hw3.mem hl3))
                  (fun p mem => (scopedArgs p mem).mono hx3 (fun _ x => x))
              obtain ⟨indNames, _, h⟩ := bind_eq_ok h
              obtain ⟨ps, psEq, h⟩ := bind_eq_ok h
              rw [vec_clone_ok (fun _ => rfl)] at psEq
              obtain ⟨inds, pushed, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              have namesExtend : ArenaExtends inp1.env.names out.env.names := by rw [← evEq]; exact pass4.env.names
              have auxNamedOut := auxNamed.mono namesExtend
              have ⟨_, text, cell, _⟩ := auxNamedOut
              have safe2 : self2.unsafe_ = u := prior4.safe
              obtain ⟨rTy, hrTy, hfTy, hnlTy⟩ := closed
              have hx4 := (grow4 prior3.store prior3.level prior3.inst).2.2.2.1
              have typed : TermClosed out.t ty := termClosed_mono (termClosed_of_scoped ⟨rTy, hrTy, hfTy⟩) hx4
              refine ⟨allTerms.trans grow4, (pass1.trans pass3).trans pass4, prior4.withInd pushed ?_,
                by
                  have oldCtors := congrArg inductive.Nested.ctors selfFields
                  change self1.ctors = self.ctors at oldCtors
                  rw [oldCtors] at added
                  exact ⟨cs, added.symm⟩, hAllowN, ?_⟩
              · exact ⟨⟨typed, fun _ cell' res => (auxNamedOut.not_reserved cell' res).elim, prior4.tables.1.some_lt cell⟩,
                  safe2, fun r' hr' => by rw [RawTermDenotes.functional hr' (hrTy.mono hx4.cells)]; exact hnlTy⟩
              · intro zero
                have tail := (grow3.trans grow4 priorApp.store priorApp.level priorApp.inst).2.2.2.1
                have spine := savedSpineOfApps prior1.store const apps (eqT.symm ▸ zero)
                have eq : self2.ps = self.ps := by rw [stateEq, selfFields]
                have oldInds : self2.inds = self.inds := by rw [stateEq, selfFields]
                have oldCtors : self1.ctors = self.ctors := by rw [selfFields]
                have oldMap : self1.mapping = self.mapping := by rw [selfFields]
                have inc := Layered.Nbe.vec_push pushed
                rw [oldInds] at inc
                have mapEq : self2.mapping.val = self.mapping.val ++ [(aux, nested)] := by
                  have m := Layered.Nbe.vec_push push
                  rw [oldMap] at m
                  rw [stateEq]
                  exact m
                refine ⟨?_, nested, ?_⟩
                swap
                · change (aux, nested) ∈ self2.mapping.val
                  rw [mapEq]
                  exact List.mem_append_right _ List.mem_cons_self
                refine ReplaceSteps.add ((allTerms.trans grow4 prior.store prior.level prior.inst).2.2.2.1)
                  ((pass1.trans pass3).trans pass4).env.names _ nested cs inc ?_ ?_ (by change savedContext self2 = _; rw [stateEq, selfFields]; rfl)
                  (spine.mono tail) fresh (absent rows (prior.env.table.kept names1.declarations))
                  auxNamedOut ((Result.ok_injective psEq).symm.trans eq) rfl ?_
                · rwa [oldCtors] at added
                · exact mapEq
                · have ps1 : self1.ps = self.ps := by rw [selfFields]
                  rw [← ps1]
                  exact ctorInfo
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1


private theorem nestedHitScopedLit {gL : LitGate} {Allow : U32 → Prop} {T : Type}
    {check : core.ops.function.FnOnce T (Slice U32) Bool}
    {t : term.Terms} {ev : env.Environment} {e f n : U32}
    {d : alloc.sync.Arc env.Decl} {empty : Bool} {np : Usize} {args : small_args.Arguments}
    {skip : Slice U32} {mentions : T} {F : Nat → Prop}
    (hwf : TermStoreWF t.scope)
    (source : RawScopedBad t.scope gL Allow e F)
    (h : inductive.nested_container_hit check t ev e skip mentions = .ok (some (f, n, empty, d, np, args))) :
    RawScopedBad t.scope gL Allow f F ∧ scope_backend.Storage.view_node t.scope f = .ok (.Const n empty) ∧
      lookupDeclInMap ev.decls n = .ok (some (alloc.sync.Arc.deref d)) ∧
      ArgsOK args ∧ (∀ p ∈ argsVal args, RawScopedBad t.scope gL Allow p F) := by
  unfold inductive.nested_container_hit at h
  obtain ⟨⟨head, foundArgs⟩, spine, h⟩ := bind_eq_ok h
  obtain ⟨store, deref, h⟩ := bind_eq_ok h
  change Result.ok t.scope = Result.ok store at deref
  cases Result.ok_injective deref
  obtain ⟨view, read, h⟩ := bind_eq_ok h
  cases view with
  | Const c emp =>
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h
    · obtain ⟨m, hm, h⟩ := bind_eq_ok h
      change Result.ok ev.decls = Result.ok m at hm
      cases Result.ok_injective hm
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      cases o with
      | none => cases Result.ok_injective h
      | some val =>
        unwind h
        all_goals cases Result.ok_injective h
        obtain ⟨raw, readTerm, free, hnl⟩ := source
        obtain ⟨argsOK, readHead, readArgs⟩ := terms_spine_spec hwf.packed hwf.extra readTerm spine
        refine ⟨⟨_, readHead, fun j occ => free j (freeIn_spine_head occ), fun hl => hnl (rawBad_spine_head hl)⟩,
          read, ho, argsOK, ?_⟩
        intro p mem
        obtain ⟨r, mr, hr⟩ := List.Forall₂.mem_right readArgs.flip p mem
        exact ⟨r, hr, fun j occ => free j (freeIn_spine_arg mr occ), fun hl => hnl (rawBad_spine_arg mr hl)⟩
  | _ => cases Result.ok_injective h

private theorem NestedRestoreAtLit.paramsScoped {gL : LitGate} {Allow : U32 → Prop} {nodes : scope_backend.Storage}
    {self : inductive.Nested} {pqs : List (U32 × RawTerm)} (restore : NestedRestoreAtLit nodes gL self pqs) :
    ∀ p ∈ self.params.val, RawScopedBad nodes gL Allow p (paramsF pqs) := by
  intro p mem
  obtain ⟨q, hq, _, _, cell, _, _⟩ := List.Forall₂.mem_right restore.2.1.1.flip p mem
  exact ⟨.free q.1, .free cell, fun j occ => .inr ⟨q, hq, congrArg UScalar.val occ⟩, fun hl => hl⟩

private theorem nestedHitScoped {T : Type} {check : core.ops.function.FnOnce T (Slice U32) Bool}
    {t : term.Terms} {ev : env.Environment} {e f n : U32}
    {d : alloc.sync.Arc env.Decl} {empty : Bool} {np : Usize} {args : small_args.Arguments}
    {skip : Slice U32} {mentions : T} {F : Nat → Prop}
    (hwf : TermStoreWF t.scope)
    (source : RawScoped t.scope e F)
    (h : inductive.nested_container_hit check t ev e skip mentions = .ok (some (f, n, empty, d, np, args))) :
    RawScoped t.scope f F ∧ scope_backend.Storage.view_node t.scope f = .ok (.Const n empty) ∧
      ArgsOK args ∧ (∀ p ∈ argsVal args, RawScoped t.scope p F) :=
  let ⟨hf, hr, _, ha, hargs⟩ := nestedHitScopedLit (gL := ⟨false, false⟩) (Allow := fun _ => True)
    hwf (RawScopedBad.of_off source) h
  ⟨hf.toLit.toScoped, hr, ha, fun p hp => (hargs p hp).toLit.toScoped⟩

private theorem NestedRestoreAt.paramsScoped {nodes : scope_backend.Storage} {self : inductive.Nested}
    {pqs : List (U32 × RawTerm)} (restore : NestedRestoreAt nodes self pqs) :
    ∀ p ∈ self.params.val, RawScoped nodes p (paramsF pqs) :=
  fun p hp => (NestedRestoreAtLit.paramsScoped (Allow := fun _ => True) restore.toLitOff p hp).toLit.toScoped

private theorem NestedPrepared.withMemo {u gL Allow PartC rows self inp pqs} {k v : U32} {memo : CopyExprMemo} {old}
    (prior : NestedPrepared u gL Allow PartC rows self inp pqs) (value : RawScopedBad inp.t.scope gL Allow v (paramsF pqs))
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher self.replaced k v = .ok (old, memo)) :
    NestedPrepared u gL Allow PartC rows { self with replaced := memo } inp pqs :=
  { prior with memo := prior.memo.insert value h }


private theorem NestedPrepared.terms {u gL Allow PartC rows self inp pqs} {t : term.Terms}
    (prior : NestedPrepared u gL Allow PartC rows self inp pqs) (grow : TermsGrow inp.t t) :
    NestedPrepared u gL Allow PartC rows self { inp with t } pqs :=
  prior.advance (.onlyTerms prior.tables prior.compact rfl) grow

private theorem auxTermsApplied {u gL Allow PartC rows self inp pqs} {arg : small_args.Arguments} {np : Usize}
    {aux termId : U32} {final : term.Terms}
    (prior : NestedPrepared u gL Allow PartC rows self inp pqs) (hAux : Allow aux) (argsOK : ArgsOK arg)
    (allArgs : ∀ a ∈ argsVal arg, RawScopedBad inp.t.scope gL Allow a (paramsF pqs))
    (h : (do
      let (head, t1) ← term.Terms.constant inp.t aux (alloc.vec.Vec.deref self.levels)
      let (applied, t2) ← term.Terms.apps t1 head (alloc.vec.Vec.deref self.params)
      let view ← small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref arg
      let suffix ← core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U32) view { start := np }
      term.Terms.apps t2 applied suffix) = .ok (termId, final)) :
    TermsGrow inp.t final ∧ RawScopedBad final.scope gL Allow termId (paramsF pqs) := by
  obtain ⟨⟨head, t1⟩, constant, h⟩ := bind_eq_ok h
  obtain ⟨grow1, headScoped⟩ := constantScopedLit prior.store hAux constant
  obtain ⟨⟨applied, t2⟩, apps, h⟩ := bind_eq_ok h
  obtain ⟨grow2, appliedScoped⟩ := appsScopedLit grow1.1 headScoped
    (by simpa only [vec_deref_val] using
      (fun p mem => (prior.restore.paramsScoped p mem).mono grow1.2.1 (fun _ x => x))) apps
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨suffix, hs, h⟩ := bind_eq_ok h
  have grow := grow1.trans grow2
  obtain ⟨grow3, hraw⟩ := appsScopedLit grow2.1 appliedScoped
    (fun p mem => (allArgs p (by rw [← args_deref argsOK hv]; exact slice_index_from_mem hs p mem)).mono
      grow.2.1 (fun _ x => x)) h
  exact ⟨(grow.trans grow3).termsGrow, hraw⟩

/-- The universe arguments of a container head are handles in the term store. -/
theorem nestedLevelsBound {t : term.Terms} {head n : U32} {empty : Bool}
    {us : smallvec.SmallVec (Array U32 4#usize) U32}
    (hok : StoreOK t.u.levels t.scope)
    (hv : scope_backend.Storage.view_node t.scope head = .ok (.Const n empty))
    (hargs : (if empty then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32) else
      scope_backend.Storage.const_universe_args t.scope head) = .ok us) :
    ∀ l ∈ us.data.val, l.val < arenaLen t.u.levels := by
  cases empty
  · simp only [Bool.false_eq_true, ↓reduceIte] at hargs
    have read := hv
    unfold scope_backend.Storage.view_node at read
    simp only [lift, bind_ok] at read
    obtain ⟨_, hp, _⟩ := bind_eq_ok read
    have packed := hok.terms.store.packed.arenaCell_of_packed_uncached hp
    rw [cast_usize_val] at packed
    obtain ⟨raw, hraw⟩ := hok.terms.decodes head (hok.terms.store.packed.some_lt packed)
    obtain ⟨node, cell⟩ := rawTermDenotes_cell hraw
    obtain ⟨p, ls, native, hpc, hcl, hus, rfl, _⟩ := view_node_cell hok.terms.store.packed hok.terms.store.extra hv cell
    unfold scope_backend.Storage.const_universe_args at hargs
    simp only [lift, bind_ok] at hargs
    obtain ⟨p', hp', hargs⟩ := bind_eq_ok hargs
    have packed' := hok.terms.store.packed.arenaCell_of_packed_uncached hp'
    rw [cast_usize_val, hpc] at packed'
    cases Option.some.inj packed'
    have argsVal := const_universe_args_spec hok.terms.store.level_args hok.terms.store.levelArgsBound hcl hargs
    rw [argsVal, ← universeArgsOfList_toList hus]
    exact hok.terms.levelsIn _ _ cell
  · simp only [↓reduceIte] at hargs
    rw [smallvec_new_val hargs]
    simp


private theorem ReplaceSteps.mappingPrefix {rows a s b t} (h : ReplaceSteps rows a s b t) :
    a.mapping.val <+: b.mapping.val := by
  induction h with
  | keep _ _ _ _ eq => rw [eq]
  | add _ _ _ _ _ _ _ eq => exact ⟨_, eq.symm⟩
  | trans _ _ l r => exact l.trans r

private def HasHead (t : term.Terms) (e n : U32) : Prop :=
  ∃ r, RawTermDenotes (termCell t.scope) e r ∧ ConstIn n r

private theorem HasHead.apps {t t' : term.Terms} {e n f : U32} {args : Slice U32} {F : Nat → Prop}
    (h : HasHead t f n) (store : StoreOK t.u.levels t.scope)
    (scope : ∀ a ∈ args.val, RawScoped t.scope a F) (run : term.Terms.apps t f args = .ok (e, t')) :
    HasHead t' e n := by
  obtain ⟨r, read, hit⟩ := h
  obtain ⟨rs, pairs, _⟩ := forall₂_choose scope
  exact ⟨_, (apps_store_ok store read pairs run).2.2.2, constIn_foldl_app.mpr (.inl hit)⟩

private theorem HasHead.mono {t t' : term.Terms} {e n : U32} (h : HasHead t e n)
    (ext : TermArenasExtend t.scope t'.scope) : HasHead t' e n := by
  obtain ⟨r, read, hit⟩ := h
  exact ⟨r, read.mono ext.cells, hit⟩

private theorem HasHead.raw {t : term.Terms} {e n : U32} {r : RawTerm} (h : HasHead t e n)
    (read : RawTermDenotes (termCell t.scope) e r) : ConstIn n r := by
  obtain ⟨_, other, hit⟩ := h
  exact other.functional read ▸ hit

private def MappedHead (b : inductive.Nested) (t : term.Terms) (e : U32) : Prop :=
  ∃ p ∈ b.mapping.val, HasHead t e p.1


private theorem replaceUncachedLoopPrepared (gL : LitGate) (Allow : U32 → Prop) (PartC : Prop) (e f n : U32) (empty : Bool) (np : Usize)
    (f1 n1 : U32) (empty1 : Bool) (np1 : Usize) (args : small_args.Arguments) (d : alloc.sync.Arc env.Decl)
    (all : alloc.vec.Vec U32) (i : U32) (v : alloc.vec.Vec U32) (i1 : U32) (i2 i3 : Usize) (v1 : alloc.vec.Vec U32)
    (b b1 : Bool) (i4 : Usize) (i5 i6 : U32) (b2 b3 : Bool) (o : Option (alloc.sync.Arc env.Identity))
    (us : smallvec.SmallVec (Array U32 4#usize) U32) (nested : U32) {u : Bool} (rows : U32 → Option env.Decl) (pqs : List (U32 × RawTerm))
    (hAllAllow : ∀ j ∈ all.val, Allow j) :
    ∀ (self : inductive.Nested) (input : parse.Input) (result : Option U32) («at» : Usize) (out : NestedReplaceResult),
      inductive.Nested.replace_uncached_loop self input e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
        b b1 i4 i5 i6 b2 b3 o us nested result «at» = .ok out →
      ∀ value, out.1 = .Ok value →
      NestedPrepared u gL Allow PartC rows self input pqs →
      ArgsOK args → (∀ p ∈ argsVal args, RawScopedBad input.t.scope gL Allow p (paramsF pqs)) →
      (∀ l ∈ us.data.val, l.val < arenaLen input.t.u.levels) →
      (∀ r, result = some r → RawScopedBad input.t.scope gL Allow r (paramsF pqs)) →
      TermsGrow input.t out.2.2.t ∧ NestedInputNames input out.2.2 ∧
      NestedPrepared u gL Allow PartC rows out.2.1 out.2.2 pqs ∧ RawScopedBad out.2.2.t.scope gL Allow value (paramsF pqs) ∧
      (ZeroArgs input.t ((argsVal args).take np1.val) → ReplaceSteps rows self input out.2.1 out.2.2 ∧
        (MappedHead out.2.1 out.2.2.t value ∨ result = some value)) := by
  partial_induct inductive.Nested.replace_uncached_loop
  intro loop ih self inp current atIndex out run value success ready argOK scopedArgs lvlBound currentValid
  dsimp only at run
  obtain ⟨step, branch, run⟩ := bind_eq_ok run
  split at branch
  · obtain ⟨j, hj, branch⟩ := bind_eq_ok branch
    have hAllowJ : Allow j :=
      hAllAllow j (List.mem_of_getElem? (Layered.Nbe.vec_index (by rwa [alloc.vec.Vec.index_slice_index] at hj)))
    obtain ⟨levels, readLv, branch⟩ := bind_eq_ok branch
    obtain ⟨view, readArgs, branch⟩ := bind_eq_ok branch
    obtain ⟨params, front, branch⟩ := bind_eq_ok branch
    have paramScope : ∀ p ∈ params.val, RawScopedBad inp.t.scope gL Allow p (paramsF pqs) :=
      fun p mem => scopedArgs p (by rw [← args_deref argOK readArgs]; exact slice_index_to_mem front p mem)
    have lvOK : ∀ l ∈ levels.val, l.val < arenaLen inp.t.u.levels := by
      rwa [smallvec_deref_val readLv]
    obtain ⟨⟨r, self1, inp1⟩, auxCall, branch⟩ := bind_eq_ok branch
    cases r with
    | Err code =>
      cases Result.ok_injective branch
      cases Result.ok_injective run
      cases success
    | Ok aux =>
      obtain ⟨grow1, frame1, ready1, _, hAllowAux, record⟩ := addAuxPrepared ready hAllowJ lvOK paramScope auxCall
      obtain ⟨hok1, hw1, hi1, hx1, hl1⟩ := grow1 ready.store ready.level ready.inst
      obtain ⟨⟨self2, inp2, result2⟩, select, branch⟩ := bind_eq_ok branch
      have ⟨fields2, selfEq, grow2, resultScoped, selected⟩ :
          inp2 = { inp1 with t := inp2.t } ∧ self2 = self1 ∧ TermsGrow inp1.t inp2.t ∧
          (∀ v, result2 = some v → RawScopedBad inp2.t.scope gL Allow v (paramsF pqs)) ∧
          ∀ v, result2 = some v → HasHead inp2.t v aux ∨ current = some v := by
        split at select
        · obtain ⟨⟨head, t1⟩, constant, select⟩ := bind_eq_ok select
          obtain ⟨scope1, scopedHead⟩ := constantScopedLit (F := paramsF pqs) hok1 hAllowAux constant
          obtain ⟨⟨applied, t2⟩, firstApps, select⟩ := bind_eq_ok select
          have ps : ∀ p ∈ self1.params.deref.val, RawScopedBad t1.scope gL Allow p (paramsF pqs) := by
            intro p mem
            rw [vec_deref_val] at mem
            exact (ready1.restore.paramsScoped p mem).mono scope1.2.1 (fun _ x => x)
          obtain ⟨scope2, scopedApps⟩ := appsScopedLit scope1.1 scopedHead ps firstApps
          obtain ⟨view, read, select⟩ := bind_eq_ok select
          obtain ⟨rest, suffix, select⟩ := bind_eq_ok select
          obtain ⟨⟨r, final⟩, lastApps, select⟩ := bind_eq_ok select
          have both := scope1.trans scope2
          have rs : ∀ p ∈ rest.val, RawScopedBad t2.scope gL Allow p (paramsF pqs) :=
            fun p mem => (scopedArgs p (by rw [← args_deref argOK read]; exact slice_index_from_mem suffix p mem)).mono
              (hx1.trans both.2.1) (fun _ x => x)
          obtain ⟨scope3, lastScoped⟩ := appsScopedLit scope2.1 scopedApps rs lastApps
          have hd : HasHead t1 head aux := ⟨_, (constant_store_ok hok1 constant).2.2.2, rfl⟩
          have hit := (hd.apps scope1.1 (fun p hp => (ps p hp).toLit.toScoped) firstApps).apps scope2.1 (fun p hp => (rs p hp).toLit.toScoped) lastApps
          cases Result.ok_injective select
          exact ⟨rfl, rfl, (both.trans scope3).termsGrow, (fun v h => Option.some.inj h ▸ lastScoped),
            fun v h => .inl (Option.some.inj h ▸ hit)⟩
        · cases Result.ok_injective select
          exact ⟨rfl, rfl, .refl _, (fun v h => (currentValid v h).mono hx1 (fun _ x => x)), fun _ h => .inr h⟩
      simp only [lift, bind_ok] at branch
      cases Result.ok_injective branch
      have frame2 := NestedInputNames.onlyTerms ready1.tables ready1.compact fields2
      have ready2 := ready1.advance frame2 grow2
      have both := grow1.trans grow2
      obtain ⟨_, hw2, _, hx2, hl2⟩ := both ready.store ready.level ready.inst
      obtain ⟨grow3, frame3, ready3, result3, steps⟩ := ih _ _ _ _ _ run _ success (selfEq.symm ▸ ready2)
        argOK (fun p mem => (scopedArgs _ mem).mono hx2 (fun _ x => x))
        (fun l mem => (lvlBound l mem).trans_le (arenaLen_le_of_extends ready.level.mem hw2.mem hl2)) resultScoped
      refine ⟨both.trans grow3, (frame1.trans frame2).trans frame3, ready3, result3, ?_⟩
      intro zero
      obtain ⟨pre, saved, mem⟩ := record (by rw [(slice_range_to_val front).1, args_deref argOK readArgs]; exact zero)
      subst self2
      have mid : ReplaceSteps rows self1 inp1 self1 inp2 :=
        .keep (grow2 hok1 hw1 hi1).2.2.2.1 frame2.env.names rfl rfl rfl rfl
      obtain ⟨tail, hit⟩ := steps (zero.mono hx2)
      refine ⟨(pre.trans mid).trans tail, ?_⟩
      rcases hit with hit | eq
      · exact .inl hit
      · rcases selected _ eq with head | old
        · exact .inl ⟨_, tail.mappingPrefix.subset mem, head.mono (grow3 ready2.store ready2.level ready2.inst).2.2.2.1⟩
        · exact .inr old
  · obtain ⟨r, choose, branch⟩ := bind_eq_ok branch
    cases Result.ok_injective branch
    cases Result.ok_injective run
    unfold core.option.Option.ok_or_else at choose
    cases current with
    | none =>
      obtain ⟨_, _, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      cases success
    | some prev =>
      cases Result.ok_injective choose
      cases core.result.Result.Ok.inj success
      exact ⟨.refl _, .onlyTerms ready.tables ready.compact rfl, ready, currentValid _ rfl, fun _ => ⟨.refl, .inr rfl⟩⟩


private structure ReplacePost (u : Bool) (gL : LitGate) (Allow : U32 → Prop) (PartC : Prop) (rows : U32 → Option env.Decl)
    (pqs : List (U32 × RawTerm)) (inp out : parse.Input) (start nst : inductive.Nested) (value : U32) : Prop where
  growth : TermsGrow inp.t out.t
  names : NestedInputNames inp out
  state : NestedPrepared u gL Allow PartC rows nst out pqs
  result : RawScopedBad out.t.scope gL Allow value (paramsF pqs)
  steps : ReplaceSteps rows start inp nst out
  hit : start.mapping.val = [] → nst.mapping.val ≠ [] → MappedHead nst out.t value

private theorem ReplacePost.trans {u gL Allow PartC rows pqs a b c nst0 nst1 nst2 v1 v2}
    (ab : ReplacePost u gL Allow PartC rows pqs a b nst0 nst1 v1) (bc : ReplacePost u gL Allow PartC rows pqs b c nst1 nst2 v2)
    (liftHit : ∀ n, HasHead b.t v1 n → HasHead c.t v2 n) :
    ReplacePost u gL Allow PartC rows pqs a c nst0 nst2 v2 := by
  refine ⟨ab.growth.trans bc.growth, ab.names.trans bc.names, bc.state, bc.result, ab.steps.trans bc.steps, ?_⟩
  intro empty full
  by_cases mid : nst1.mapping.val = []
  · exact bc.hit mid full
  · obtain ⟨p, mem, raw, read, occ⟩ := ab.hit empty mid
    obtain ⟨raw', read', occ'⟩ := liftHit p.1 ⟨raw, read, occ⟩
    exact ⟨p, bc.steps.mappingPrefix.subset mem, raw', read', occ'⟩

private theorem NestedPrepared.node {u gL Allow PartC rows self inp pqs} {t : term.Terms}
    {node : expr_ast.Node} {out : U32} {raw : RawTerm}
    (prior : NestedPrepared u gL Allow PartC rows self inp pqs)
    (view : RawOfNode (termCell inp.t.scope) node raw)
    (free : ∀ i, FreeIn i raw → paramsF pqs i.val) (hnl : ¬ RawBad gL Allow raw)
    (h : term.Terms.node inp.t node = .ok (out, t)) :
    ReplacePost u gL Allow PartC rows pqs inp { inp with t } self self out := by
  obtain ⟨grow, scopedResult⟩ := nestedNodeScopedLit prior.store view free hnl h
  exact ⟨grow.termsGrow, .onlyTerms prior.tables prior.compact rfl, prior.terms grow.termsGrow, scopedResult,
    .keep grow.2.1 (.refl _) rfl rfl rfl rfl, fun e ne => (ne e).elim⟩

private def ReplacePreparedSpec (u : Bool) (gL : LitGate) (Allow : U32 → Prop) (PartC : Prop) (rows : U32 → Option env.Decl)
    (pqs : List (U32 × RawTerm))
    (fn : inductive.Nested → parse.Input → U32 → Result NestedReplaceResult) : Prop :=
  ∀ self inp e out, fn self inp e = .ok out →
    ∀ result, out.1 = .Ok result →
    NestedPrepared u gL Allow PartC rows self inp pqs → RawScopedBad inp.t.scope gL Allow e (paramsF pqs) →
    ReplacePost u gL Allow PartC rows pqs inp out.2.2 self out.2.1 result

private theorem replaceBinaryPrepared {u gL Allow PartC rows pqs}
    {replace : inductive.Nested → parse.Input → U32 → Result NestedReplaceResult}
    (ih : ReplacePreparedSpec u gL Allow PartC rows pqs replace) (mk : U32 → U32 → expr_ast.Node) (mkRaw : RawTerm → RawTerm → RawTerm)
    (node : ∀ nodes a b ra rb, RawTermDenotes nodes a ra → RawTermDenotes nodes b rb →
      RawOfNode nodes (mk a b) (mkRaw ra rb))
    (occurs : ∀ n ra rb, ConstIn n ra ∨ ConstIn n rb → ConstIn n (mkRaw ra rb))
    (frees : ∀ i ra rb, FreeIn i (mkRaw ra rb) → FreeIn i ra ∨ FreeIn i rb)
    (hlit : ∀ ra rb, RawBad gL Allow (mkRaw ra rb) → RawBad gL Allow ra ∨ RawBad gL Allow rb)
    {self : inductive.Nested} {inp : parse.Input} {a b : U32} {out : NestedReplaceResult}
    (run : (do
      let (r, self1, input1) ← replace self inp a
      match r with
      | .Ok val =>
        let (r1, self2, input2) ← replace self1 input1 b
        match r1 with
        | .Ok val1 =>
          let (i, t) ← term.Terms.node input2.t (mk val val1)
          Result.ok (core.result.Result.Ok i, self2, { input2 with t })
        | .Err _ => Result.ok (r1, self2, input2)
      | .Err _ => Result.ok (r, self1, input1)) = .ok out)
    (value : U32) (success : out.1 = .Ok value)
    (prior : NestedPrepared u gL Allow PartC rows self inp pqs)
    (ha : RawScopedBad inp.t.scope gL Allow a (paramsF pqs)) (hb : RawScopedBad inp.t.scope gL Allow b (paramsF pqs)) :
    ReplacePost u gL Allow PartC rows pqs inp out.2.2 self out.2.1 value := by
  obtain ⟨⟨r1, state1, inp1⟩, step1, run⟩ := bind_eq_ok run
  cases r1 with
  | Err err => cases Result.ok_injective run; cases success
  | Ok val1 =>
    have before := ih _ _ _ _ step1 _ rfl prior ha
    obtain ⟨_, _, _, hx1, _⟩ := before.growth prior.store prior.level prior.inst
    obtain ⟨⟨r2, state2, inp2⟩, step2, run⟩ := bind_eq_ok run
    cases r2 with
    | Err err => cases Result.ok_injective run; cases success
    | Ok val2 =>
      have after := ih _ _ _ _ step2 _ rfl before.state (hb.mono hx1 (fun _ x => x))
      obtain ⟨_, _, _, hx2, _⟩ := after.growth before.state.store before.state.level before.state.inst
      obtain ⟨⟨i, t⟩, build, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      cases core.result.Result.Ok.inj success
      obtain ⟨ra, hrawA, freeA, hnla⟩ := before.result
      obtain ⟨rb, hrawB, freeB, hnlb⟩ := after.result
      have rebuilt := after.state.node (node _ _ _ _ _ (hrawA.mono hx2.cells) hrawB)
        (fun j occurs => (frees _ _ _ occurs).elim (freeA j) (freeB j))
        (fun hl => (hlit _ _ hl).elim hnla hnlb) build
      have read := (node_raw after.state.store.terms.store
        (node _ _ _ _ _ (hrawA.mono hx2.cells) hrawB) build).2.2.2
      exact before.trans (after.trans rebuilt fun _ h => ⟨_, read, occurs _ _ _ (.inr (h.raw hrawB))⟩)
        fun _ h => ⟨_, read, occurs _ _ _ (.inl (h.raw hrawA))⟩


private theorem nestedReplacePrepared {u : Bool} (gL : LitGate) (Allow : U32 → Prop) (PartC : Prop) (rows : U32 → Option env.Decl)
    (pqs : List (U32 × RawTerm)) :
    ReplacePreparedSpec u gL Allow PartC rows pqs inductive.Nested.replace := by
  refine inductive.Nested.replace.fixpoint_induct
    (ReplacePreparedSpec u gL Allow PartC rows pqs) (ReplacePreparedSpec u gL Allow PartC rows pqs)
    (by unfold ReplacePreparedSpec; admissible_call_eq_ok)
    (by unfold ReplacePreparedSpec; admissible_call_eq_ok) ?_ ?_
  · intro uncached ih self inp e out run result success prior source
    obtain ⟨cached, lookup, run⟩ := bind_eq_ok run
    cases cached with
    | some value =>
      cases Result.ok_injective run
      cases core.result.Result.Ok.inj success
      exact ⟨.refl _, .onlyTerms prior.tables prior.compact rfl, prior,
        prior.memo _ _ (hashmap_get_mem_u32 lookup), .refl, fun e ne => (ne e).elim⟩
    | none =>
      obtain ⟨⟨answer, self1, inp1⟩, actual, run⟩ := bind_eq_ok run
      cases answer with
      | Err _ =>
        cases Result.ok_injective run
        cases success
      | Ok v =>
        have post := ih _ _ _ _ actual _ rfl prior source
        obtain ⟨⟨_, _⟩, insert, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        cases core.result.Result.Ok.inj success
        exact ⟨post.growth, post.names, post.state.withMemo post.result insert, post.result,
          post.steps.trans (.keep (.refl _) (.refl _) rfl rfl rfl rfl), post.hit⟩
  · intro replace ih self inp e out run result success prior source
    obtain ⟨hit, hhit, run⟩ := bind_eq_ok run
    cases hit with
    | none =>
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
      obtain ⟨view, read, run⟩ := bind_eq_ok run
      cases view with
      | App a b | Lam a b | Pi a b =>
        obtain ⟨raw, decoded, freeness, hnl⟩ := source
        obtain ⟨cell, readCell⟩ := rawTermDenotes_cell decoded
        cases view_node_cell prior.store.terms.store.packed prior.store.terms.store.extra read readCell
        obtain ⟨ra, rb, rfl, hA, hB⟩ := raw_inv readCell decoded
        have ha : RawScopedBad inp.t.scope gL Allow a (paramsF pqs) := ⟨_, hA, fun j occ => freeness j (.inl occ), fun hl => hnl (.inl hl)⟩
        have hb : RawScopedBad inp.t.scope gL Allow b (paramsF pqs) := ⟨_, hB, fun j occ => freeness j (.inr occ), fun hl => hnl (.inr hl)⟩
        first
        | refine replaceBinaryPrepared ih .App .app (fun _ _ _ _ _ h1 h2 => ⟨_, _, rfl, h1, h2⟩)
            (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h) ?_ result success prior ha hb
          exact run
        | refine replaceBinaryPrepared ih .Lam .lam (fun _ _ _ _ _ h1 h2 => ⟨_, _, rfl, h1, h2⟩)
            (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h) ?_ result success prior ha hb
          exact run
        | refine replaceBinaryPrepared ih .Pi .pi (fun _ _ _ _ _ h1 h2 => ⟨_, _, rfl, h1, h2⟩)
            (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h) ?_ result success prior ha hb
          exact run
      | Proj n i a =>
        obtain ⟨raw, decoded, freeness, hnl⟩ := source
        obtain ⟨cell, readCell⟩ := rawTermDenotes_cell decoded
        cases view_node_cell prior.store.terms.store.packed prior.store.terms.store.extra read readCell
        obtain ⟨ra, rfl, ha⟩ := raw_inv readCell decoded
        obtain ⟨⟨r, _, _⟩, step, run⟩ := bind_eq_ok run
        cases r with
        | Err _ => cases Result.ok_injective run; cases success
        | Ok replaced =>
          have post := ih _ _ _ _ step _ rfl prior ⟨_, ha, freeness, hnl⟩
          obtain ⟨⟨v, t1⟩, build, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          cases core.result.Result.Ok.inj success
          obtain ⟨ra1, ha1, fa1, hnla1⟩ := post.result
          have view : RawOfNode _ (.Proj n i replaced) (.proj n i ra1) := ⟨_, rfl, ha1⟩
          have hr := (node_raw post.state.store.terms.store view build).2.2.2
          exact post.trans (post.state.node view fa1 hnla1 build) fun _ hit => ⟨_, hr, .inr (hit.raw ha1)⟩
      | Let a b c =>
        obtain ⟨raw, decoded, freeness, hnl⟩ := source
        obtain ⟨cell, readCell⟩ := rawTermDenotes_cell decoded
        cases view_node_cell prior.store.terms.store.packed prior.store.terms.store.extra read readCell
        obtain ⟨ra, rb, rc, rfl, hA, hB, hC⟩ := raw_inv readCell decoded
        have ha : RawScopedBad inp.t.scope gL Allow a (paramsF pqs) := ⟨_, hA, fun j occ => freeness j (.inl occ), fun hl => hnl (.inl hl)⟩
        have hb : RawScopedBad inp.t.scope gL Allow b (paramsF pqs) := ⟨_, hB, fun j occ => freeness j (.inr (.inl occ)), fun hl => hnl (.inr (.inl hl))⟩
        have hc : RawScopedBad inp.t.scope gL Allow c (paramsF pqs) := ⟨_, hC, fun j occ => freeness j (.inr (.inr occ)), fun hl => hnl (.inr (.inr hl))⟩
        obtain ⟨⟨r, _, _⟩, first, run⟩ := bind_eq_ok run
        cases r with
        | Err _ => cases Result.ok_injective run; cases success
        | Ok va =>
          have p1 := ih _ _ _ _ first _ rfl prior ha
          obtain ⟨_, _, _, hx1, _⟩ := p1.growth prior.store prior.level prior.inst
          obtain ⟨⟨r, _, _⟩, second, run⟩ := bind_eq_ok run
          cases r with
          | Err _ => cases Result.ok_injective run; cases success
          | Ok vb =>
            have p2 := ih _ _ _ _ second _ rfl p1.state (hb.mono hx1 (fun _ x => x))
            obtain ⟨_, _, _, hx2, _⟩ := p2.growth p1.state.store p1.state.level p1.state.inst
            obtain ⟨⟨r, _, _⟩, third, run⟩ := bind_eq_ok run
            cases r with
            | Err _ => cases Result.ok_injective run; cases success
            | Ok vc =>
              have p3 := ih _ _ _ _ third _ rfl p2.state (hc.mono (hx1.trans hx2) (fun _ x => x))
              obtain ⟨_, _, _, hx3, _⟩ := p3.growth p2.state.store p2.state.level p2.state.inst
              obtain ⟨⟨v, t1⟩, build, run⟩ := bind_eq_ok run
              cases Result.ok_injective run
              cases core.result.Result.Ok.inj success
              obtain ⟨ra1, ha1, fa1, hnla1⟩ := p1.result
              obtain ⟨rb1, hb1, fb1, hnlb1⟩ := p2.result
              obtain ⟨rc1, hc1, fc1, hnlc1⟩ := p3.result
              have view : RawOfNode _ (.Let va vb vc) (.letE ra1 rb1 rc1) :=
                ⟨_, _, _, rfl, ha1.mono (hx2.trans hx3).cells, hb1.mono hx3.cells, hc1⟩
              have hr := (node_raw p3.state.store.terms.store view build).2.2.2
              have finish := p3.state.node view
                (fun j occ => occ.elim (fa1 j) (fun x => x.elim (fb1 j) (fc1 j)))
                (fun hl => hl.elim hnla1 (fun x => x.elim hnlb1 hnlc1)) build
              have last := p3.trans finish fun _ h => ⟨_, hr, .inr (.inr (h.raw hc1))⟩
              have middle := p2.trans last fun _ h => ⟨_, hr, .inr (.inl (h.raw hb1))⟩
              exact p1.trans middle fun _ h => ⟨_, hr, .inl (h.raw ha1)⟩
      | _ =>
        obtain ⟨n, unpack, run⟩ := bind_eq_ok run
        obtain ⟨⟨v, t1⟩, build, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        cases core.result.Result.Ok.inj success
        obtain ⟨raw, decoded, freeness, hnl⟩ := source
        exact prior.node (raw_inv (termCell_of_unpack_wf prior.store.terms.store unpack) decoded) freeness hnl build
    | some hit =>
      obtain ⟨f, n, empty, d, np, args⟩ := hit
      obtain ⟨headScope, headRead, hLookupN, argsOK, scopedArgs⟩ := nestedHitScopedLit prior.store.terms.store source hhit
      have hAllowN : Allow n := rawScopedBad_const_allow prior.store.terms.store headScope headRead
      have hRowN : rows n = some (alloc.sync.Arc.deref d) :=
        Result.ok_injective ((prior.env.table.map n).symm.trans hLookupN)
      simp only [lift, alloc.sync.Arc.clone, alloc.sync.Arc.deref, bind_ok, Aeneas.Std.uncurry_apply_pair] at run
      split at run
      · rename_i p0 ni0 cs0 r0 rf0 nst0 all0 rs0 idx0 hkindN
        have hAllAllow : ∀ j ∈ all0.val, Allow j :=
          (prior.rowsInd n _ p0 ni0 cs0 r0 rf0 nst0 all0 rs0 idx0 hRowN hAllowN hkindN).1
        obtain ⟨view, argRead, run⟩ := bind_eq_ok run
        obtain ⟨checked, checkSlice, run⟩ := bind_eq_ok run
        obtain ⟨iter, start, run⟩ := bind_eq_ok run
        obtain ⟨⟨test, _⟩, checkedRun, run⟩ := bind_eq_ok run
        by_cases short : test = true
        · simp only [short] at run
          unwind run
          all_goals first
            | contradiction
            | (cases Result.ok_injective run; cases success)
        · simp only [short] at run
          obtain ⟨us, lvRead, run⟩ := bind_eq_ok run
          have lvlBound := nestedLevelsBound prior.store headRead (by simpa only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] using lvRead)
          obtain ⟨view, foundArgs, run⟩ := bind_eq_ok run
          obtain ⟨params, front, run⟩ := bind_eq_ok run
          have argsScoped : ∀ p ∈ params.val, RawScopedBad inp.t.scope gL Allow p (paramsF pqs) := fun p mem =>
            scopedArgs p (by rw [← args_deref argsOK foundArgs]; exact slice_index_to_mem front p mem)
          obtain ⟨⟨specialized, t1⟩, spineCall, run⟩ := bind_eq_ok run
          obtain ⟨scope1, _⟩ := appsScopedLit prior.store headScope argsScoped spineCall
          have state1 := prior.terms scope1.termsGrow
          have pass1 : NestedInputNames inp { inp with t := t1 } := .onlyTerms prior.tables prior.compact rfl
          obtain ⟨itMap, hitMap, run⟩ := bind_eq_ok run
          obtain ⟨⟨cached, _⟩, hfindMap, run⟩ := bind_eq_ok run
          cases cached with
          | none =>
            obtain ⟨groups, _, run⟩ := bind_eq_ok run
            have groupState : NestedPrepared u gL Allow PartC rows { self with groups } { inp with t := t1 } pqs :=
              ⟨state1.store, state1.level, state1.inst, state1.env, state1.rowsNL, state1.rowsInd, state1.freshAllow,
                state1.tables, state1.compact, state1.locals, state1.safe, state1.restore, state1.pqsBad,
                state1.mapAllow, state1.inds, state1.ctors, state1.memo⟩
            obtain ⟨growth, names, state, scopedResult, steps⟩ :=
              replaceUncachedLoopPrepared gL Allow PartC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rows pqs
                hAllAllow _ _ _ _ _ run result success groupState
                argsOK (fun p mem => (scopedArgs p mem).mono scope1.2.1 (fun _ x => x))
                (by rw [ScopeOnly.u scope1.2.2]; exact lvlBound) (by intro v h; cases h)
            have zero : ZeroArgs inp.t checked.val := checkedZeroArgs prior.store (F := paramsF pqs)
              (fun p mem => (scopedArgs p (by rw [← args_deref argsOK argRead]; exact slice_index_to_mem checkSlice p mem)).toLit.toScoped)
              start checkedRun short
            rw [(slice_range_to_val checkSlice).1, args_deref argsOK argRead] at zero
            obtain ⟨events, selected⟩ := steps (zero.mono scope1.2.1)
            exact ⟨scope1.termsGrow.trans growth, pass1.trans names, state, scopedResult,
              .trans (.keep (b := { self with groups }) (t := { inp with t := t1 }) scope1.2.1 (.refl _) rfl rfl rfl rfl) events,
              fun _ _ => selected.resolve_right (by simp)⟩
          | some pair =>
            obtain ⟨aux, old⟩ := pair
            have hPairMem : (aux, old) ∈ self.mapping.val := by
              have hm := slice_find_mem hfindMap
              unfold core.slice.Slice.iter at hitMap
              cases Result.ok_injective hitMap
              simpa [sliceRest, vec_deref_val] using hm
            have hAllowAux : Allow aux := state1.mapAllow _ hPairMem
            obtain ⟨⟨head, t2⟩, constant, run⟩ := bind_eq_ok run
            obtain ⟨scope2, rawHead⟩ := constantScopedLit (F := paramsF pqs) state1.store hAllowAux constant
            obtain ⟨⟨applied, t3⟩, firstApps, run⟩ := bind_eq_ok run
            obtain ⟨scope3, rawApplied⟩ := appsScopedLit scope2.1 rawHead (by
              intro p mem
              rw [vec_deref_val] at mem
              exact (state1.restore.paramsScoped p mem).mono scope2.2.1 (fun _ x => x)) firstApps
            obtain ⟨view, read, run⟩ := bind_eq_ok run
            obtain ⟨rest, suffix, run⟩ := bind_eq_ok run
            obtain ⟨⟨v, t4⟩, lastApps, run⟩ := bind_eq_ok run
            have both := (scope1.trans scope2).trans scope3
            obtain ⟨scope4, scopedResult⟩ := appsScopedLit scope3.1 rawApplied (fun p mem =>
              (scopedArgs p (by rw [← args_deref argsOK read]; exact slice_index_from_mem suffix p mem)).mono
                both.2.1 (fun _ x => x)) lastApps
            cases Result.ok_injective run
            cases core.result.Result.Ok.inj success
            have grow := (both.trans scope4).termsGrow
            exact ⟨grow, .onlyTerms prior.tables prior.compact rfl, prior.terms grow, scopedResult,
              .keep (both.trans scope4).2.1 (.refl _) rfl rfl rfl rfl, fun e ne => (ne e).elim⟩
      · exact False.elim (vis_not_ok run)


/-- A successful clone of a constructor returns the same constructor. -/
theorem cloneCtorEq {a b : inductive.Ctor}
    (h : inductive.Ctor.Insts.CoreCloneClone.clone a = .ok b) : b = a := by
  unfold inductive.Ctor.Insts.CoreCloneClone.clone at h
  obtain ⟨d, clone, h⟩ := bind_eq_ok h
  have eq := decl_clone_eq clone
  subst d
  simp only [lift, bind_ok, core.clone.impls.CloneU32.clone, core.clone.impls.CloneUsize.clone] at h
  exact (Result.ok_injective h).symm

/-- A successful clone of a former returns the same former. -/
theorem cloneIndEq {a b : inductive.Ind}
    (h : inductive.Ind.Insts.CoreCloneClone.clone a = .ok b) : b = a := by
  unfold inductive.Ind.Insts.CoreCloneClone.clone at h
  obtain ⟨d, clone, h⟩ := bind_eq_ok h
  have eq := decl_clone_eq clone
  subst d
  simp only [lift, bind_ok, core.clone.impls.CloneUsize.clone, core.clone.impls.CloneBool.clone] at h
  rw [vec_clone_ok (fun _ => rfl)] at h
  simp only [bind_ok] at h
  rw [vec_clone_ok (fun _ => rfl)] at h
  simp only [bind_ok] at h
  exact (Result.ok_injective h).symm

/-- Cloning a slice into a vector keeps the elements when every successful clone is exact. -/
theorem sliceCloneFromEq {α : Type} {inst : core.clone.Clone α} {s : Slice α}
    {v : alloc.vec.Vec α} (clone : ∀ a b, inst.clone a = .ok b → b = a)
    (h : alloc.slice.Slice.to_vec inst s = .ok v) : v.val = s.val := by
  have work : ∀ l copy, List.clone inst.clone l = .ok copy → copy.val = l := by
    intro l
    induction l with
    | nil => intro out h; cases Result.ok_injective h; rfl
    | cons a rest ih =>
      intro out h
      simp only [List.clone, List.mapM_with_length] at h
      obtain ⟨tail, htail, h⟩ := bind_eq_ok h
      obtain ⟨item, hitem, h⟩ := bind_eq_ok h
      have tailEq := ih _ htail
      have itemEq := clone _ _ hitem
      cases Result.ok_injective h
      simp only [tailEq, itemEq]
  unfold alloc.slice.Slice.to_vec Slice.clone at h
  obtain ⟨sl, read, h⟩ := bind_eq_ok h
  obtain ⟨items, copied, read⟩ := bind_eq_ok read
  have eq := work _ _ copied
  cases Result.ok_injective read
  cases Result.ok_injective h
  simpa [alloc.vec.Vec.val, Slice.from_val] using eq

private theorem NestedPrepared.overwriteCtor {u gL Allow PartC rows self inp pqs} {i : Usize} {c : inductive.Ctor}
    {back : inductive.Ctor → alloc.vec.Vec inductive.Ctor} {ty : U32}
    (prior : NestedPrepared u gL Allow PartC rows self inp pqs)
    (index : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice inductive.Ctor) self.ctors i = .ok (c, back))
    (closed : TermClosed inp.t ty) (hnl : ∀ r, RawTermDenotes (termCell inp.t.scope) ty r → ¬ RawBad gL Allow r) :
    NestedPrepared u gL Allow PartC rows { self with ctors := back { c with d := { c.d with ty } } } inp pqs := by
  refine { prior with ctors := ?_ }
  intro x mem
  rcases vec_index_mut_mem index _ _ mem with rfl | priorMem
  · have cMem := List.mem_of_getElem? (vec_index_mut_val index).1
    obtain ⟨old, bound, safe, _, hpart⟩ := prior.ctors _ cMem
    exact ⟨⟨closed, old.2.1, old.2.2⟩, bound, safe, hnl, hpart⟩
  · exact prior.ctors _ priorMem

private inductive CtorWalk (rows : U32 → Option env.Decl) (np : Nat) :
    Nat → inductive.Nested → parse.Input → inductive.Nested → parse.Input → Prop where
  | done {a : inductive.Nested} {s : parse.Input} {k : Nat} (endAt : a.ctors.val.length ≤ k) :
      CtorWalk rows np k a s a s
  | step {a b d : inductive.Nested} {s t u : parse.Input} {k : Nat}
      (c : inductive.Ctor) (arity : Usize) (ty : U32) (cs : alloc.vec.Vec inductive.Ctor)
      (wf : TermStoreWF s.t.scope)
      (slot : a.ctors.val[k]? = some c)
      (read : inductive.pi_arity s.t c.d.ty = .ok arity) (enough : np ≤ arity.val)
      (body : ReplaceSteps rows a s b t)
      (write : cs.val = b.ctors.val.set k { c with d := { c.d with ty } })
      (first : a.mapping.val = [] → b.mapping.val ≠ [] → MappedHead b t.t ty)
      (later : CtorWalk rows np (k + 1) { b with ctors := cs } t d u) :
      CtorWalk rows np k a s d u

private theorem ReplaceSteps.fixed {rows a s b t} (h : ReplaceSteps rows a s b t) :
    savedContext b = savedContext a := by
  induction h with
  | keep _ _ _ _ _ eq | add _ _ _ _ _ _ _ _ eq => exact eq
  | trans _ _ l r => exact r.trans l

private theorem CtorWalk.fixed {rows np k a s b t} (h : CtorWalk rows np k a s b t) :
    savedContext b = savedContext a := by
  induction h with
  | done => rfl
  | step _ _ _ _ _ _ _ _ body _ _ _ ih => exact ih.trans body.fixed

private theorem ReplaceSteps.ctorPrefix {rows a s b t} (h : ReplaceSteps rows a s b t) :
    a.ctors.val <+: b.ctors.val := by
  induction h with
  | keep _ _ _ cs => rw [cs]
  | add _ _ _ _ cs _ eq => exact ⟨cs, eq.symm⟩
  | trans _ _ l r => exact l.trans r

private theorem ReplaceSteps.slot {rows a s b t} (h : ReplaceSteps rows a s b t)
    {k : Nat} {c : inductive.Ctor} (read : a.ctors.val[k]? = some c) : b.ctors.val[k]? = some c := by
  obtain ⟨tail, e⟩ := h.ctorPrefix
  rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

private theorem CtorWalk.preserve {rows np k a s b t} (h : CtorWalk rows np k a s b t)
    (P : env.Environment → List inductive.Ind → List inductive.Ctor → List (U32 × U32) → Prop)
    (keep : ∀ {ev ev' : env.Environment} {is cs ms}, ArenaExtends ev.names ev'.names →
      P ev is cs ms → P ev' is cs ms)
    (add : ∀ {ev is cs ms} (i : inductive.Ind) (v : U32) (extra : List inductive.Ctor),
      P ev is cs ms → (∀ j ∈ is, j.d.name ≠ i.d.name) → rows i.d.name = none →
      NestedName ev i.d.name → i.d.params = a.ps → i.d.«partial» = false →
      (∀ c ∈ extra, c.induct = i.d.name ∧ c.d.params = a.ps ∧ c.d.«partial» = false ∧
        c.d.identity = none ∧ NestedName ev c.d.name) →
      P ev (is ++ [i]) (cs ++ extra) (ms ++ [(i.d.name, v)]))
    (write : ∀ {ev is cs ms} (j : Nat) (c : inductive.Ctor) (ty : U32), P ev is cs ms →
      cs[j]? = some c → P ev is (cs.set j { c with d := { c.d with ty } }) ms)
    (start : P s.env a.inds.val a.ctors.val a.mapping.val) :
    P t.env b.inds.val b.ctors.val b.mapping.val := by
  have step {x y u v} (hxy : ReplaceSteps rows x u y v) (ps : x.ps = a.ps)
      (hx : P u.env x.inds.val x.ctors.val x.mapping.val) :
      P v.env y.inds.val y.ctors.val y.mapping.val := by
    induction hxy with
    | keep _ names is cs ms _ => rw [is, cs, ms]; exact keep names hx
    | add _ names i val extra is cs ms _ _ fresh absent display params part suffix =>
      rw [is, cs, ms]
      rw [ps] at params suffix
      exact add i val extra (keep names hx) fresh absent display params part suffix
    | trans left _ ihl ihr => exact ihr ((congrArg Prod.fst left.fixed).trans ps) (ihl ps hx)
  suffices ∀ {k x u}, CtorWalk rows np k x u b t → x.ps = a.ps →
      P u.env x.inds.val x.ctors.val x.mapping.val → P t.env b.inds.val b.ctors.val b.mapping.val from
    this h rfl start
  intro k x u walk
  clear h start
  induction walk with
  | done => exact fun _ init => init
  | step c _ ty cs _ slot _ _ body changeCs _ _ ih =>
    intro ps hx
    apply ih ((congrArg Prod.fst body.fixed).trans ps)
    dsimp only
    rw [changeCs]
    exact write _ c ty (step body ps hx) (body.slot slot)

private theorem ReplaceSteps.arena {rows a s b t} (h : ReplaceSteps rows a s b t) :
    TermArenasExtend s.t.scope t.t.scope := by
  induction h with
  | keep ext | add ext => exact ext
  | trans _ _ l r => exact l.trans r

private theorem ReplaceSteps.spines {rows a s b t} (h : ReplaceSteps rows a s b t)
    (old : ∀ p ∈ a.mapping.val, SavedSpine s.t p.2) : ∀ p ∈ b.mapping.val, SavedSpine t.t p.2 := by
  induction h with
  | keep ext _ _ _ mapping =>
    rw [mapping]
    exact fun p hp => (old p hp).mono ext
  | add ext _ _ _ _ _ _ mapping _ spine =>
    rw [mapping]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (old p hp).mono ext
    · cases List.mem_singleton.mp hp
      exact spine
  | trans _ _ l r => exact r (l old)

private theorem CtorWalk.spines {rows np k a s b t} (h : CtorWalk rows np k a s b t)
    (old : ∀ p ∈ a.mapping.val, SavedSpine s.t p.2) : ∀ p ∈ b.mapping.val, SavedSpine t.t p.2 := by
  induction h with
  | done => exact old
  | step _ _ _ _ _ _ _ _ body _ _ _ ih => exact ih (body.spines old)

private theorem CtorWalk.arity {rows np k a s b t} (h : CtorWalk rows np k a s b t)
    {j : Nat} {c : inductive.Ctor} (le : k ≤ j) (slot : a.ctors.val[j]? = some c) :
    ∃ (mid : term.Terms) (arity : Usize), TermArenasExtend s.t.scope mid.scope ∧
      TermStoreWF mid.scope ∧ inductive.pi_arity mid c.d.ty = .ok arity ∧ np ≤ arity.val := by
  induction h with
  | done stop =>
    have lt := (List.getElem?_eq_some_iff.mp slot).choose
    omega
  | @step a b d s t u k current arity ty cs wf found read enough body write first later ih =>
    rcases le.eq_or_lt with rfl | lt
    · cases Option.some.inj (slot.symm.trans found)
      exact ⟨_, arity, .refl _, wf, read, enough⟩
    · have kept : cs.val[j]? = some c := by
        rw [write, List.getElem?_set_ne (Nat.ne_of_lt lt)]
        exact body.slot slot
      obtain ⟨mid, ar, ext, wfMid, run, bound⟩ := ih lt kept
      exact ⟨mid, ar, body.arena.trans ext, wfMid, run, bound⟩

private theorem ReplaceSteps.noAdd {rows a s b t} (h : ReplaceSteps rows a s b t)
    (empty : b.mapping.val = []) : b.ctors = a.ctors := by
  induction h with
  | keep _ _ _ cs => exact cs
  | add _ _ _ _ _ _ _ eq => simp [eq] at empty
  | trans _ tail l r =>
    have prev := tail.mappingPrefix
    rw [empty] at prev
    exact (r empty).trans (l (by simpa using prev))

private theorem CtorWalk.keepHit {rows np k a s b t} (h : CtorWalk rows np k a s b t)
    {j : Nat} {c : inductive.Ctor} (lt : j < k) (slot : a.ctors.val[j]? = some c)
    (hit : MappedHead a s.t c.d.ty) : b.ctors.val[j]? = some c ∧ MappedHead b t.t c.d.ty := by
  induction h with
  | done => exact ⟨slot, hit⟩
  | @step a b d s t u k current arity ty cs _ found read enough body write first later ih =>
    obtain ⟨p, mem, named⟩ := hit
    have kept : cs.val[j]? = some c := by
      rw [write, List.getElem?_set_ne (Nat.ne_of_gt lt)]
      exact body.slot slot
    exact ih (by omega) kept ⟨p, body.mappingPrefix.subset mem, named.mono body.arena⟩

private theorem CtorWalk.firstHit {rows np k a s b t} (h : CtorWalk rows np k a s b t)
    (empty : a.mapping.val = []) (full : b.mapping.val ≠ []) :
    ∃ j, k ≤ j ∧ ∃ c c', a.ctors.val[j]? = some c ∧ b.ctors.val[j]? = some c' ∧
      c'.induct = c.induct ∧ MappedHead b t.t c'.d.ty := by
  induction h with
  | done => exact (full empty).elim
  | @step a b d s t u k current arity ty cs _ found read enough body write first later ih =>
    by_cases nil : b.mapping.val = []
    · obtain ⟨j, hj, c, c', orig, final, same, hit⟩ := ih nil full
      change cs.val[j]? = some c at orig
      rw [write, List.getElem?_set_ne (by omega : k ≠ j), body.noAdd nil] at orig
      exact ⟨j, by omega, c, c', orig, final, same, hit⟩
    · have slot : cs.val[k]? = some { current with d := { current.d with ty } } := by
        rw [write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp (body.slot found)).choose]
      obtain ⟨final, hit⟩ := later.keepHit (Nat.lt_succ_self k) slot (first empty nil)
      exact ⟨k, le_rfl, current, _, found, final, rfl, hit⟩

private theorem HasHead.mentions {t : term.Terms} {e n : U32} (hit : HasHead t e n) :
    Layered.Sim.MentionsName t e n := by
  obtain ⟨_, read, occurs⟩ := hit
  have named := cTermNames_of_constIn (node := fun x => termCell t.scope x.val) (fun _ => rfl) read occurs
  clear read occurs
  induction named with
  | const h => exact .const h
  | appL h _ ih => exact .appL h ih
  | appR h _ ih => exact .appR h ih
  | lamDom h _ ih => exact .lamT h ih
  | lamBody h _ ih => exact .lamB h ih
  | piDom h _ ih => exact .piT h ih
  | piBody h _ ih => exact .piB h ih
  | letTy h _ ih => exact .letT h ih
  | letVal h _ ih => exact .letV h ih
  | letBody h _ ih => exact .letB h ih
  | projOwner h => exact .projOwner h
  | projRecv h _ ih => exact .projArg h ih

private theorem CtorWalk.formers {rows np k a s b t} (h : CtorWalk rows np k a s b t)
    (empty : a.mapping.val = []) :
    ∃ extra, b.inds.val = a.inds.val ++ extra ∧
      List.Forall₂ (fun (i : inductive.Ind) (p : U32 × U32) =>
        i.d.name = p.1 ∧ rows i.d.name = none ∧ (∀ j ∈ a.inds.val, j.d.name ≠ i.d.name) ∧
        i.d.params = a.ps ∧ i.d.«partial» = false ∧ NestedName t.env i.d.name) extra b.mapping.val := by
  apply h.preserve (fun ev is _ ms => ∃ extra, is = a.inds.val ++ extra ∧
      List.Forall₂ (fun (i : inductive.Ind) (p : U32 × U32) =>
        i.d.name = p.1 ∧ rows i.d.name = none ∧ (∀ j ∈ a.inds.val, j.d.name ≠ i.d.name) ∧
        i.d.params = a.ps ∧ i.d.«partial» = false ∧ NestedName ev i.d.name) extra ms)
  · rintro ev ev' is cs ms ext ⟨extra, eq, pairs⟩
    refine ⟨extra, eq, pairs.imp ?_⟩
    rintro i p ⟨nm, abs, fresh, ps, part, display⟩
    exact ⟨nm, abs, fresh, ps, part, display.mono ext⟩
  · rintro ev is cs ms i v suffix ⟨extra, eq, pairs⟩ fresh absent display ps part _
    subst is
    exact ⟨extra ++ [i], List.append_assoc .., forall₂_append' pairs (.cons
      ⟨rfl, absent, fun j hj => fresh j (List.mem_append_left _ hj), ps, part, display⟩ .nil)⟩
  · exact fun _ _ _ old _ => old
  · exact ⟨[], by simp [empty]⟩

private theorem CtorWalk.ctorNames {rows np k a s b t} (h : CtorWalk rows np k a s b t) :
    a.ctors.val.map (·.d.name) <+: b.ctors.val.map (·.d.name) := by
  apply h.preserve (fun _ _ cs _ => a.ctors.val.map (·.d.name) <+: cs.map (·.d.name))
  · exact fun _ old => old
  · intro ev is cs ms i v extra old _ _ _ _ _ _
    rw [List.map_append]
    exact old.trans (List.prefix_append ..)
  · intro ev is cs ms j c ty old slot
    rw [List.map_set]
    change _ <+: (cs.map (·.d.name)).set j c.d.name
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp slot
    have lt : j < (cs.map (·.d.name)).length := by simpa
    rw [← List.getElem_map (f := fun c : inductive.Ctor => c.d.name) (h := lt), List.set_getElem_self]
    exact old
  · exact List.prefix_refl _

private def CtorSource (ev : env.Environment) (a : inductive.Nested) (c : inductive.Ctor) : Prop :=
  (∃ d ∈ a.ctors.val, c.induct = d.induct ∧ c.d.params = d.d.params ∧
    c.d.«partial» = d.d.«partial» ∧ c.d.identity = d.d.identity) ∨
  (c.d.params = a.ps ∧ c.d.«partial» = false ∧ c.d.identity = none ∧ NestedName ev c.d.name)

private theorem CtorWalk.sources {rows np k a s b t} (h : CtorWalk rows np k a s b t) :
    ∀ c ∈ b.ctors.val, CtorSource t.env a c := by
  apply h.preserve (fun ev _ cs _ => ∀ c ∈ cs, CtorSource ev a c)
  · intro ev ev' is cs ms ext old c mem
    rcases old c mem with orig | ⟨ps, part, iden, named⟩
    · exact .inl orig
    · exact .inr ⟨ps, part, iden, named.mono ext⟩
  · intro ev is cs ms i v extra old _ _ _ _ _ suffix c mem
    rcases List.mem_append.mp mem with prior | new
    · exact old c prior
    · exact .inr (suffix c new).2
  · intro ev is cs ms j c ty old slot d mem
    rcases List.mem_or_eq_of_mem_set mem with before | rfl
    · exact old d before
    · exact old c (List.mem_of_getElem? slot)
  · exact fun c mem => .inl ⟨c, mem, rfl, rfl, rfl, rfl⟩

private def FamilyParents (is : List inductive.Ind) (ps : List U32) : Prop :=
  ps = is.flatMap fun i => ps.filter (· == i.d.name)

private theorem FamilyParents.append {is : List inductive.Ind} {ps qs : List U32}
    (ordered : FamilyParents is ps) (i : inductive.Ind)
    (fresh : ∀ j ∈ is, j.d.name ≠ i.d.name) (extra : ∀ n ∈ qs, n = i.d.name) :
    FamilyParents (is ++ [i]) (ps ++ qs) := by
  have none : ps.filter (· == i.d.name) = [] := by
    refine List.filter_eq_nil_iff.mpr fun n hn eq => ?_
    rw [show ps = _ from ordered] at hn
    obtain ⟨j, hj, inside⟩ := List.mem_flatMap.mp hn
    exact fresh j hj ((eq_of_beq (List.mem_filter.mp inside).2).symm.trans (eq_of_beq eq))
  have same : is.flatMap (fun j => (ps ++ qs).filter (· == j.d.name)) =
      is.flatMap (fun j => ps.filter (· == j.d.name)) := by
    simp only [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    have skip : qs.filter (· == j.d.name) = [] := by
      exact List.filter_eq_nil_iff.mpr fun n hn eq => fresh j hj ((eq_of_beq eq).symm.trans (extra n hn))
    rw [List.filter_append, skip, List.append_nil]
  have all : qs.filter (· == i.d.name) = qs :=
    List.filter_eq_self.mpr fun n hn => by simp [extra n hn]
  unfold FamilyParents
  rw [List.flatMap_append, same, List.flatMap_singleton, List.filter_append, none, all, List.nil_append]
  exact congrArg (· ++ qs) ordered

private theorem CtorWalk.order {rows np k a s b t} (h : CtorWalk rows np k a s b t)
    (ordered : FamilyParents a.inds.val (a.ctors.val.map (·.induct))) :
    FamilyParents b.inds.val (b.ctors.val.map (·.induct)) := by
  apply h.preserve (fun _ is cs _ => FamilyParents is (cs.map (·.induct)))
  · exact fun _ old => old
  · intro ev is cs ms i v extra old fresh _ _ _ _ suffix
    rw [List.map_append]
    apply old.append i fresh
    intro n hn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
    exact (suffix c hc).1
  · intro ev is cs ms j c ty old slot
    rw [List.map_set]
    change FamilyParents is ((cs.map (·.induct)).set j c.induct)
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp slot
    have lt : j < (cs.map (·.induct)).length := by simpa
    rw [← List.getElem_map (f := fun c : inductive.Ctor => c.induct) (h := lt), List.set_getElem_self]
    exact old
  · exact ordered

private theorem NestedName.display {ev n} (h : NestedName ev n) :
    ∃ text, arenaCell ev.names n.val = some text ∧ ¬ SpellingText text := by
  obtain ⟨_, text, cell, named⟩ := h
  exact ⟨text, cell, named.not_spelling⟩


private theorem replaceCtorsPrepared {u gL Allow PartC rows self next inp out pqs}
    (h : inductive.Nested.replace_ctors self inp = .ok (.Ok (), next, out))
    (prior : NestedPrepared u gL Allow PartC rows self inp pqs) :
    TermsGrow inp.t out.t ∧ NestedInputNames inp out ∧ NestedPrepared u gL Allow PartC rows next out pqs ∧
      CtorWalk rows pqs.length 0 self inp next out := by
  have work : ∀ self inp idx r, inductive.Nested.replace_ctors_loop self inp idx = .ok r →
      r.1 = .Ok () → NestedPrepared u gL Allow PartC rows self inp pqs →
      TermsGrow inp.t r.2.2.t ∧ NestedInputNames inp r.2.2 ∧ NestedPrepared u gL Allow PartC rows r.2.1 r.2.2 pqs ∧
        CtorWalk rows pqs.length idx.val self inp r.2.1 r.2.2 := by
    partial_induct inductive.Nested.replace_ctors_loop
    intro loop ih self inp idx r h success prior
    dsimp only at h
    split at h
    · obtain ⟨c, index, h⟩ := bind_eq_ok h
      obtain ⟨c1, cloned, h⟩ := bind_eq_ok h
      obtain ⟨arity, readArity, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        cases success
      · rename_i enough
        rw [alloc.vec.Vec.index_slice_index] at index
        have slot := Layered.Nbe.vec_index index
        have member := List.mem_of_getElem? slot
        have size : pqs.length ≤ arity.val := by
          rw [← prior.restore.2.1.1.length_eq]
          simp only [alloc.vec.Vec.len] at enough
          scalar_tac
        rw [cloneCtorEq cloned] at readArity
        have ty : TermClosed inp.t c1.d.ty := by rw [cloneCtorEq cloned]; exact (prior.ctors _ member).1.1
        have tyNL : ∀ r, RawTermDenotes (termCell inp.t.scope) c1.d.ty r → ¬ RawBad gL Allow r := by
          rw [cloneCtorEq cloned]; exact (prior.ctors _ member).2.2.2.1
        obtain ⟨⟨applied, inp1⟩, step1, h⟩ := bind_eq_ok h
        cases applied with
        | Err _ =>
          cases Result.ok_injective h
          cases success
        | Ok applied =>
          obtain ⟨restore1, scoped1⟩ := nestedInstantiateScopedLit prior.store
            (RawScopedBad.of_scoped_noBad (RawScoped.of_closed ty (.refl _)) tyNL)
            (by simpa only [vec_deref_val] using prior.restore.paramsScoped (Allow := Allow)) step1
          have names1 := NestedInputNames.onlyTerms prior.tables prior.compact restore1.1
          have grow1 := restore1.grow.termsGrow
          have prior1 := prior.advance names1 grow1
          obtain ⟨⟨replaced, self2, inp2⟩, step2, h⟩ := bind_eq_ok h
          cases replaced with
          | Err _ =>
            cases Result.ok_injective h
            cases success
          | Ok rewritten =>
            have post := nestedReplacePrepared gL Allow PartC rows pqs _ _ _ _ step2 _ rfl prior1 scoped1
            obtain ⟨⟨bound, inp3⟩, step3, h⟩ := bind_eq_ok h
            obtain ⟨restore3, closed⟩ := nestedBindBad post.state.store post.state.restore post.state.pqsBad post.result step3
            have names3 := NestedInputNames.onlyTerms post.state.tables post.state.compact restore3.1
            have grow3 := restore3.grow.termsGrow
            have prior3 := post.state.advance names3 grow3
            obtain ⟨⟨c2, back⟩, indexMut, h⟩ := bind_eq_ok h
            obtain ⟨i1, inc, h⟩ := bind_eq_ok h
            obtain ⟨rB, hrB, hfB, hnlB⟩ := closed
            have prepared := prior3.overwriteCtor indexMut (termClosed_of_scoped ⟨rB, hrB, hfB⟩)
              (fun r' hr' => by rw [RawTermDenotes.functional hr' hrB]; exact hnlB)
            obtain ⟨grow4, names4, next, later⟩ := ih _ _ _ _ h success prepared
            have start : ReplaceSteps rows self inp self inp1 :=
              .keep restore1.grow.2.1 names1.env.names rfl rfl rfl rfl
            have finish : ReplaceSteps rows self2 inp2 self2 inp3 :=
              .keep restore3.grow.2.1 names3.env.names rfl rfl rfl rfl
            have body := (start.trans post.steps).trans finish
            have atSlot := (vec_index_mut_val indexMut).1
            have same := Option.some.inj (atSlot.symm.trans (body.slot slot))
            subst c2
            have succ : i1.val = idx.val + 1 := by
              rw [← Result.ok_injective inc]
              exact Leap.Refinement.Models.usize_wrapping_succ_val idx
                (List.getElem?_eq_some_iff.mp slot).choose self.ctors.property
            rw [succ] at later
            have first : self.mapping.val = [] → self2.mapping.val ≠ [] → MappedHead self2 inp3.t bound := by
              intro empty full
              obtain ⟨p, mem, raw, read, hit⟩ := post.hit empty full
              have restore := post.state.restore
              obtain ⟨_, boundRead⟩ := nested_bind_raw post.state.store restore.1 restore.2.1.1 read step3
              exact ⟨p, mem, _, boundRead, constIn_bindRaw.mpr (.inr hit)⟩
            exact ⟨((grow1.trans post.growth).trans grow3).trans grow4,
              ((names1.trans post.names).trans names3).trans names4, next,
              .step c arity bound _ prior.store.terms.store slot readArity size body ((vec_index_mut_val indexMut).2 _) first later⟩
    · cases Result.ok_injective h
      rename_i stop
      refine ⟨.refl _, .onlyTerms prior.tables prior.compact rfl, prior, .done ?_⟩
      simp only [alloc.vec.Vec.len] at stop
      scalar_tac
  exact work _ _ _ _ h rfl prior


private theorem NestedPrepared.initial {u : Bool} {gL : LitGate} {Allow : U32 → Prop} {PartC : Prop}
    {rows : U32 → Option env.Decl} {inp : parse.Input}
    {nst : inductive.Nested} {pqs : List (U32 × RawTerm)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hw : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (env : EnvOK inp.t inp.env inp.context rows)
    (rowsNL : ∀ n d, rows n = some d → Allow n →
      ((∃ p ni cs r rf nst' all rs idx, d.kind = .Inductive p ni cs r rf nst' all rs idx) ∨
       (∃ j0 dj p ni cs r rf nst' all rs idx, rows j0 = some dj ∧ Allow j0 ∧
        dj.kind = .Inductive p ni cs r rf nst' all rs idx ∧ n ∈ cs.val)) →
      ∀ r, RawTermDenotes (termCell inp.t.scope) d.ty r → ¬ RawBad gL Allow r)
    (rowsInd : ∀ n d p ni cs r rf nst' all rs idx, rows n = some d → Allow n →
      d.kind = .Inductive p ni cs r rf nst' all rs idx →
      (∀ j ∈ all.val, Allow j) ∧ ∀ c ∈ cs.val, Allow c)
    (freshAllow : ∀ n, rows n = none → Allow n)
    (tables : NameTablesOK inp.env) (compact : inp.env.compact_name_intern = none)
    (localNames : nst.local_names = none) (safe : nst.unsafe_ = u)
    (restore : NestedRestoreAtLit inp.t.scope gL nst pqs)
    (pqsBad : ∀ q ∈ pqs, ¬ RawBad gL Allow q.2)
    (mapAllow : ∀ p ∈ nst.mapping.val, Allow p.1)
    (memo : nst.replaced.contents.entries = [])
    (inds : ∀ i ∈ nst.inds.val, NestedIndOK u gL Allow inp i)
    (ctors : ∀ c ∈ nst.ctors.val, NestedCtorOK u gL Allow PartC inp c) :
    NestedPrepared u gL Allow PartC rows nst inp pqs := by
  refine ⟨hok, hw, hi, env, rowsNL, rowsInd, freshAllow, tables, compact, localNames, safe, restore, pqsBad, mapAllow, inds, ctors, ?_⟩
  intro k v hmem
  rw [memo] at hmem
  cases hmem

/-- Constructor replacement preserves the saved parameter telescope, the safety flag and
the field bound. Expanded types are closed, saved applications have no loose arguments,
and each submitted constructor has enough leading products at the point it is read.
New formers correspond to the mapping suffix. Constructor order and metadata survive replacement,
and a nonempty mapping leaves a mapped occurrence in a submitted family. -/
theorem nested_replace_ctors_scoped {u : Bool} {rows : U32 → Option env.Decl} {inp out : parse.Input}
    {nst next : inductive.Nested} {pqs : List (U32 × RawTerm)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hw : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (env : EnvOK inp.t inp.env inp.context rows) (tables : NameTablesOK inp.env)
    (compact : inp.env.compact_name_intern = none) (localNames : nst.local_names = none)
    (safe : nst.unsafe_ = u) (mapping : nst.mapping.val = [])
    (memo : nst.replaced.contents.entries = [])
    (opened : OpenedRun inp.t.scope nst.locals nst.params.val pqs) (tele : TeleScoped (fun _ => False) pqs)
    (inds : ∀ i ∈ nst.inds.val, DeclFacts inp.t inp.env i.d ∧ i.d.unsafe_ = u)
    (ctors : ∀ c ∈ nst.ctors.val, DeclFacts inp.t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32 ∧ c.d.unsafe_ = u)
    (run : inductive.Nested.replace_ctors nst inp = .ok (.Ok (), next, out)) :
    NestedRestoreAt out.t.scope next pqs ∧ next.unsafe_ = u ∧
    (∀ i ∈ next.inds.val, TermClosed out.t i.d.ty ∧ i.d.unsafe_ = u) ∧
    (∀ c ∈ next.ctors.val, TermClosed out.t c.d.ty ∧ c.fields.val ≤ 2 ^ 32 ∧ c.d.unsafe_ = u) ∧
    (∀ p ∈ next.mapping.val, ∃ (n : U32) (us : List U32) (args : List RawTerm),
      RawTermDenotes (termCell out.t.scope) p.2 (args.foldl .app (.const n us)) ∧
      ∀ a ∈ args, a.looseBound = 0) ∧
    (next.mapping.val ≠ [] → ∃ orig ∈ nst.ctors.val, ∃ c ∈ next.ctors.val,
      c.induct = orig.induct ∧ ∃ p ∈ next.mapping.val, Layered.Sim.MentionsName out.t c.d.ty p.1) ∧
    (∀ c ∈ nst.ctors.val, ∃ (mid : term.Terms) (arity : Usize), TermArenasExtend inp.t.scope mid.scope ∧
      TermStoreWF mid.scope ∧ inductive.pi_arity mid c.d.ty = .ok arity ∧ pqs.length ≤ arity.val) ∧
    (next.ps = nst.ps ∧ next.np = nst.np ∧ next.levels = nst.levels ∧ next.params = nst.params ∧ next.locals = nst.locals) ∧
    (nst.ctors.val.map (·.d.name) <+: next.ctors.val.map (·.d.name)) ∧
    (∃ extra, next.inds.val = nst.inds.val ++ extra ∧
      List.Forall₂ (fun (i : inductive.Ind) (p : U32 × U32) =>
        i.d.name = p.1 ∧ rows i.d.name = none ∧ (∀ j ∈ nst.inds.val, j.d.name ≠ i.d.name) ∧
        i.d.params = nst.ps ∧ i.d.«partial» = false ∧
        ∃ text, arenaCell out.env.names i.d.name.val = some text ∧ ¬ SpellingText text) extra next.mapping.val) ∧
    (∀ c ∈ next.ctors.val,
      (∃ d ∈ nst.ctors.val, c.induct = d.induct ∧ c.d.params = d.d.params ∧
        c.d.«partial» = d.d.«partial» ∧ c.d.identity = d.d.identity) ∨
      (c.d.params = nst.ps ∧ c.d.«partial» = false ∧ c.d.identity = none ∧
        ∃ text, arenaCell out.env.names c.d.name.val = some text ∧ ¬ SpellingText text)) ∧
    (nst.ctors.val.map (·.induct) = nst.inds.val.flatMap (fun i => (nst.ctors.val.map (·.induct)).filter (· == i.d.name)) →
      next.ctors.val.map (·.induct) = next.inds.val.flatMap (fun i => (next.ctors.val.map (·.induct)).filter (· == i.d.name))) := by
  have restore : NestedRestoreAtLit inp.t.scope ⟨false, false⟩ nst pqs :=
    ⟨openRunBound opened hok.terms.store, opened, tele, fun _ _ => rawHasLit_off,
      by simp only [mapping, List.not_mem_nil, false_implies, implies_true]⟩
  have hnbOff : ∀ r, ¬ RawBad ⟨false, false⟩ (fun _ => True) r := fun _ => not_rawBad_iff.mpr ⟨rawHasLit_off, fun _ _ => trivial⟩
  have prior := NestedPrepared.initial (gL := ⟨false, false⟩) (Allow := fun _ => True) (PartC := False)
    hok hw hi env (fun _ _ _ _ _ _ _ => hnbOff _) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
    (fun _ _ => trivial) tables compact localNames safe restore (fun _ _ => hnbOff _)
    (fun _ _ => trivial) memo
    (fun i hi => ⟨(inds i hi).1, (inds i hi).2, fun _ _ => hnbOff _⟩)
    (fun c hc => ⟨(ctors c hc).1, (ctors c hc).2.1, (ctors c hc).2.2, (fun _ _ => hnbOff _), False.elim⟩)
  obtain ⟨post, walk⟩ := (replaceCtorsPrepared run prior).2.2
  refine ⟨post.restore.toAt, post.safe, fun i h => ⟨(post.inds i h).1.1, (post.inds i h).2.1⟩,
    fun c h => ⟨(post.ctors c h).1.1, (post.ctors c h).2.1, (post.ctors c h).2.2.1⟩,
    walk.spines (by simp [mapping]), ?_, ?_, ?_⟩
  · intro nonempty
    obtain ⟨_, _, c, c', orig, final, same, p, mem, named⟩ := walk.firstHit mapping nonempty
    exact ⟨c, List.mem_of_getElem? orig, c', List.mem_of_getElem? final, same, p, mem, named.mentions⟩
  · intro c hc
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
    exact walk.arity (Nat.zero_le j) hj
  obtain ⟨extra, eq, pairs⟩ := walk.formers mapping
  refine ⟨by simpa only [savedContext, Prod.mk.injEq] using walk.fixed, walk.ctorNames,
    ⟨extra, eq, pairs.imp ?_⟩, ?_, walk.order⟩
  · rintro i p ⟨nm, abs, fresh, ps, part, display⟩
    exact ⟨nm, abs, fresh, ps, part, display.display⟩
  · intro c hc
    exact (walk.sources c hc).imp_right fun ⟨ps, part, ident, named⟩ => ⟨ps, part, ident, named.display⟩

private theorem prepareNested {cfg : limits.Config} {u : Bool} {gL : LitGate} {Allow : U32 → Prop} {W0 : Nbe.World}
    {rows : U32 → Option env.Decl} {inp inp1 : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {nst : inductive.Nested}
    {G : Ghost} {vs : NativeVerdicts} {checks checks1 : nbe.Store}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hw : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (env : EnvOK inp.t inp.env inp.context rows) (names : NameMapTotal inp.env)
    (route : SpellingRouteTotal inp) (cache : CachedContextOK inp)
    (holder : HolderOK inp.t inp.env checks.verdict_known checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (hW0 : WorldExtends W0 (staticWorld inp.t inp.env inp.context inp.context.known))
    (store : StoreInv W0 G { checks with native := vs } inp.env)
    (tables : NameTablesOK inp.env) (compact : inp.env.compact_name_intern = none)
    (indsOK : ∀ i ∈ inds.val, DeclFacts inp.t inp.env i.d)
    (ctorsOK : ∀ c ∈ ctors.val, DeclFacts inp.t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32)
    (safeI : ∀ i ∈ inds.val, i.d.unsafe_ = u) (safeC : ∀ c ∈ ctors.val, c.d.unsafe_ = u)
    (hRowsNL : ∀ n d, rows n = some d → Allow n →
      ((∃ p ni cs r rf nst' all rs idx, d.kind = .Inductive p ni cs r rf nst' all rs idx) ∨
       (∃ j0 dj p ni cs r rf nst' all rs idx, rows j0 = some dj ∧ Allow j0 ∧
        dj.kind = .Inductive p ni cs r rf nst' all rs idx ∧ n ∈ cs.val)) →
      ∀ r, RawTermDenotes (termCell inp.t.scope) d.ty r → ¬ RawBad gL Allow r)
    (hRowsInd : ∀ n d p ni cs r rf nst' all rs idx, rows n = some d → Allow n →
      d.kind = .Inductive p ni cs r rf nst' all rs idx → (∀ j ∈ all.val, Allow j) ∧ ∀ c ∈ cs.val, Allow c)
    (hFreshAl : ∀ n, rows n = none → Allow n)
    (hIndsNL : ∀ i ∈ inds.val, ∀ r, RawTermDenotes (termCell inp.t.scope) i.d.ty r → ¬ RawBad gL Allow r)
    (hCtorsNL : ∀ c ∈ ctors.val, ∀ r, RawTermDenotes (termCell inp.t.scope) c.d.ty r → ¬ RawBad gL Allow r)
    (hnew : inductive.Nested.new inp cfg checks inds ctors = .ok (.Ok nst, inp1, checks1)) :
    ∃ pqs G', inp1 = { inp with t := inp1.t } ∧ TermsGrow inp.t inp1.t ∧
      NestedPrepared u gL Allow (∀ c ∈ ctors.val, c.d.«partial» = false) rows nst inp1 pqs ∧ HolderOK inp1.t inp1.env checks1.verdict_known checks1.native ∧
      checks1.verdict_known = inp.context.known ∧
      StoreInv (staticWorld inp1.t inp1.env inp.context inp.context.known) G' checks1 inp1.env := by
  obtain ⟨shape1, grow1, ⟨pqs, restore1, hParamsNL0⟩, _, checksHolder, vk, ⟨G1, store1⟩⟩ :=
    nestedNewInv (vs := vs) hok hw hi env names route cache tables holder base hW0 store (fun i mem => (indsOK i mem).1) hnew
  obtain ⟨i, _, _, _, _, _, iMem, _, _, _, _, _, _, _, _, safe, localNames, hMapEmpty, copyInds, copyCtors, memo, -⟩ :=
    nestedNewCall hnew
  have pass1 := NestedInputNames.onlyTerms tables compact shape1
  obtain ⟨hok1, hw1, hi1, hx1, hl1⟩ := grow1 hok hw hi
  have env1 := pass1.envOK (env.grow hx1 hw.mem hw1.mem hl1)
  have hPqsBad : ∀ q ∈ pqs, ¬ RawBad gL Allow q.2 := hParamsNL0 gL Allow hIndsNL
  have restoreLit : NestedRestoreAtLit inp1.t.scope gL nst pqs :=
    ⟨restore1.1, restore1.2.1, restore1.2.2.1, fun q hq => (not_rawBad_iff.mp (hPqsBad q hq)).1,
      fun p hp => by rw [hMapEmpty] at hp; cases hp⟩
  have ih : NestedPrepared u gL Allow (∀ c ∈ ctors.val, c.d.«partial» = false) rows nst inp1 pqs := by
    refine NestedPrepared.initial hok1 hw1 hi1 env1 ?_ hRowsInd hFreshAl pass1.env.tables pass1.env.compact localNames
      (safe.trans (safeI i (List.mem_of_getElem? iMem))) restoreLit hPqsBad
      (fun p hp => by rw [hMapEmpty] at hp; cases hp) memo ?_ ?_
    · intro n d hr hAl hk r' hr'
      obtain ⟨r0, hr0, _⟩ := env.tyClosed n d hr
      rw [RawTermDenotes.functional hr' (hr0.mono hx1.cells)]
      exact hRowsNL n d hr hAl hk r0 hr0
    · intro ind mem
      rw [sliceCloneFromEq (fun _ _ h => cloneIndEq h) copyInds] at mem
      obtain ⟨r0, hr0, _⟩ := (indsOK _ mem).1
      exact ⟨(indsOK _ mem).grow hx1 tables.1 pass1.env.tables.1 pass1.env.names, safeI _ mem,
        fun r' hr' => by rw [RawTermDenotes.functional hr' (hr0.mono hx1.cells)]; exact hIndsNL _ mem r0 hr0⟩
    · intro ctor mem
      rw [sliceCloneFromEq (fun _ _ h => cloneCtorEq h) copyCtors] at mem
      obtain ⟨facts, bound⟩ := ctorsOK _ mem
      obtain ⟨r0, hr0, _⟩ := facts.1
      exact ⟨facts.grow hx1 tables.1 pass1.env.tables.1 pass1.env.names, bound, safeC _ mem,
        (fun r' hr' => by rw [RawTermDenotes.functional hr' (hr0.mono hx1.cells)]; exact hCtorsNL _ mem r0 hr0),
        fun hpart => hpart ctor mem⟩
  exact ⟨pqs, G1, shape1, grow1, ih, checksHolder, vk, store1⟩
/-- The nested pass of `generate_nested` on a block it finds nested occurrences in, from a clean idle input
at its captured context (`inductive.rs:2132-2168`, `2171-2187`, `2310-2343`, `2410-2425`): `Nested::new`
opens the block's parameters in a checker at the input's captured context, `replace_ctors` rebuilds the
constructors' types around auxiliary types, `set_nested_count` records their count and
`Nested::recursor_names` names the auxiliary recursors. The environment changes by name interning only: `name`,
`replace_prefix` and `append_after` in `auxiliary_name` (`inductive.rs:2649-2661`), `replace_prefix` in
`add_auxiliary_ctor` (`inductive.rs:2665-2705`) and the two `str_name` calls of `recursor_names`
(`inductive.rs:2326-2343`). So only the terms, which grow and keep their invariants, the checking store handed
to the pass, whose verdict map keeps its receipts and whose values keep the store invariant at the captured context,
and the name tables, which stay consistent, keep the known constants and the rows and are journaled,
change. The auxiliary block is one `generate_inner` admits over the result, its recursor names and the
names it renames them to are unreserved interned names, and its parameters and container applications are
scoped as `NestedRestoreOK` states. -/
def NestedPrefixFrameAt (u : Bool) : Prop :=
  ∀ {cfg : limits.Config} (rows : U32 → Option env.Decl) (inp inp1 inp2 inpR : parse.Input) (inds : Slice inductive.Ind)
    (ctors : Slice inductive.Ctor) (recnames : Slice U32) (nst nst1 nst2 : inductive.Nested) (nested : Usize)
    (auxrecnames : alloc.vec.Vec U32) (recmap : alloc.vec.Vec (U32 × U32)) (G : Ghost) (vs : NativeVerdicts)
    (checks checks1 : nbe.Store),
    StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
    EnvOK inp.t inp.env inp.context rows →
    NameMapTotal inp.env → SpellingRouteTotal inp →
    CachedContextOK inp →
    HolderOK inp.t inp.env checks.verdict_known checks.native →
    HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2 →
    StoreInv (staticWorld inp.t inp.env inp.context inp.context.known) G { checks with native := vs } inp.env →
    NameTablesOK inp.env → inp.env.compact_name_intern = none →
    (∀ i ∈ inds.val, DeclFacts inp.t inp.env i.d) →
    (∀ c ∈ ctors.val, DeclFacts inp.t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32) →
    (∀ i ∈ inds.val, i.d.unsafe_ = u) → (∀ c ∈ ctors.val, c.d.unsafe_ = u) →
    inds.val.length ≤ recnames.val.length → (∀ rn ∈ recnames.val, RecGood inp.env rn) →
    inductive.Nested.new inp cfg checks inds ctors = Result.ok (.Ok nst, inp1, checks1) →
    inductive.Nested.replace_ctors nst inp1 = Result.ok (.Ok (), nst1, inp2) → nst1.mapping.val ≠ [] →
    inductive.Nested.set_nested_count nst1 nested = Result.ok nst2 →
    inductive.Nested.recursor_names nst2 inp2 inds recnames = Result.ok (.Ok (auxrecnames, recmap), inpR) →
    inpR = { inp with t := inpR.t, env := inpR.env } ∧
    inpR.views = inp.views ∧
    TermsGrow inp.t inpR.t ∧ ArenaExtends inp.env.names inpR.env.names ∧
    EnvOK inpR.t inpR.env inpR.context rows ∧
    nbe.Known.new inpR.env inpR.context = nbe.Known.new inp.env inp.context ∧
    inpR.env.decls = inp.env.decls ∧
    NameMapTotal inpR.env ∧ NameTablesOK inpR.env ∧
    NamesGrow inp.env inpR.env ∧ NamesKeep inp.env inpR.env ∧ ArenaExtends inp.env.name_keys inpR.env.name_keys ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inpR.env snaps) ∧
    CachedContextOK inpR ∧
    HolderOK inpR.t inpR.env checks1.verdict_known checks1.native ∧
    HolderOK inpR.t inpR.env inpR.base_verdicts.1 inpR.base_verdicts.2 ∧
    (∃ G', StoreInv (staticWorld inpR.t inpR.env inp.context inp.context.known) G' checks1 inpR.env) ∧
    (∀ i ∈ nst2.inds.val, i.d.ty.val < termLen inpR.t.scope ∧ DeclFacts inpR.t inpR.env i.d ∧
      i.d.unsafe_ = u) ∧
    (∀ c ∈ nst2.ctors.val, c.d.ty.val < termLen inpR.t.scope ∧
      (DeclFacts inpR.t inpR.env c.d ∧ c.fields.val ≤ 2 ^ 32) ∧ c.d.unsafe_ = u) ∧
    nst2.inds.val.length ≤ auxrecnames.val.length ∧ (∀ n ∈ auxrecnames.val, RecGood inpR.env n) ∧
    NestedRestoreOK inpR.t nst2 ∧ (∀ p ∈ recmap.val, RecGood inpR.env p.2) ∧
    SpellingRouteTotal inpR ∧ inpR.env.compact_name_intern = none

/-- A nested prefix (`Nested::new`, `replace_ctors`, `set_nested_count`, `recursor_names`) preserves
all framing invariants and propagates literal freedom under `gL` and head closure under `Allow` to the
expanded formers, constructors and `NestedRestoreOKLit` state. -/
theorem nested_prefix_lit {cfg : limits.Config} {u : Bool} {gL : LitGate} {Allow : U32 → Prop} {W0 : Nbe.World} {rows : U32 → Option env.Decl}
    {inp inp1 inp2 inpR : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {nst nst1 nst2 : inductive.Nested} {nested : Usize}
    {auxrecnames : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)} {G : Ghost} {vs : NativeVerdicts}
    {checks checks1 : nbe.Store}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hw : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (env : EnvOK inp.t inp.env inp.context rows)
    (names : NameMapTotal inp.env) (route : SpellingRouteTotal inp) (cache : CachedContextOK inp)
    (holder : HolderOK inp.t inp.env checks.verdict_known checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (hW0 : WorldExtends W0 (staticWorld inp.t inp.env inp.context inp.context.known))
    (store : StoreInv W0 G { checks with native := vs } inp.env)
    (tables : NameTablesOK inp.env) (compact : inp.env.compact_name_intern = none)
    (indsOK : ∀ i ∈ inds.val, DeclFacts inp.t inp.env i.d)
    (ctorsOK : ∀ c ∈ ctors.val, DeclFacts inp.t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32)
    (safeI : ∀ i ∈ inds.val, i.d.unsafe_ = u) (safeC : ∀ c ∈ ctors.val, c.d.unsafe_ = u)
    (len : inds.val.length ≤ recnames.val.length) (good : ∀ rn ∈ recnames.val, RecGood inp.env rn)
    (hRowsNL : ∀ n d, rows n = some d → Allow n →
      ((∃ p ni cs r rf nst' all rs idx, d.kind = .Inductive p ni cs r rf nst' all rs idx) ∨
       (∃ j0 dj p ni cs r rf nst' all rs idx, rows j0 = some dj ∧ Allow j0 ∧
        dj.kind = .Inductive p ni cs r rf nst' all rs idx ∧ n ∈ cs.val)) →
      ∀ r, RawTermDenotes (termCell inp.t.scope) d.ty r → ¬ RawHasLit gL r ∧ ∀ c, RawConstHeadIn c r → Allow c)
    (hRowsInd : ∀ n d p ni cs r rf nst' all rs idx, rows n = some d → Allow n →
      d.kind = .Inductive p ni cs r rf nst' all rs idx → (∀ j ∈ all.val, Allow j) ∧ ∀ c ∈ cs.val, Allow c)
    (hFreshAl : ∀ n, rows n = none → Allow n)
    (hIndsNL : ∀ i ∈ inds.val, ∀ r, RawTermDenotes (termCell inp.t.scope) i.d.ty r →
      ¬ RawHasLit gL r ∧ ∀ c, RawConstHeadIn c r → Allow c)
    (hCtorsNL : ∀ c ∈ ctors.val, ∀ r, RawTermDenotes (termCell inp.t.scope) c.d.ty r →
      ¬ RawHasLit gL r ∧ ∀ c', RawConstHeadIn c' r → Allow c')
    (hnew : inductive.Nested.new inp cfg checks inds ctors = Result.ok (.Ok nst, inp1, checks1))
    (hreplace : inductive.Nested.replace_ctors nst inp1 = Result.ok (.Ok (), nst1, inp2))
    (hcount : inductive.Nested.set_nested_count nst1 nested = Result.ok nst2)
    (hrec : inductive.Nested.recursor_names nst2 inp2 inds recnames = Result.ok (.Ok (auxrecnames, recmap), inpR)) :
    inpR = { inp with t := inpR.t, env := inpR.env } ∧
    inpR.views = inp.views ∧
    TermsGrow inp.t inpR.t ∧ ArenaExtends inp.env.names inpR.env.names ∧
    EnvOK inpR.t inpR.env inpR.context rows ∧
    nbe.Known.new inpR.env inpR.context = nbe.Known.new inp.env inp.context ∧
    inpR.env.decls = inp.env.decls ∧
    NameMapTotal inpR.env ∧ NameTablesOK inpR.env ∧
    NamesGrow inp.env inpR.env ∧ NamesKeep inp.env inpR.env ∧ ArenaExtends inp.env.name_keys inpR.env.name_keys ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inpR.env snaps) ∧
    CachedContextOK inpR ∧
    HolderOK inpR.t inpR.env checks1.verdict_known checks1.native ∧
    HolderOK inpR.t inpR.env inpR.base_verdicts.1 inpR.base_verdicts.2 ∧
    (∃ G', StoreInv (staticWorld inpR.t inpR.env inp.context inp.context.known) G' checks1 inpR.env) ∧
    (∀ i ∈ nst2.inds.val, i.d.ty.val < termLen inpR.t.scope ∧ DeclFacts inpR.t inpR.env i.d ∧
      i.d.unsafe_ = u ∧ ∀ r, RawTermDenotes (termCell inpR.t.scope) i.d.ty r → ¬ RawHasLit gL r) ∧
    (∀ c ∈ nst2.ctors.val, c.d.ty.val < termLen inpR.t.scope ∧
      (DeclFacts inpR.t inpR.env c.d ∧ c.fields.val ≤ 2 ^ 32) ∧ c.d.unsafe_ = u ∧
      (∀ r, RawTermDenotes (termCell inpR.t.scope) c.d.ty r → ¬ RawHasLit gL r) ∧
      ((∀ c0 ∈ ctors.val, c0.d.«partial» = false) → c.d.«partial» = false)) ∧
    nst2.inds.val.length ≤ auxrecnames.val.length ∧ (∀ n ∈ auxrecnames.val, RecGood inpR.env n) ∧
    NestedRestoreOKLit inpR.t gL nst2 ∧ (∀ p ∈ recmap.val, RecGood inpR.env p.2) ∧
    SpellingRouteTotal inpR ∧ inpR.env.compact_name_intern = none ∧ nst2.unsafe_ = u := by
  obtain ⟨pqs, G1, shape1, grow1, ih, checksHolder, vk, store1⟩ :=
    prepareNested (vs := vs) hok hw hi env names route cache holder base hW0 store tables compact indsOK ctorsOK safeI safeC
      (fun n d hr hAl hk r hrt => not_rawBad_iff.mpr (hRowsNL n d hr hAl hk r hrt)) hRowsInd hFreshAl
      (fun i hi r hrt => not_rawBad_iff.mpr (hIndsNL i hi r hrt))
      (fun c hc r hrt => not_rawBad_iff.mpr (hCtorsNL c hc r hrt)) hnew
  have pass1 := NestedInputNames.onlyTerms tables compact shape1
  obtain ⟨hok1, hw1, hi1, hx1, hl1⟩ := grow1 hok hw hi
  have env1 := ih.env
  obtain ⟨grow2, pass2, prior2, _⟩ := replaceCtorsPrepared hreplace ih
  obtain ⟨setFields, setInds⟩ := setNestedCount hcount
  have prior3 : NestedPrepared u gL Allow (∀ c ∈ ctors.val, c.d.«partial» = false) rows nst2 inp2 pqs := by
    let vals := nst2.inds
    have eq : nst2 = { nst1 with inds := vals } := setFields
    have count : vals.val = nst1.inds.val.map (fun d => { d with nested }) := setInds
    rw [eq]
    refine ⟨prior2.store, prior2.level, prior2.inst, prior2.env, prior2.rowsNL, prior2.rowsInd, prior2.freshAllow,
      prior2.tables, prior2.compact, prior2.locals, prior2.safe, prior2.restore, prior2.pqsBad, prior2.mapAllow,
      ?_, prior2.ctors, prior2.memo⟩
    intro i mem
    change i ∈ vals.val at mem
    rw [count] at mem
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
    exact prior2.inds old oldMem
  let pass12 := pass1.trans pass2
  have good2 : ∀ n ∈ recnames.val, RecGood inp2.env n :=
    fun n mem => (good n mem).mono tables.1 pass12.env.tables.1 pass12.env.names
  obtain ⟨shapeR, namesR, countR, recGood, recMapGood⟩ :=
    nestedRecNames hrec prior3.tables prior3.compact len good2
  have frameR : NestedInputNames inp2 inpR := ⟨by rw [shapeR], namesR⟩
  have eqT : inpR.t = inp2.t := by rw [shapeR]
  have growthR : TermsGrow inp2.t inpR.t := by rw [eqT]; exact .refl _
  have final := prior3.advance frameR growthR
  have pass1R := pass2.trans frameR
  have pass := pass1.trans pass1R
  have grow1R := grow2.trans growthR
  have grow := grow1.trans grow1R
  obtain ⟨_, _, _, hx1R, hl1R⟩ := grow1R hok1 hw1 hi1
  obtain ⟨_, _, _, hxR, hlR⟩ := grow hok hw hi
  have views : inpR.views = inp.views := by rw [pass.fields]
  have ctx1 : inp1.context = inp.context := by rw [shape1]
  have ctx : inpR.context = inp.context := by rw [pass.fields]
  have cachedR := pass.cached cache
  have sameKnown : nbe.Known.new inpR.env inpR.context = nbe.Known.new inp.env inp.context := by
    rw [ctx, known_new_nonlive cache.2.1, known_new_nonlive cache.2.1]
  have finalHolder := checksHolder.grow hx1R hl1R (IndexExtends.of_extends pass1R.env.keys)
    (IndexExtends.of_extends pass1R.env.names) pass1R.rowsKept
  have baseSame : inpR.base_verdicts = inp.base_verdicts := by rw [pass.fields]
  have finalBase : HolderOK inpR.t inpR.env inpR.base_verdicts.1 inpR.base_verdicts.2 := by
    rw [baseSame]
    exact base.grow hxR hlR (IndexExtends.of_extends pass.env.keys) (IndexExtends.of_extends pass.env.names) pass.rowsKept
  have worldGrow := staticWorld_extends_grow cache.2.1 (ctx1 ▸ env1) (ctx ▸ final.env)
    hx1R hl1R pass1R.env.names pass1R.env.keys (fun _ _ h => h) (kn := inp.context.known)
  have native : NativeOK (staticWorld inpR.t inpR.env inp.context inp.context.known) ⟨checks1, inp1.env⟩ := by
    have resolution : KnownResolutions inpR.env inp.context inp.context.known := ctx ▸ cachedR.1
    exact (finalHolder _ (vk.symm ▸ resolution.headsAt)).nativeOK_static
  have storeR := StoreInv.env_grow (store1.mono_world_of_native worldGrow native)
    (ctx1 ▸ env1) (ctx ▸ final.env) (fun _ _ h => h)
  refine ⟨pass.fields, views, grow, pass.env.names, final.env, sameKnown, pass.env.declarations.1,
    pass.env.total names, final.tables, pass.env.growth, (fun _ => ⟨final.tables.1, pass.env.names⟩),
    pass.env.keys, pass.env.journaled, cachedR, finalHolder, finalBase, ⟨G1, storeR⟩, ?_, ?_,
    countR, recGood, ⟨pqs, final.restore⟩, recMapGood, pass.route route, final.compact, final.safe⟩
  · intro j mem
    obtain ⟨facts, safe, hnl⟩ := final.inds j mem
    obtain ⟨raw, read, _⟩ := facts.1
    exact ⟨rawTermDenotes_lt final.store.terms.store read, facts, safe, fun r hr => (not_rawBad_iff.mp (hnl r hr)).1⟩
  · intro c mem
    obtain ⟨facts, bound, safe, hnl, hpart⟩ := final.ctors c mem
    obtain ⟨raw, read, _⟩ := facts.1
    exact ⟨rawTermDenotes_lt final.store.terms.store read, ⟨facts, bound⟩, safe,
      (fun r hr => (not_rawBad_iff.mp (hnl r hr)).1), hpart⟩

theorem nestedPrefixFrameAt (u : Bool) : NestedPrefixFrameAt u := by
  intro cfg rows inp inp1 inp2 inpR inds ctors recnames nst nst1 nst2 nested auxrecnames recmap G vs checks checks1
    hok hw hi env names route cache holder base store tables compact indsOK ctorsOK safeI safeC len good
    hnew hreplace hmapping hcount hrec
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, hi', hc',
      a18, a19, ⟨pqs, hr'⟩, a20, a21, a22, _⟩ :=
    nested_prefix_lit (gL := ⟨false, false⟩) (Allow := fun _ => True) (vs := vs)
      hok hw hi env names route cache holder base (.refl _) store tables compact indsOK ctorsOK safeI safeC len good
      (fun _ _ _ _ _ _ _ => ⟨rawHasLit_off, fun _ _ => trivial⟩)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
      (fun _ _ => trivial)
      (fun _ _ _ _ => ⟨rawHasLit_off, fun _ _ => trivial⟩)
      (fun _ _ _ _ => ⟨rawHasLit_off, fun _ _ => trivial⟩)
      hnew hreplace hcount hrec
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    fun i hi => let ⟨h1, h2, h3, _⟩ := hi' i hi; ⟨h1, h2, h3⟩,
    fun c hc => let ⟨h1, h2, h3, _, _⟩ := hc' c hc; ⟨h1, h2, h3⟩,
    a18, a19, ⟨pqs, hr'.toAt⟩, a20, a21, a22⟩

/-! ### Zero-rank template growth and rewind -/

private theorem termsLevelBase {a b : term.Terms} {node : level_ast.Univ} {l : U32}
    (h : term.Terms.level a node = .ok (l, b)) :
    b.scope.base_len = a.scope.base_len := by
  unfold term.Terms.level at h
  unwind h
  cases Result.ok_injective h
  rfl

private theorem levelCopyMaxBase {self : inductive.LevelCopy} {t : term.Terms} {a b : U32}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (h : inductive.LevelCopy.mk_max self t a b = .ok out) :
    out.2.2.scope.base_len = t.scope.base_len := by
  unfold inductive.LevelCopy.mk_max at h
  obtain ⟨⟨b1, k1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨b2, k2⟩, -, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨bz, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr res =>
    cases Result.ok_injective h
    cases bz with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs; cases Result.ok_injective hs
    | true =>
      simp only [↓reduceIte] at hs
      obtain ⟨b3, -, hs⟩ := bind_eq_ok hs
      cases b3 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs; cases Result.ok_injective hs
      | true =>
        simp only [↓reduceIte] at hs
        split at hs <;> (cases Result.ok_injective hs; rfl)
  | inl _ =>
    dsimp only at h
    obtain ⟨bEq, -, h⟩ := bind_eq_ok h
    cases bEq with
    | true => simp only [↓reduceIte] at h; cases Result.ok_injective h; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b3, -, h⟩ := bind_eq_ok h
      cases b3 with
      | true => simp only [↓reduceIte] at h; cases Result.ok_injective h; rfl
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b4, -, h⟩ := bind_eq_ok h
      cases b4 with
      | true => simp only [↓reduceIte] at h; cases Result.ok_injective h; rfl
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨u, -, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      cases s1 with
      | inr res =>
        cases Result.ok_injective h
        cases u with
        | Max x y =>
          dsimp only at hs1
          obtain ⟨b6, -, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · cases Result.ok_injective hs1; rfl
          · obtain ⟨b7, -, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · cases Result.ok_injective hs1; rfl
            · cases Result.ok_injective hs1
        | _ => cases Result.ok_injective hs1
      | inl _ =>
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨u1, -, h⟩ := bind_eq_ok h
        obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
        cases s2 with
        | inr res =>
          cases Result.ok_injective h
          cases u1 with
          | Max x y =>
            dsimp only at hs2
            obtain ⟨b6, -, hs2⟩ := bind_eq_ok hs2
            split at hs2
            · cases Result.ok_injective hs2; rfl
            · obtain ⟨b7, -, hs2⟩ := bind_eq_ok hs2
              split at hs2
              · cases Result.ok_injective hs2; rfl
              · cases Result.ok_injective hs2
          | _ => cases Result.ok_injective hs2
        | inl _ =>
          dsimp only at h
          obtain ⟨b6, -, h⟩ := bind_eq_ok h
          split at h
          · split at h <;> (cases Result.ok_injective h; rfl)
          · obtain ⟨⟨_, _⟩, hlev, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            exact termsLevelBase hlev

private theorem levelCopyIMaxBase {self : inductive.LevelCopy} {t : term.Terms} {a b : U32}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (h : inductive.LevelCopy.mk_imax self t a b = .ok out) :
    out.2.2.scope.base_len = t.scope.base_len := by
  unfold inductive.LevelCopy.mk_imax at h
  unwind h using [termsLevelBase]
  all_goals first | exact levelCopyMaxBase h | (cases Result.ok_injective h; clear_steps; first | rfl | assumption)

private theorem levelCopyBase :
    ∀ self t l (out : (U32 × Bool) × inductive.LevelCopy × term.Terms),
      inductive.LevelCopy.level self t l = .ok out → out.2.2.scope.base_len = t.scope.base_len := by
  partial_induct inductive.LevelCopy.level
  intro loop ih self t l out h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | some _ => cases Result.ok_injective h; rfl
  | none =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨u, -, h⟩ := bind_eq_ok h
    cases u with
    | Zero =>
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; rfl
    | Param _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨o1, _⟩, -, h⟩ := bind_eq_ok h
      cases o1 with
      | none =>
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; rfl
      | some _ =>
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; rfl
    | Succ a =>
      obtain ⟨⟨⟨a1, rep⟩, s1, t1⟩, h1, h⟩ := bind_eq_ok h
      have e1 := ih _ _ _ _ h1
      cases rep with
      | false =>
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact e1
      | true =>
        obtain ⟨⟨_, t2⟩, hlev, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact (termsLevelBase hlev).trans e1
    | Max a b =>
      obtain ⟨⟨⟨a1, ra⟩, s1, t1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨⟨⟨b1, rb⟩, s2, t2⟩, h2, h⟩ := bind_eq_ok h
      have e12 := (ih _ _ _ _ h2).trans (ih _ _ _ _ h1)
      cases ra with
      | true =>
        obtain ⟨⟨_, _, t3⟩, hm, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact (levelCopyMaxBase hm).trans e12
      | false =>
        cases rb with
        | true =>
          obtain ⟨⟨_, _, t3⟩, hm, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact (levelCopyMaxBase hm).trans e12
        | false =>
          obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h; exact e12
    | IMax a b =>
      obtain ⟨⟨⟨a1, ra⟩, s1, t1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨⟨⟨b1, rb⟩, s2, t2⟩, h2, h⟩ := bind_eq_ok h
      have e12 := (ih _ _ _ _ h2).trans (ih _ _ _ _ h1)
      cases ra with
      | true =>
        obtain ⟨⟨_, _, t3⟩, hm, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact (levelCopyIMaxBase hm).trans e12
      | false =>
        cases rb with
        | true =>
          obtain ⟨⟨_, _, t3⟩, hm, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact (levelCopyIMaxBase hm).trans e12
        | false =>
          obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h; exact e12

private theorem levelCopyBase' {self : inductive.LevelCopy} {t : term.Terms} {l : U32}
    {out : (U32 × Bool) × inductive.LevelCopy × term.Terms}
    (h : inductive.LevelCopy.level self t l = .ok out) :
    out.2.2.scope.base_len = t.scope.base_len :=
  levelCopyBase _ _ _ _ h

private abbrev CopyMemo := std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private theorem copyLevelArgsLoopBase (e c c1 : U32) (empty empty1 : Bool)
    (us : smallvec.SmallVec (Array U32 4#usize) U32) (memo : CopyMemo) :
    ∀ iter t copy acc (out : term.Terms × inductive.LevelCopy × alloc.vec.Vec U32),
      inductive.copy_levels.go_loop iter t e copy memo c empty c1 empty1 us acc = .ok out →
      out.1.scope.base_len = t.scope.base_len := by
  partial_induct inductive.copy_levels.go_loop
  intro loop ih iter t copy acc out h
  obtain ⟨⟨item, it⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none => cases Result.ok_injective h; rfl
  | some l =>
    obtain ⟨⟨_, c, t1⟩, hlevel, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact (ih _ _ _ _ _ h).trans (levelCopyBase' hlevel)


private theorem copyLevelArgsBase {e c c1 : U32} {empty empty1 : Bool}
    {us : smallvec.SmallVec (Array U32 4#usize) U32} {memo : CopyMemo}
    {iter t copy acc out}
    (h : inductive.copy_levels.go_loop iter t e copy memo c empty c1 empty1 us acc = .ok out) :
    out.1.scope.base_len = t.scope.base_len :=
  copyLevelArgsLoopBase _ _ _ _ _ _ _ _ _ _ _ _ h

private abbrev CopyResult := U32 × term.Terms × inductive.LevelCopy × CopyMemo

private theorem copyLevelsGoBase :
    ∀ t e copy memo (out : CopyResult),
      inductive.copy_levels.go t e copy memo = .ok out → out.2.1.scope.base_len = t.scope.base_len := by
  partial_induct inductive.copy_levels.go
  intro loop ih t e copy memo out h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | some _ => cases Result.ok_injective h; rfl
  | none =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨nv, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1_base : match s1 with
        | .inl p => p.1.scope.base_len = t.scope.base_len
        | .inr p => p.2.1.scope.base_len = t.scope.base_len := by
      cases nv with
      | «Sort» l =>
        obtain ⟨⟨_, _, t1⟩, hl, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1; exact levelCopyBase' hl
      | Const c empty =>
        obtain ⟨⟨t1, lc, ua⟩, hc, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        cases empty with
        | true =>
          obtain ⟨_, -, hc⟩ := bind_eq_ok hc
          cases Result.ok_injective hc; rfl
        | false =>
          obtain ⟨_, -, hc⟩ := bind_eq_ok hc
          obtain ⟨_, -, hc⟩ := bind_eq_ok hc
          obtain ⟨_, -, hc⟩ := bind_eq_ok hc
          obtain ⟨_, -, hc⟩ := bind_eq_ok hc
          obtain ⟨⟨t2, _, _⟩, hloop, hc⟩ := bind_eq_ok hc
          obtain ⟨_, -, hc⟩ := bind_eq_ok hc
          cases Result.ok_injective hc
          exact copyLevelArgsBase hloop
      | App a b | Lam a b | Pi a b =>
        obtain ⟨⟨_, t1, _, _⟩, h1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, t2, _, _⟩, h2, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact (ih _ _ _ _ _ h2).trans (ih _ _ _ _ _ h1)
      | Let a b c =>
        obtain ⟨⟨_, t1, _, _⟩, h1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, t2, _, _⟩, h2, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, t3, _, _⟩, h3, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact (ih _ _ _ _ _ h3).trans ((ih _ _ _ _ _ h2).trans (ih _ _ _ _ _ h1))
      | Proj _ _ a =>
        obtain ⟨⟨_, t1, _, _⟩, h1, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact ih _ _ _ _ _ h1
      | _ => cases Result.ok_injective hs1; rfl
    cases s1 with
    | inr p => cases Result.ok_injective h; exact hs1_base
    | inl p =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      cases b with
      | true =>
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact hs1_base
      | false =>
        obtain ⟨⟨_, t3⟩, hn, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact (terms_node_base_len hn).trans hs1_base

private theorem copyLevelsBase {a b : term.Terms} {e : U32} {ps ls : Slice U32} {r}
    (h : inductive.copy_levels a e ps ls = .ok (r, b)) :
    b.scope.base_len = a.scope.base_len := by
  unfold inductive.copy_levels at h
  unwind h
  all_goals
    cases Result.ok_injective h
    first | rfl | exact copyLevelsGoBase _ _ _ _ _ (by assumption)

private theorem termsConstantBase {a b : term.Terms} {n out : U32} {levels : Slice U32}
    (h : term.Terms.constant a n levels = .ok (out, b)) :
    b.scope.base_len = a.scope.base_len := by
  unfold term.Terms.constant at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact terms_node_base_len h

private theorem termsAppBase {a b : term.Terms} {f arg out : U32}
    (h : term.Terms.app a f arg = .ok (out, b)) :
    b.scope.base_len = a.scope.base_len :=
  terms_node_base_len h

private theorem termsAppsBase {a b : term.Terms} {f out : U32} {args : Slice U32}
    (h : term.Terms.apps a f args = .ok (out, b)) :
    b.scope.base_len = a.scope.base_len := by
  have preserve : ∀ iter t f (out : U32 × term.Terms), term.Terms.apps_loop iter t f = .ok out →
      out.2.scope.base_len = t.scope.base_len := by
    partial_induct term.Terms.apps_loop
    intro loop ih iter t f out h
    obtain ⟨⟨item, it⟩, _, h⟩ := bind_eq_ok h
    cases item with
    | none => cases Result.ok_injective h; rfl
    | some arg =>
      obtain ⟨⟨f', t'⟩, app, h⟩ := bind_eq_ok h
      exact (ih _ _ _ _ h).trans (termsAppBase app)
  unfold term.Terms.apps at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  exact preserve iter a f _ h

private theorem nestedInstantiateBase {self : inductive.Nested} {inp out : parse.Input}
    {e : U32} {params : Slice U32} {r}
    (h : inductive.Nested.instantiate_params self inp e params = .ok (r, out)) :
    out.t.scope.base_len = inp.t.scope.base_len := by
  have preserve : ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (e : U32) out,
      inductive.Nested.instantiate_params_loop iter inp e = .ok out →
      out.2.t.scope.base_len = inp.t.scope.base_len := by
    partial_induct inductive.Nested.instantiate_params_loop
    intro loop ih iter inp e out h
    unwind h using [terms_subst_base_len]
    all_goals first
      | (cases Result.ok_injective h; base_len_chain)
      | (have next := ih _ _ _ _ h; base_len_chain)
  unfold inductive.Nested.instantiate_params at h
  unwind h
  exact preserve _ _ _ _ h

private theorem bindLoop0Base (self : check.Checker) (e : env.Environment)
    (c : synthetic.Context) (s : nbe.Store) (v : alloc.vec.Vec U32)
    (v1 : alloc.vec.Vec (U32 × Option U32)) (v2 : alloc.vec.Vec (U32 × U32))
    (t1 t2 : table.Table nbe.V) (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool)
    (k : nbe.Known) (cf : limits.Config) (o : Option Bool) (b1 : Bool) (n : nbe.Native) (o1 : Option U32)
    (i2 i3 i4 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool) (i5 : U32)
    (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o2 : Option U32) (b4 : Bool)
    (o3 : Option nbe.Failure) (o4 : Option inductive.Gadgets) (lambda : Bool)
    (first last first1 last1 lo : U32) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)) (t : term.Terms) (body : U32)
      (out : term.Terms × U32),
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 o4 body lambda first last first1 last1 lo = Result.ok out →
      out.1.scope.base_len = t.scope.base_len := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out h
  unwind h using [terms_node_base_len, terms_abstract_range_base_len]
  all_goals first
    | (have next := ih _ _ _ _ h; base_len_chain)
    | base_len_close h

private theorem bindLoop0BaseCall {self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
    i5 v4 threshold region fps keys closures o2 b4 o3 o4 body lam first last first1 last1 lo out}
    (h : check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
      i5 v4 threshold region fps keys closures o2 b4 o3 o4 body lam first last first1 last1 lo = .ok out) :
    out.1.scope.base_len = t.scope.base_len :=
  bindLoop0Base self e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3 i5 v4 threshold region fps keys closures o2 b4 o3 o4 lam first last first1 last1 lo iter t body out h

private theorem bindLoop1Base (self : check.Checker) (e : env.Environment)
    (c : synthetic.Context) (s : nbe.Store) (v : alloc.vec.Vec U32)
    (v1 : alloc.vec.Vec (U32 × Option U32)) (v2 : alloc.vec.Vec (U32 × U32))
    (t1 t2 : table.Table nbe.V) (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool)
    (k : nbe.Known) (cf : limits.Config) (o : Option Bool) (b1 : Bool) (n : nbe.Native) (o1 : Option U32)
    (i2 i3 i4 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool) (i5 : U32)
    (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o2 : Option U32) (b4 : Bool)
    (o3 : Option nbe.Failure) (lambda : Bool) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)) (t : term.Terms) (body : U32)
      (out : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 threshold region fps keys closures o2 b4 o3 body lambda = Result.ok out →
      out.1.scope.base_len = t.scope.base_len := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out h
  unwind h using [terms_node_base_len, terms_abstract_free_base_len]
  all_goals first
    | (have next := ih _ _ _ _ h; base_len_chain)
    | base_len_close h
    | simp [fail] at h

private theorem bindLoop1BaseCall {self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
    i5 v4 threshold region fps keys closures o2 b4 o3 body lam out}
    (h : check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3
      i5 v4 threshold region fps keys closures o2 b4 o3 body lam = .ok out) :
    out.1.scope.base_len = t.scope.base_len :=
  bindLoop1Base self e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i2 i3 i4 b2 a b3 i5 v4 threshold region fps keys closures o2 b4 o3 lam iter t body out h

private theorem checkerBindBase {ck ck' : check.Checker} {vars : Slice U32} {body res : U32}
    {lam : Bool} (h : check.Checker.bind ck vars body lam = .ok (res, ck')) :
    ck'.en.t.scope.base_len = ck.en.t.scope.base_len := by
  unfold check.Checker.bind at h
  simp only [lift, bind_ok] at h
  unwind h using [terms_abstract_range_base_len, bindLoop0BaseCall, bindLoop1BaseCall]
  all_goals base_len_close h

private theorem nestedBindBase {nst : inductive.Nested} {inp out : parse.Input} {e r : U32}
    {lam : Bool} (h : inductive.Nested.bind nst inp e lam = .ok (r, out)) :
    out.t.scope.base_len = inp.t.scope.base_len := by
  unfold inductive.Nested.bind at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨t, _⟩, take, h⟩ := bind_eq_ok h
  cases take_terms take
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨ck, make, h⟩ := bind_eq_ok h
  have terms := checker_new_terms make
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨en, init, h⟩ := bind_eq_ok h
  unfold nbe.Engine.initialize_locals at init
  obtain ⟨_, _, init⟩ := bind_eq_ok init
  obtain ⟨_, _, init⟩ := bind_eq_ok init
  cases Result.ok_injective init
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, bound⟩, bind, h⟩ := bind_eq_ok h
  have keep := checkerBindBase bind
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at h
  cases Result.ok_injective h
  exact keep.trans (congrArg (fun t => t.scope.base_len) terms)

private theorem freshLocalNameSome {self next : inductive.Nested} {len : Usize} {r}
    (loc : self.local_names.isSome)
    (h : inductive.Nested.fresh_local_name self len = .ok (r, next)) :
    next.local_names.isSome ∧ r ≠ .Ok none ∧ next = { self with local_names := next.local_names } := by
  unfold inductive.Nested.fresh_local_name core.option.Option.as_mut at h
  cases hs : self.local_names with
  | none => simp [hs] at loc
  | some ix =>
    simp only [hs, bind_ok] at h
    unwind h
    all_goals
      cases Result.ok_injective h
      exact ⟨rfl, by simp, rfl⟩

private theorem auxCtorTemplateGrowth {self next : inductive.Nested} {inp out : parse.Input}
    {j aux : U32} {idx : Usize} {cn an : U32} {us params : Slice U32}
    {rows : U32 → Option env.Decl} {pqs : List (U32 × RawTerm)}
    (envOK : EnvOK inp.t inp.env inp.context rows)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hw : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (restorable : NestedRestoreAt inp.t.scope self pqs) (loc : self.local_names.isSome)
    (levels : ∀ l ∈ us.val, l.val < arenaLen inp.t.u.levels)
    (scopedArgs : ∀ p ∈ params.val, RawScoped inp.t.scope p (paramsF pqs))
    (h : inductive.Nested.add_auxiliary_ctor self inp j aux idx cn us params = .ok (.Ok an, next, out)) :
    out = { inp with t := out.t } ∧ TermsGrow inp.t out.t ∧ out.t.scope.base_len = inp.t.scope.base_len ∧
      next.local_names.isSome ∧
      ∃ (ctor : inductive.Ctor) (m : alloc.vec.Vec (U32 × U32 × U32)),
        next = { self with ctors := next.ctors, ctor_mapping := m, local_names := next.local_names } ∧
        next.ctors.val = self.ctors.val ++ [ctor] ∧ TermClosed out.t ctor.d.ty := by
  unfold inductive.Nested.add_auxiliary_ctor at h
  obtain ⟨entry, read, h⟩ := bind_eq_ok h
  cases entry with
  | Err err => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok d =>
    have row := (env_get_rows envOK.table cn d).mp read
    obtain ⟨cd, cloned, h⟩ := bind_eq_ok h
    have same := decl_clone_eq cloned
    subst cd
    iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, self1⟩, fresh, h⟩ := bind_eq_ok h
    obtain ⟨loc1, noNone, selfFields⟩ := freshLocalNameSome loc fresh
    have restore0 : NestedRestoreAt inp.t.scope self1 pqs := by
      rw [selfFields]
      exact restorable
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok value =>
      cases value with
      | none => exact (noNone rfl).elim
      | some nm =>
        obtain ⟨_, choose, h⟩ := bind_eq_ok h
        cases Result.ok_injective choose
        obtain ⟨⟨copied, t⟩, copyCall, h⟩ := bind_eq_ok h
        cases copied with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok ty =>
          obtain ⟨growCopy, copiedScoped⟩ := copyLevelsScoped hok hw hi levels
            (RawScoped.of_closed (envOK.tyClosed cn d row) (.refl _)) copyCall
          obtain ⟨hok1, _, _, hx1, _⟩ := growCopy hok hw hi
          obtain ⟨⟨prepared, inp1⟩, instantiate, h⟩ := bind_eq_ok h
          cases prepared with
          | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
          | Ok applied =>
            obtain ⟨instStep, instScope⟩ := nestedInstantiateScoped hok1 copiedScoped
              (fun p mem => (scopedArgs p mem).mono hx1 (fun _ x => x)) instantiate
            obtain ⟨⟨cty, inp2⟩, bindCall, h⟩ := bind_eq_ok h
            have restore1 := restore0.mono (hx1.trans instStep.grow.2.1)
            obtain ⟨bindStep, closed⟩ := nested_bind_ok instStep.grow.1 restore1 instScope bindCall
            obtain ⟨arity, _, h⟩ := bind_eq_ok h
            have growth := growCopy.trans (instStep.grow.termsGrow.trans bindStep.grow.termsGrow)
            split at h
            · obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases (Prod.mk.inj (Result.ok_injective h)).1
            · obtain ⟨ps, _, h⟩ := bind_eq_ok h
              obtain ⟨fields, _, h⟩ := bind_eq_ok h
              obtain ⟨ctors, push, h⟩ := bind_eq_ok h
              obtain ⟨mapping, _, h⟩ := bind_eq_ok h
              let ctor : inductive.Ctor :=
                { d := {
                    «name» := nm
                    params := ps
                    ty := cty
                    kind := .Axiom
                    unsafe_ := self1.unsafe_
                    «partial» := false
                    identity := none }
                  induct := aux
                  index := idx
                  params := self1.np
                  fields }
              change alloc.vec.Vec.push self1.ctors ctor = .ok ctors at push
              have appended := Layered.Nbe.vec_push push
              have eq := congrArg inductive.Nested.ctors selfFields
              change self1.ctors = self.ctors at eq
              rw [eq] at appended
              have shape : inp2 = { inp with t := inp2.t } := by rw [bindStep.1, instStep.1]
              cases Result.ok_injective h
              have baseLen := (nestedBindBase bindCall).trans
                ((nestedInstantiateBase instantiate).trans (copyLevelsBase copyCall))
              exact ⟨shape, growth, baseLen, loc1, ctor, mapping, by rw [selfFields], appended,
                termClosed_of_scoped closed⟩

private structure TemplatePrepared (rows : U32 → Option env.Decl) (nst : inductive.Nested)
    (inp : parse.Input) (pqs : List (U32 × RawTerm)) : Prop where
  store : StoreOK inp.t.u.levels inp.t.scope
  level : LevelArenaWF inp.t.u.levels
  inst : InstOK inp.t
  env : EnvOK inp.t inp.env inp.context rows
  locals : nst.local_names.isSome
  restore : NestedRestoreAt inp.t.scope nst pqs
  ctors : ∀ c ∈ nst.ctors.val, TermClosed inp.t c.d.ty
  memo : CopyExprMemoOK inp.t.scope (paramsF pqs) nst.replaced

private theorem TemplatePrepared.advance {rows self inp out pqs}
    (prior : TemplatePrepared rows self inp pqs)
    (shape : out = { inp with t := out.t }) (grow : TermsGrow inp.t out.t) :
    TemplatePrepared rows self out pqs := by
  obtain ⟨hok, hw, hi, hx, hl⟩ := grow prior.store prior.level prior.inst
  have env' : EnvOK out.t out.env out.context rows := by
    have sameEnv : out.env = inp.env := by rw [shape]
    have sameContext : out.context = inp.context := by rw [shape]
    rw [sameEnv, sameContext]
    exact prior.env.grow hx prior.level.mem hw.mem hl
  exact ⟨hok, hw, hi, env', prior.locals, prior.restore.mono hx,
    fun c hc => termClosed_mono (prior.ctors c hc) hx, prior.memo.mono hx⟩

private theorem auxCtorTemplateLoopGrowth (us params : Slice U32) (j aux : U32)
    (rows : U32 → Option env.Decl) (pqs : List (U32 × RawTerm)) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (self : inductive.Nested) (inp : parse.Input) (names : alloc.vec.Vec U32) r,
      inductive.Nested.add_auxiliary_loop us params it self inp j aux names = .ok r →
      ∀ next out more, r = .inl (next, out, more) →
      TemplatePrepared rows self inp pqs →
      (∀ l ∈ us.val, l.val < arenaLen inp.t.u.levels) →
      (∀ p ∈ params.val, RawScoped inp.t.scope p (paramsF pqs)) →
      out = { inp with t := out.t } ∧ TermsGrow inp.t out.t ∧
        out.t.scope.base_len = inp.t.scope.base_len ∧
        TemplatePrepared rows next out pqs ∧ self.ctors.val <+: next.ctors.val := by
  partial_induct inductive.Nested.add_auxiliary_loop
  intro loop ih it self inp names r h next out more success prior levels scopedArgs
  subst r
  obtain ⟨⟨item, it1⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none => cases Result.ok_injective h; exact ⟨rfl, .refl _, rfl, prior, List.prefix_refl _⟩
  | some item =>
    obtain ⟨idx, cn⟩ := item
    obtain ⟨⟨rs, self1, inp1⟩, ctorCall, h⟩ := bind_eq_ok h
    cases rs with
    | Err _ => cases Result.ok_injective h
    | Ok added =>
      obtain ⟨eq, grow, base1, loc1, ctor, map, fields, appended, typed⟩ :=
        auxCtorTemplateGrowth prior.env prior.store prior.level prior.inst prior.restore prior.locals
          levels scopedArgs ctorCall
      have prior1 := prior.advance eq grow
      have next1 : TemplatePrepared rows self1 inp1 pqs := by
        refine ⟨prior1.store, prior1.level, prior1.inst, prior1.env, loc1, ?_, ?_, ?_⟩
        · rw [fields]; exact prior1.restore
        · intro c mem
          rw [appended, List.mem_append, List.mem_singleton] at mem
          rcases mem with mem | rfl
          · exact prior1.ctors c mem
          · exact typed
        · rw [fields]; exact prior1.memo
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, _, hx, hl⟩ := grow prior.store prior.level prior.inst
      obtain ⟨eq2, grow2, base2, next2, pre⟩ := ih _ _ _ _ _ h _ _ _ rfl next1
        (fun l mem => (levels l mem).trans_le (arenaLen_le_of_extends prior.level.mem prior1.level.mem hl))
        (fun p mem => (scopedArgs p mem).mono hx (fun _ x => x))
      exact ⟨by rw [eq2, eq], grow.trans grow2, base2.trans base1, next2, (show self.ctors.val <+: self1.ctors.val from ⟨[ctor], appended.symm⟩).trans pre⟩

private theorem auxNameTemplateStep {self next : inductive.Nested} {inp out : parse.Input}
    {j aux : U32} (loc : self.local_names.isSome)
    (h : inductive.Nested.auxiliary_name self inp j = .ok (.Ok aux, next, out)) :
    out = inp ∧ next.local_names.isSome ∧ next = { self with local_names := next.local_names } := by
  unfold inductive.Nested.auxiliary_name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨value, intermediate⟩, fresh, h⟩ := bind_eq_ok h
  obtain ⟨loc', noNone, fields⟩ := freshLocalNameSome loc fresh
  cases value with
  | Err err => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok result =>
    cases result with
    | none => exact (noNone rfl).elim
    | some nm => cases Result.ok_injective h; exact ⟨rfl, loc', fields⟩

private theorem TemplatePrepared.withMap {rows self inp pqs} {aux nested : U32}
    {mapping : alloc.vec.Vec (U32 × U32)}
    (prior : TemplatePrepared rows self inp pqs)
    (push : alloc.vec.Vec.push self.mapping (aux, nested) = .ok mapping)
    (hnested : RawScoped inp.t.scope nested (paramsF pqs)) :
    TemplatePrepared rows { self with mapping } inp pqs := by
  obtain ⟨len, opened, tele, before⟩ := prior.restore
  refine { prior with restore := ⟨len, opened, tele, ?_⟩ }
  intro p mem
  change p ∈ mapping.val at mem
  rw [Layered.Nbe.vec_push push, List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | rfl
  · exact before p mem
  · exact hnested

private theorem addAuxTemplateGrowth {self next : inductive.Nested} {inp out : parse.Input} {j aux : U32}
    {us params : Slice U32} {rows : U32 → Option env.Decl} {pqs : List (U32 × RawTerm)}
    (prior : TemplatePrepared rows self inp pqs)
    (levels : ∀ l ∈ us.val, l.val < arenaLen inp.t.u.levels)
    (scopedArgs : ∀ p ∈ params.val, RawScoped inp.t.scope p (paramsF pqs))
    (h : inductive.Nested.add_auxiliary self inp j us params = .ok (.Ok aux, next, out)) :
    out = { inp with t := out.t } ∧ TermsGrow inp.t out.t ∧
      out.t.scope.base_len = inp.t.scope.base_len ∧
      TemplatePrepared rows next out pqs ∧ self.ctors.val <+: next.ctors.val := by
  unfold inductive.Nested.add_auxiliary at h
  obtain ⟨entry, get, h⟩ := bind_eq_ok h
  cases entry with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok d =>
    have row := (env_get_rows prior.env.table j d).mp get
    obtain ⟨copy, cloned, h⟩ := bind_eq_ok h
    have same := decl_clone_eq cloned
    subst copy
    split at h
    · obtain ⟨⟨r, self1, inp1⟩, named, h⟩ := bind_eq_ok h
      cases r with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok n =>
        obtain ⟨inputEq, loc1, selfFields⟩ := auxNameTemplateStep prior.locals named
        subst inp1
        have prior1 : TemplatePrepared rows self1 inp pqs := by
          refine ⟨prior.store, prior.level, prior.inst, prior.env, loc1, ?_, ?_, ?_⟩
          · rw [selfFields]; exact prior.restore
          · rw [selfFields]; exact prior.ctors
          · rw [selfFields]; exact prior.memo
        obtain ⟨⟨head, tHead⟩, const, h⟩ := bind_eq_ok h
        obtain ⟨growHead, rawHead⟩ := constantScoped (F := paramsF pqs) prior1.store const
        obtain ⟨⟨nested, t1⟩, apps, h⟩ := bind_eq_ok h
        obtain ⟨growApp, rawApp⟩ := appsScoped growHead.1 rawHead
          (fun p mem => (scopedArgs p mem).mono growHead.2.1 (fun _ x => x)) apps
        obtain ⟨mapping, push, h⟩ := bind_eq_ok h
        have grow1 := growHead.trans growApp
        have priorApp0 := prior1.advance (out := { inp with t := t1 }) rfl grow1.termsGrow
        have priorApp := priorApp0.withMap push rawApp
        have level1 := ScopeOnly.u grow1.2.2
        have oldScoped : RawScoped t1.scope d.ty (paramsF pqs) :=
          RawScoped.of_closed (prior.env.tyClosed j d row) grow1.2.1
        obtain ⟨⟨copied, t2⟩, copyCall, h⟩ := bind_eq_ok h
        cases copied with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok applied =>
          obtain ⟨growCopy, copiedScope⟩ := copyLevelsScoped priorApp.store priorApp.level priorApp.inst
            (by rwa [level1]) oldScoped copyCall
          obtain ⟨hok2, _, _, hx2, _⟩ := growCopy priorApp.store priorApp.level priorApp.inst
          obtain ⟨⟨prepared, inp2⟩, instantiate, h⟩ := bind_eq_ok h
          cases prepared with
          | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
          | Ok prepared =>
            obtain ⟨instStep, instScope⟩ := nestedInstantiateScoped hok2 copiedScope
              (fun p mem => (scopedArgs p mem).mono (grow1.2.1.trans hx2) (fun _ x => x)) instantiate
            obtain ⟨⟨ty, inp3⟩, binder, h⟩ := bind_eq_ok h
            have restore1 := priorApp.restore.mono (hx2.trans instStep.grow.2.1)
            obtain ⟨bindStep, _⟩ := nested_bind_ok instStep.grow.1 restore1 instScope binder
            have fields3 : inp3 = { inp with t := inp3.t } := by rw [bindStep.1, instStep.1]
            have grow3 := growCopy.trans (instStep.grow.termsGrow.trans bindStep.grow.termsGrow)
            have prior3 := priorApp.advance (out := inp3) (by rw [fields3]) grow3
            have allTerms := grow1.termsGrow.trans grow3
            obtain ⟨_, hw3, _, hx3, hl3⟩ := allTerms prior.store prior.level prior.inst
            iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨result, auxCtors, h⟩ := bind_eq_ok h
            cases result with
            | inr err =>
              obtain ⟨error, equal⟩ := auxCtorLoopError _ _ _ _ _ _ _ _ _ auxCtors _ rfl
              cases Result.ok_injective h
              cases equal
            | inl built =>
              obtain ⟨self2, inp4, auxctors⟩ := built
              obtain ⟨eq4, grow4, base4, prior4, ctorPrefix⟩ :=
                auxCtorTemplateLoopGrowth us params j n rows pqs _ _ _ _ _ auxCtors _ _ _ rfl prior3
                  (fun l mem => (levels l mem).trans_le (arenaLen_le_of_extends prior.level.mem hw3.mem hl3))
                  (fun p mem => (scopedArgs p mem).mono hx3 (fun _ x => x))
              iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              have base1 := (termsAppsBase apps).trans (termsConstantBase const)
              have base3 := (nestedBindBase binder).trans
                ((nestedInstantiateBase instantiate).trans (copyLevelsBase copyCall))
              refine ⟨by rw [eq4, fields3], allTerms.trans grow4, base4.trans (base3.trans base1),
                ⟨prior4.store, prior4.level, prior4.inst, prior4.env, prior4.locals, prior4.restore,
                  prior4.ctors, prior4.memo⟩, ?_⟩
              have oldCtors := congrArg inductive.Nested.ctors selfFields
              change self1.ctors = self.ctors at oldCtors
              rwa [oldCtors] at ctorPrefix
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1

private def InputTermsOnly (a b : parse.Input) : Prop :=
  b = { a with t := b.t }

private theorem InputTermsOnly.trans {a b c : parse.Input} (h : InputTermsOnly a b) (h' : InputTermsOnly b c) :
    InputTermsOnly a c := by
  unfold InputTermsOnly at *
  rw [h', h]

private theorem InputTermsOnly.before {a b : parse.Input} {t : term.Terms} (h : InputTermsOnly { a with t } b) :
    InputTermsOnly a b :=
  InputTermsOnly.trans (a := a) (b := { a with t }) rfl h

private theorem TemplatePrepared.withMemo {rows self inp pqs} {k v : U32} {memo : CopyExprMemo} {old}
    (prior : TemplatePrepared rows self inp pqs) (value : RawScoped inp.t.scope v (paramsF pqs))
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher self.replaced k v = .ok (old, memo)) :
    TemplatePrepared rows { self with replaced := memo } inp pqs :=
  { prior with memo := prior.memo.insert value h }


private theorem TemplatePrepared.terms {rows self inp pqs} {t : term.Terms}
    (prior : TemplatePrepared rows self inp pqs) (grow : TermsGrow inp.t t) :
    TemplatePrepared rows self { inp with t } pqs :=
  prior.advance rfl grow

private theorem replaceUncachedLoopTemplatePrepared (e f n : U32) (empty : Bool) (np : Usize) (f1 n1 : U32)
    (empty1 : Bool) (np1 : Usize) (args : small_args.Arguments) (d : alloc.sync.Arc env.Decl)
    (all : alloc.vec.Vec U32) (i : U32) (v : alloc.vec.Vec U32) (i1 : U32) (i2 i3 : Usize) (v1 : alloc.vec.Vec U32)
    (b b1 : Bool) (i4 : Usize) (i5 i6 : U32) (b2 b3 : Bool) (o : Option (alloc.sync.Arc env.Identity))
    (us : smallvec.SmallVec (Array U32 4#usize) U32) (nested : U32) (rows : U32 → Option env.Decl) (pqs : List (U32 × RawTerm)) :
    ∀ (self : inductive.Nested) (input : parse.Input) (result : Option U32) («at» : Usize) (out : NestedReplaceResult),
      inductive.Nested.replace_uncached_loop self input e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
        b b1 i4 i5 i6 b2 b3 o us nested result «at» = .ok out →
      ∀ value, out.1 = .Ok value →
      TemplatePrepared rows self input pqs →
      ArgsOK args → (∀ p ∈ argsVal args, RawScoped input.t.scope p (paramsF pqs)) →
      (∀ l ∈ us.data.val, l.val < arenaLen input.t.u.levels) →
      (∀ r, result = some r → RawScoped input.t.scope r (paramsF pqs)) →
      TermsGrow input.t out.2.2.t ∧ InputTermsOnly input out.2.2 ∧
      out.2.2.t.scope.base_len = input.t.scope.base_len ∧
      TemplatePrepared rows out.2.1 out.2.2 pqs ∧ RawScoped out.2.2.t.scope value (paramsF pqs) := by
  partial_induct inductive.Nested.replace_uncached_loop
  intro loop ih self inp current atIndex out run value success ready argOK scopedArgs lvlBound currentValid
  dsimp only at run
  obtain ⟨step, branch, run⟩ := bind_eq_ok run
  split at branch
  · obtain ⟨j, _, branch⟩ := bind_eq_ok branch
    obtain ⟨levels, readLv, branch⟩ := bind_eq_ok branch
    obtain ⟨view, readArgs, branch⟩ := bind_eq_ok branch
    obtain ⟨params, front, branch⟩ := bind_eq_ok branch
    have paramScope : ∀ p ∈ params.val, RawScoped inp.t.scope p (paramsF pqs) :=
      fun p mem => scopedArgs p (by rw [← args_deref argOK readArgs]; exact slice_index_to_mem front p mem)
    have lvOK : ∀ l ∈ levels.val, l.val < arenaLen inp.t.u.levels := by
      rwa [smallvec_deref_val readLv]
    obtain ⟨⟨r, self1, inp1⟩, auxCall, branch⟩ := bind_eq_ok branch
    cases r with
    | Err code =>
      cases Result.ok_injective branch
      cases Result.ok_injective run
      cases success
    | Ok aux =>
      obtain ⟨frame1, grow1, base1, ready1, _⟩ := addAuxTemplateGrowth ready lvOK paramScope auxCall
      obtain ⟨hok1, hw1, hi1, hx1, hl1⟩ := grow1 ready.store ready.level ready.inst
      obtain ⟨⟨self2, inp2, result2⟩, select, branch⟩ := bind_eq_ok branch
      have ⟨fields2, selfEq, grow2, base2, resultScoped⟩ :
          inp2 = { inp1 with t := inp2.t } ∧ self2 = self1 ∧ TermsGrow inp1.t inp2.t ∧
          inp2.t.scope.base_len = inp1.t.scope.base_len ∧
          ∀ v, result2 = some v → RawScoped inp2.t.scope v (paramsF pqs) := by
        split at select
        · obtain ⟨⟨head, t1⟩, constant, select⟩ := bind_eq_ok select
          obtain ⟨scope1, scopedHead⟩ := constantScoped (F := paramsF pqs) hok1 constant
          obtain ⟨⟨applied, t2⟩, firstApps, select⟩ := bind_eq_ok select
          obtain ⟨scope2, scopedApps⟩ := appsScoped scope1.1 scopedHead (by
            intro p mem
            rw [vec_deref_val] at mem
            exact (ready1.restore.paramsScoped p mem).mono scope1.2.1 (fun _ x => x)) firstApps
          obtain ⟨view, read, select⟩ := bind_eq_ok select
          obtain ⟨rest, suffix, select⟩ := bind_eq_ok select
          obtain ⟨⟨r, final⟩, lastApps, select⟩ := bind_eq_ok select
          have both := scope1.trans scope2
          obtain ⟨scope3, lastScoped⟩ := appsScoped scope2.1 scopedApps
            (fun p mem => (scopedArgs p (by rw [← args_deref argOK read]; exact slice_index_from_mem suffix p mem)).mono
              (hx1.trans both.2.1) (fun _ x => x)) lastApps
          cases Result.ok_injective select
          exact ⟨rfl, rfl, (both.trans scope3).termsGrow,
            (termsAppsBase lastApps).trans ((termsAppsBase firstApps).trans (termsConstantBase constant)),
            fun v h => Option.some.inj h ▸ lastScoped⟩
        · cases Result.ok_injective select
          exact ⟨rfl, rfl, .refl _, rfl, fun v h => (currentValid v h).mono hx1 (fun _ x => x)⟩
      simp only [lift, bind_ok] at branch
      cases Result.ok_injective branch
      have frame2 : InputTermsOnly inp1 inp2 := fields2
      have ready2 := ready1.advance frame2 grow2
      have both := grow1.trans grow2
      obtain ⟨_, hw2, _, hx2, hl2⟩ := both ready.store ready.level ready.inst
      obtain ⟨grow3, frame3, base3, ready3, result3⟩ := ih _ _ _ _ _ run _ success (selfEq.symm ▸ ready2)
        argOK (fun p mem => (scopedArgs _ mem).mono hx2 (fun _ x => x))
        (fun l mem => (lvlBound l mem).trans_le (arenaLen_le_of_extends ready.level.mem hw2.mem hl2)) resultScoped
      exact ⟨both.trans grow3, (InputTermsOnly.trans frame1 frame2).trans frame3,
        base3.trans (base2.trans base1), ready3, result3⟩
  · obtain ⟨r, choose, branch⟩ := bind_eq_ok branch
    cases Result.ok_injective branch
    cases Result.ok_injective run
    unfold core.option.Option.ok_or_else at choose
    cases current with
    | none =>
      obtain ⟨_, _, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      cases success
    | some prev =>
      cases Result.ok_injective choose
      cases core.result.Result.Ok.inj success
      exact ⟨.refl _, rfl, rfl, ready, currentValid _ rfl⟩


private structure TemplateReplacePost (rows : U32 → Option env.Decl) (pqs : List (U32 × RawTerm))
    (inp out : parse.Input) (nst : inductive.Nested) (value : U32) : Prop where
  growth : TermsGrow inp.t out.t
  fields : InputTermsOnly inp out
  base : out.t.scope.base_len = inp.t.scope.base_len
  state : TemplatePrepared rows nst out pqs
  result : RawScoped out.t.scope value (paramsF pqs)

private theorem TemplateReplacePost.trans {rows pqs a b c nst1 nst2 v1 v2}
    (ab : TemplateReplacePost rows pqs a b nst1 v1) (bc : TemplateReplacePost rows pqs b c nst2 v2) :
    TemplateReplacePost rows pqs a c nst2 v2 :=
  ⟨ab.growth.trans bc.growth, ab.fields.trans bc.fields, bc.base.trans ab.base, bc.state, bc.result⟩

private theorem TemplatePrepared.node {rows self inp pqs} {t : term.Terms}
    {node : expr_ast.Node} {out : U32} {raw : RawTerm}
    (prior : TemplatePrepared rows self inp pqs)
    (view : RawOfNode (termCell inp.t.scope) node raw)
    (free : ∀ i, FreeIn i raw → paramsF pqs i.val)
    (h : term.Terms.node inp.t node = .ok (out, t)) :
    TemplateReplacePost rows pqs inp { inp with t } self out := by
  obtain ⟨grow, scopedResult⟩ := nestedNodeScoped prior.store view free h
  exact ⟨grow.termsGrow, rfl, terms_node_base_len h, prior.terms grow.termsGrow, scopedResult⟩

private def TemplateReplaceSpec (rows : U32 → Option env.Decl) (pqs : List (U32 × RawTerm))
    (fn : inductive.Nested → parse.Input → U32 → Result NestedReplaceResult) : Prop :=
  ∀ self inp e out, fn self inp e = .ok out →
    ∀ result, out.1 = .Ok result →
    TemplatePrepared rows self inp pqs → RawScoped inp.t.scope e (paramsF pqs) →
    TemplateReplacePost rows pqs inp out.2.2 out.2.1 result

private theorem replaceBinaryTemplatePrepared {rows pqs}
    {replace : inductive.Nested → parse.Input → U32 → Result NestedReplaceResult}
    (ih : TemplateReplaceSpec rows pqs replace) (mk : U32 → U32 → expr_ast.Node) (mkRaw : RawTerm → RawTerm → RawTerm)
    (node : ∀ nodes a b ra rb, RawTermDenotes nodes a ra → RawTermDenotes nodes b rb →
      RawOfNode nodes (mk a b) (mkRaw ra rb))
    (frees : ∀ i ra rb, FreeIn i (mkRaw ra rb) → FreeIn i ra ∨ FreeIn i rb)
    {self : inductive.Nested} {inp : parse.Input} {a b : U32} {out : NestedReplaceResult}
    (run : (do
      let (r, self1, input1) ← replace self inp a
      match r with
      | .Ok val =>
        let (r1, self2, input2) ← replace self1 input1 b
        match r1 with
        | .Ok val1 =>
          let (i, t) ← term.Terms.node input2.t (mk val val1)
          Result.ok (core.result.Result.Ok i, self2, { input2 with t })
        | .Err _ => Result.ok (r1, self2, input2)
      | .Err _ => Result.ok (r, self1, input1)) = .ok out)
    (value : U32) (success : out.1 = .Ok value)
    (prior : TemplatePrepared rows self inp pqs)
    (ha : RawScoped inp.t.scope a (paramsF pqs)) (hb : RawScoped inp.t.scope b (paramsF pqs)) :
    TemplateReplacePost rows pqs inp out.2.2 out.2.1 value := by
  obtain ⟨⟨r1, state1, inp1⟩, step1, run⟩ := bind_eq_ok run
  cases r1 with
  | Err err => cases Result.ok_injective run; cases success
  | Ok val1 =>
    have before := ih _ _ _ _ step1 _ rfl prior ha
    obtain ⟨_, _, _, hx1, _⟩ := before.growth prior.store prior.level prior.inst
    obtain ⟨⟨r2, state2, inp2⟩, step2, run⟩ := bind_eq_ok run
    cases r2 with
    | Err err => cases Result.ok_injective run; cases success
    | Ok val2 =>
      have after := ih _ _ _ _ step2 _ rfl before.state (hb.mono hx1 (fun _ x => x))
      obtain ⟨_, _, _, hx2, _⟩ := after.growth before.state.store before.state.level before.state.inst
      obtain ⟨⟨i, t⟩, build, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      cases core.result.Result.Ok.inj success
      obtain ⟨ra, hrawA, freeA⟩ := before.result
      obtain ⟨rb, hrawB, freeB⟩ := after.result
      have rebuilt := after.state.node (node _ _ _ _ _ (hrawA.mono hx2.cells) hrawB)
        (fun j occurs => (frees _ _ _ occurs).elim (freeA j) (freeB j)) build
      exact (before.trans after).trans rebuilt


private theorem nestedReplaceTemplatePrepared (rows : U32 → Option env.Decl) (pqs : List (U32 × RawTerm)) :
    TemplateReplaceSpec rows pqs inductive.Nested.replace := by
  refine inductive.Nested.replace.fixpoint_induct
    (TemplateReplaceSpec rows pqs) (TemplateReplaceSpec rows pqs)
    (by unfold TemplateReplaceSpec; admissible_call_eq_ok)
    (by unfold TemplateReplaceSpec; admissible_call_eq_ok) ?_ ?_
  · intro uncached ih self inp e out run result success prior source
    obtain ⟨cached, lookup, run⟩ := bind_eq_ok run
    cases cached with
    | some value =>
      cases Result.ok_injective run
      cases core.result.Result.Ok.inj success
      exact ⟨.refl _, rfl, rfl, prior,
        prior.memo _ _ (hashmap_get_mem_u32 lookup)⟩
    | none =>
      obtain ⟨⟨answer, self1, inp1⟩, actual, run⟩ := bind_eq_ok run
      cases answer with
      | Err _ =>
        cases Result.ok_injective run
        cases success
      | Ok v =>
        have post := ih _ _ _ _ actual _ rfl prior source
        obtain ⟨⟨_, _⟩, insert, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        cases core.result.Result.Ok.inj success
        exact ⟨post.growth, post.fields, post.base, post.state.withMemo post.result insert, post.result⟩
  · intro replace ih self inp e out run result success prior source
    obtain ⟨hit, hhit, run⟩ := bind_eq_ok run
    cases hit with
    | none =>
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
      obtain ⟨view, read, run⟩ := bind_eq_ok run
      cases view with
      | App a b | Lam a b | Pi a b =>
        obtain ⟨raw, decoded, freeness⟩ := source
        obtain ⟨cell, readCell⟩ := rawTermDenotes_cell decoded
        cases view_node_cell prior.store.terms.store.packed prior.store.terms.store.extra read readCell
        obtain ⟨ra, rb, rfl, hA, hB⟩ := raw_inv readCell decoded
        have ha : RawScoped inp.t.scope a (paramsF pqs) := ⟨_, hA, fun j occ => freeness j (.inl occ)⟩
        have hb : RawScoped inp.t.scope b (paramsF pqs) := ⟨_, hB, fun j occ => freeness j (.inr occ)⟩
        first
        | refine replaceBinaryTemplatePrepared ih .App .app (fun _ _ _ _ _ h1 h2 => ⟨_, _, rfl, h1, h2⟩)
            (fun _ _ _ h => h) ?_ result success prior ha hb
          exact run
        | refine replaceBinaryTemplatePrepared ih .Lam .lam (fun _ _ _ _ _ h1 h2 => ⟨_, _, rfl, h1, h2⟩)
            (fun _ _ _ h => h) ?_ result success prior ha hb
          exact run
        | refine replaceBinaryTemplatePrepared ih .Pi .pi (fun _ _ _ _ _ h1 h2 => ⟨_, _, rfl, h1, h2⟩)
            (fun _ _ _ h => h) ?_ result success prior ha hb
          exact run
      | Proj n i a =>
        obtain ⟨raw, decoded, freeness⟩ := source
        obtain ⟨cell, readCell⟩ := rawTermDenotes_cell decoded
        cases view_node_cell prior.store.terms.store.packed prior.store.terms.store.extra read readCell
        obtain ⟨ra, rfl, ha⟩ := raw_inv readCell decoded
        obtain ⟨⟨r, _, _⟩, step, run⟩ := bind_eq_ok run
        cases r with
        | Err _ => cases Result.ok_injective run; cases success
        | Ok replaced =>
          have post := ih _ _ _ _ step _ rfl prior ⟨_, ha, freeness⟩
          obtain ⟨⟨v, t1⟩, build, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          cases core.result.Result.Ok.inj success
          obtain ⟨ra1, ha1, fa1⟩ := post.result
          exact post.trans (post.state.node (node := .Proj n i replaced) (raw := .proj n i ra1) ⟨_, rfl, ha1⟩ fa1 build)
      | Let a b c =>
        obtain ⟨raw, decoded, freeness⟩ := source
        obtain ⟨cell, readCell⟩ := rawTermDenotes_cell decoded
        cases view_node_cell prior.store.terms.store.packed prior.store.terms.store.extra read readCell
        obtain ⟨ra, rb, rc, rfl, hA, hB, hC⟩ := raw_inv readCell decoded
        have ha : RawScoped inp.t.scope a (paramsF pqs) := ⟨_, hA, fun j occ => freeness j (.inl occ)⟩
        have hb : RawScoped inp.t.scope b (paramsF pqs) := ⟨_, hB, fun j occ => freeness j (.inr (.inl occ))⟩
        have hc : RawScoped inp.t.scope c (paramsF pqs) := ⟨_, hC, fun j occ => freeness j (.inr (.inr occ))⟩
        obtain ⟨⟨r, _, _⟩, first, run⟩ := bind_eq_ok run
        cases r with
        | Err _ => cases Result.ok_injective run; cases success
        | Ok va =>
          have p1 := ih _ _ _ _ first _ rfl prior ha
          obtain ⟨_, _, _, hx1, _⟩ := p1.growth prior.store prior.level prior.inst
          obtain ⟨⟨r, _, _⟩, second, run⟩ := bind_eq_ok run
          cases r with
          | Err _ => cases Result.ok_injective run; cases success
          | Ok vb =>
            have p2 := ih _ _ _ _ second _ rfl p1.state (hb.mono hx1 (fun _ x => x))
            obtain ⟨_, _, _, hx2, _⟩ := p2.growth p1.state.store p1.state.level p1.state.inst
            obtain ⟨⟨r, _, _⟩, third, run⟩ := bind_eq_ok run
            cases r with
            | Err _ => cases Result.ok_injective run; cases success
            | Ok vc =>
              have p3 := ih _ _ _ _ third _ rfl p2.state (hc.mono (hx1.trans hx2) (fun _ x => x))
              obtain ⟨_, _, _, hx3, _⟩ := p3.growth p2.state.store p2.state.level p2.state.inst
              obtain ⟨⟨v, t1⟩, build, run⟩ := bind_eq_ok run
              cases Result.ok_injective run
              cases core.result.Result.Ok.inj success
              obtain ⟨ra1, ha1, fa1⟩ := p1.result
              obtain ⟨rb1, hb1, fb1⟩ := p2.result
              obtain ⟨rc1, hc1, fc1⟩ := p3.result
              have finish := p3.state.node (node := .Let va vb vc) (raw := .letE ra1 rb1 rc1)
                ⟨_, _, _, rfl, ha1.mono (hx2.trans hx3).cells, hb1.mono hx3.cells, hc1⟩
                (fun j occ => occ.elim (fa1 j) (fun x => x.elim (fb1 j) (fc1 j))) build
              exact ((p1.trans p2).trans p3).trans finish
      | _ =>
        obtain ⟨n, unpack, run⟩ := bind_eq_ok run
        obtain ⟨⟨v, t1⟩, build, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        cases core.result.Result.Ok.inj success
        obtain ⟨raw, decoded, freeness⟩ := source
        exact prior.node (raw_inv (termCell_of_unpack_wf prior.store.terms.store unpack) decoded) freeness build
    | some hit =>
      obtain ⟨f, n, empty, d, np, args⟩ := hit
      obtain ⟨headScope, headRead, argsOK, scopedArgs⟩ := nestedHitScoped prior.store.terms.store source hhit
      simp only [lift, alloc.sync.Arc.clone, alloc.sync.Arc.deref, bind_ok, Aeneas.Std.uncurry_apply_pair] at run
      split at run
      · obtain ⟨view, argRead, run⟩ := bind_eq_ok run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨⟨test, _⟩, _, run⟩ := bind_eq_ok run
        by_cases short : test = true
        · simp only [short] at run
          unwind run
          all_goals first
            | contradiction
            | (cases Result.ok_injective run; cases success)
        · simp only [short] at run
          obtain ⟨us, lvRead, run⟩ := bind_eq_ok run
          have lvlBound := nestedLevelsBound prior.store headRead (by simpa only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] using lvRead)
          obtain ⟨view, foundArgs, run⟩ := bind_eq_ok run
          obtain ⟨params, front, run⟩ := bind_eq_ok run
          have argsScoped : ∀ p ∈ params.val, RawScoped inp.t.scope p (paramsF pqs) := fun p mem =>
            scopedArgs p (by rw [← args_deref argsOK foundArgs]; exact slice_index_to_mem front p mem)
          obtain ⟨⟨specialized, t1⟩, spineCall, run⟩ := bind_eq_ok run
          obtain ⟨scope1, _⟩ := appsScoped prior.store headScope argsScoped spineCall
          have state1 := prior.terms scope1.termsGrow
          have pass1 : InputTermsOnly inp { inp with t := t1 } := rfl
          obtain ⟨_, _, run⟩ := bind_eq_ok run
          obtain ⟨⟨cached, _⟩, _, run⟩ := bind_eq_ok run
          cases cached with
          | none =>
            obtain ⟨groups, _, run⟩ := bind_eq_ok run
            have groupState : TemplatePrepared rows { self with groups } { inp with t := t1 } pqs :=
              ⟨state1.store, state1.level, state1.inst, state1.env, state1.locals,
                state1.restore, state1.ctors, state1.memo⟩
            obtain ⟨growth, names, base, state, scopedResult⟩ :=
              replaceUncachedLoopTemplatePrepared _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rows pqs _ _ _ _ _ run result success groupState
                argsOK (fun p mem => (scopedArgs p mem).mono scope1.2.1 (fun _ x => x))
                (by rw [ScopeOnly.u scope1.2.2]; exact lvlBound) (by intro v h; cases h)
            exact ⟨scope1.termsGrow.trans growth, pass1.trans names, base.trans (termsAppsBase spineCall), state, scopedResult⟩
          | some pair =>
            obtain ⟨aux, old⟩ := pair
            obtain ⟨⟨head, t2⟩, constant, run⟩ := bind_eq_ok run
            obtain ⟨scope2, rawHead⟩ := constantScoped (F := paramsF pqs) state1.store constant
            obtain ⟨⟨applied, t3⟩, firstApps, run⟩ := bind_eq_ok run
            obtain ⟨scope3, rawApplied⟩ := appsScoped scope2.1 rawHead (by
              intro p mem
              rw [vec_deref_val] at mem
              exact (state1.restore.paramsScoped p mem).mono scope2.2.1 (fun _ x => x)) firstApps
            obtain ⟨view, read, run⟩ := bind_eq_ok run
            obtain ⟨rest, suffix, run⟩ := bind_eq_ok run
            obtain ⟨⟨v, t4⟩, lastApps, run⟩ := bind_eq_ok run
            have both := (scope1.trans scope2).trans scope3
            obtain ⟨scope4, scopedResult⟩ := appsScoped scope3.1 rawApplied (fun p mem =>
              (scopedArgs p (by rw [← args_deref argsOK read]; exact slice_index_from_mem suffix p mem)).mono
                both.2.1 (fun _ x => x)) lastApps
            cases Result.ok_injective run
            cases core.result.Result.Ok.inj success
            have grow := (both.trans scope4).termsGrow
            exact ⟨grow, rfl, (termsAppsBase lastApps).trans ((termsAppsBase firstApps).trans
                ((termsConstantBase constant).trans (termsAppsBase spineCall))), prior.terms grow, scopedResult⟩
      · exact False.elim (vis_not_ok run)


private theorem TemplatePrepared.overwriteCtor {rows self inp pqs} {i : Usize} {c : inductive.Ctor}
    {back : inductive.Ctor → alloc.vec.Vec inductive.Ctor} {ty : U32}
    (prior : TemplatePrepared rows self inp pqs)
    (index : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice inductive.Ctor) self.ctors i = .ok (c, back))
    (closed : TermClosed inp.t ty) :
    TemplatePrepared rows { self with ctors := back { c with d := { c.d with ty } } } inp pqs := by
  refine { prior with ctors := ?_ }
  intro x mem
  rcases vec_index_mut_mem index _ _ mem with rfl | priorMem
  · exact closed
  · exact prior.ctors _ priorMem

private theorem replaceCtorsTemplatePrepared {rows self next inp out pqs}
    (h : inductive.Nested.replace_ctors self inp = .ok (.Ok (), next, out))
    (prior : TemplatePrepared rows self inp pqs) :
    TermsGrow inp.t out.t ∧ InputTermsOnly inp out ∧ out.t.scope.base_len = inp.t.scope.base_len ∧
      TemplatePrepared rows next out pqs := by
  have work : ∀ self inp idx r, inductive.Nested.replace_ctors_loop self inp idx = .ok r →
      r.1 = .Ok () → TemplatePrepared rows self inp pqs →
      TermsGrow inp.t r.2.2.t ∧ InputTermsOnly inp r.2.2 ∧ r.2.2.t.scope.base_len = inp.t.scope.base_len ∧
        TemplatePrepared rows r.2.1 r.2.2 pqs := by
    partial_induct inductive.Nested.replace_ctors_loop
    intro loop ih self inp idx r h success prior
    dsimp only at h
    split at h
    · obtain ⟨c, index, h⟩ := bind_eq_ok h
      obtain ⟨c1, cloned, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        cases success
      · have member : c ∈ self.ctors.val := List.mem_of_getElem?
          (Layered.Nbe.vec_index (by rwa [alloc.vec.Vec.index_slice_index] at index))
        have ty : TermClosed inp.t c1.d.ty := by rw [cloneCtorEq cloned]; exact prior.ctors _ member
        obtain ⟨⟨applied, inp1⟩, step1, h⟩ := bind_eq_ok h
        cases applied with
        | Err _ =>
          cases Result.ok_injective h
          cases success
        | Ok applied =>
          obtain ⟨restore1, scoped1⟩ := nestedInstantiateScoped prior.store
            (RawScoped.of_closed ty (.refl _)) (by simpa only [vec_deref_val] using prior.restore.paramsScoped) step1
          have names1 : InputTermsOnly inp inp1 := restore1.1
          have grow1 := restore1.grow.termsGrow
          have prior1 := prior.advance names1 grow1
          obtain ⟨⟨replaced, self2, inp2⟩, step2, h⟩ := bind_eq_ok h
          cases replaced with
          | Err _ =>
            cases Result.ok_injective h
            cases success
          | Ok rewritten =>
            have post := nestedReplaceTemplatePrepared rows pqs _ _ _ _ step2 _ rfl prior1 scoped1
            obtain ⟨⟨bound, inp3⟩, step3, h⟩ := bind_eq_ok h
            obtain ⟨restore3, closed⟩ := nested_bind_ok post.state.store post.state.restore post.result step3
            have names3 : InputTermsOnly inp2 inp3 := restore3.1
            have grow3 := restore3.grow.termsGrow
            have prior3 := post.state.advance names3 grow3
            obtain ⟨⟨c2, back⟩, indexMut, h⟩ := bind_eq_ok h
            obtain ⟨i1, _, h⟩ := bind_eq_ok h
            have prepared := prior3.overwriteCtor indexMut (termClosed_of_scoped closed)
            obtain ⟨grow4, names4, base4, next⟩ := ih _ _ _ _ h success prepared
            exact ⟨((grow1.trans post.growth).trans grow3).trans grow4,
              ((names1.trans post.fields).trans names3).trans names4,
              base4.trans ((nestedBindBase step3).trans (post.base.trans (nestedInstantiateBase step1))), next⟩
    · cases Result.ok_injective h
      exact ⟨.refl _, rfl, rfl, prior⟩
  exact work _ _ _ _ h rfl prior


private abbrev ZeroRankMap :=
  std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev ZeroRankFamily := alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor)

private abbrev CollectResult :=
  Sum (ZeroRankFamily × parse.Input × ZeroRankMap)
    (core.result.Result ZeroRankFamily (error_ast.Error error.Diagnostic) × parse.Input × ZeroRankMap)

private theorem zeroRankCollectGrowth (all aux us args : Slice U32) (np : Usize)
    (orig tmp : inductive.Nested) (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
    (checks : nbe.Store) (origParams tmpParams : List (U32 × RawTerm)) :
    ∀ iter inp map found (out : CollectResult),
      inductive.Nested.zero_rank_nested_family_loop0_loop0 all aux us args iter orig inp np map
        inds ctors checks tmp found = .ok out →
      ∀ family dst target, out = .inl (family, dst, target) →
      StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      NestedRestoreAt inp.t.scope orig origParams → NestedRestoreAt inp.t.scope tmp tmpParams →
      (∀ level ∈ us.val, level.val < arenaLen inp.t.u.levels) →
      (∀ p ∈ args.val, RawScoped inp.t.scope p (paramsF origParams)) →
      (∀ m ∈ sliceRest iter, m ∈ tmp.mapping.val) →
      TermsGrow inp.t dst.t ∧ InputTermsOnly inp dst ∧ dst.t.scope.base_len = inp.t.scope.base_len := by
  partial_induct inductive.Nested.zero_rank_nested_family_loop0_loop0
  intro loop ih iter inp map found out h family dst target success hok hw hi original template levels argScoped members
  subst out
  obtain ⟨⟨item, it⟩, next, h⟩ := bind_eq_ok h
  obtain ⟨item_eq, rest_eq⟩ := slice_next_rest next
  cases item with
  | none =>
    iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨.refl _, rfl, rfl⟩
  | some pair =>
    obtain ⟨tmpName, occurrence⟩ := pair
    have inRest : (tmpName, occurrence) ∈ sliceRest iter := by
      cases hrest : sliceRest iter with
      | nil => simp [hrest] at item_eq
      | cons head tail =>
        have same : head = (tmpName, occurrence) := by simpa [hrest] using item_eq.symm
        rw [same]
        exact List.mem_cons_self
    have outRest : ∀ m ∈ sliceRest it, m ∈ tmp.mapping.val :=
      fun m mem => members m (sliceRest_tail_mem rest_eq mem)
    have src := template.2.2.2 _ (members _ inRest)
    obtain ⟨⟨copied, t⟩, copy, h⟩ := bind_eq_ok h
    obtain ⟨choice, step, h⟩ := bind_eq_ok h
    cases copied with
    | Err _ =>
      cases Result.ok_injective step
      cases Result.ok_injective h
    | Ok val =>
      obtain ⟨grow1, scoped1⟩ := copyLevelsScoped hok hw hi levels src copy
      obtain ⟨hok1, hw1, hi1, hx1, _⟩ := grow1 hok hw hi
      obtain ⟨⟨closed, inp1⟩, bind, step⟩ := bind_eq_ok step
      obtain ⟨bound, closedScoped⟩ := nested_bind_ok hok1 (template.mono hx1) scoped1 bind
      obtain ⟨args1, select, step⟩ := bind_eq_ok step
      obtain ⟨⟨opened, inp2⟩, instantiate, step⟩ := bind_eq_ok step
      obtain ⟨ret, selectCase, step⟩ := bind_eq_ok step
      cases ret with
      | inl failure =>
        cases Result.ok_injective step
        cases Result.ok_injective h
      | inr next =>
        cases Result.ok_injective step
        cases opened with
        | Err _ => cases Result.ok_injective selectCase
        | Ok val1 =>
          have srcScoped : RawScoped inp1.t.scope closed (paramsF origParams) :=
            closedScoped.mono (.refl _) (by simp)
          have argsScoped : ∀ p ∈ args1.val, RawScoped inp1.t.scope p (paramsF origParams) :=
            fun p mem => (argScoped p (slice_index_to_mem select p mem)).mono
              (hx1.trans bound.grow.2.1) (fun _ x => x)
          obtain ⟨openedStep, _⟩ := nestedInstantiateScoped bound.grow.1 srcScoped argsScoped instantiate
          have growth := grow1.trans (bound.grow.termsGrow.trans openedStep.grow.termsGrow)
          obtain ⟨found, find, selectCase⟩ := bind_eq_ok selectCase
          cases found with
          | none =>
            obtain ⟨_, _, selectCase⟩ := bind_eq_ok selectCase
            cases Result.ok_injective selectCase
          | some matchAux =>
            obtain ⟨_, _, selectCase⟩ := bind_eq_ok selectCase
            obtain ⟨_, _, selectCase⟩ := bind_eq_ok selectCase
            cases Result.ok_injective selectCase
            obtain ⟨hok2, hw2, hi2, hx2, hl2⟩ := growth hok hw hi
            obtain ⟨tail, fieldsTail, baseTail⟩ := ih _ _ _ _ _ h _ _ _ rfl hok2 hw2 hi2 (original.mono hx2) (template.mono hx2)
              (fun p mem => (levels p mem).trans_le (arenaLen_le_of_extends hw.mem hw2.mem hl2))
              (fun p mem => (argScoped p mem).mono hx2 (fun _ x => x)) outRest
            exact ⟨growth.trans tail, (InputTermsOnly.trans bound.1 (InputTermsOnly.trans openedStep.1 fieldsTail)).before,
              baseTail.trans ((nestedInstantiateBase instantiate).trans
                ((nestedBindBase bind).trans (copyLevelsBase copy)))⟩

private abbrev FamilyStatus := core.result.Result ZeroRankFamily (error_ast.Error error.Diagnostic)

private abbrev IndexOut :=
  Sum (parse.Input × alloc.vec.Vec inductive.Ind × alloc.vec.Vec inductive.Ctor)
    (FamilyStatus × parse.Input)

private theorem pushClosed {t : term.Terms} {α : Type} {ty : α → U32} {items more : alloc.vec.Vec α}
    {item : α} (push : alloc.vec.Vec.push items item = .ok more)
    (previous : ∀ i ∈ items.val, TermClosed t (ty i)) (current : TermClosed t (ty item)) :
    ∀ i ∈ more.val, TermClosed t (ty i) := by
  intro i hi
  rw [Layered.Nbe.vec_push push, List.mem_append, List.mem_singleton] at hi
  rcases hi with old | rfl
  · exact previous _ old
  · exact current

private theorem zeroRankIndexClosed (kAll : Slice U32)
    (ns : inductive.Nested) (np : Usize) (target : ZeroRankMap) (j : U32) (remaining : core.slice.iter.Iter U32)
    (j1 i1 : U32) (v : alloc.vec.Vec U32) (i2 : U32) (params indices : Usize)
    (ctors : alloc.vec.Vec U32) (b b1 : Bool) (i3 : Usize) (v1 : alloc.vec.Vec U32) (i4 i5 : U32)
    (b2 b3 : Bool) (ident : Option (alloc.sync.Arc env.Identity)) (params1 indices1 : Usize)
    (cs : alloc.vec.Vec U32) :
    ∀ (other : core.ops.range.Range Usize) (inp : parse.Input) (families : alloc.vec.Vec inductive.Ind)
      (ctors' : alloc.vec.Vec inductive.Ctor) (out : IndexOut),
      inductive.Nested.zero_rank_nested_family_loop0_loop1 kAll other ns inp np target families ctors' j
        remaining j1 i1 v i2 params indices ctors b b1 i3 v1 i4 i5 b2 b3 ident params1 indices1 cs = .ok out →
      ∀ next inds cs', out = .inl (next, inds, cs') →
      ∀ rows, EnvOK inp.t inp.env inp.context rows → TermClosed inp.t i2 →
        (∀ i ∈ families.val, TermClosed inp.t i.d.ty) →
        (∀ c ∈ ctors'.val, TermClosed inp.t c.d.ty) →
      next = inp ∧ (∀ i ∈ inds.val, TermClosed next.t i.d.ty) ∧ (∀ c ∈ cs'.val, TermClosed next.t c.d.ty) := by
  partial_induct inductive.Nested.zero_rank_nested_family_loop0_loop1
  intro loop ih iter inp acc accC out run next inds cs' success rows hEnv closed closedI closedC
  subst out
  obtain ⟨⟨item, it⟩, _, run⟩ := bind_eq_ok run
  cases item with
  | none =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, push, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨rfl, pushClosed (ty := fun i : inductive.Ind => i.d.ty) push closedI closed, closedC⟩
  | some idx =>
    obtain ⟨cn, _, run⟩ := bind_eq_ok run
    obtain ⟨found, get, run⟩ := bind_eq_ok run
    obtain ⟨step, branch, run⟩ := bind_eq_ok run
    cases found with
    | Err _ =>
      cases Result.ok_injective branch
      cases Result.ok_injective run
    | Ok val =>
      obtain ⟨ctor, cloned, branch⟩ := bind_eq_ok branch
      have typed := hEnv.tyClosed _ _ ((env_get_rows hEnv.table cn val).mp get)
      have same := decl_clone_eq cloned
      subst ctor
      cases kind : val.kind <;> simp only [kind] at branch <;> try
        (obtain ⟨_, _, branch⟩ := bind_eq_ok branch
         cases Result.ok_injective branch
         cases Result.ok_injective run)
      obtain ⟨_, push, branch⟩ := bind_eq_ok branch
      cases Result.ok_injective branch
      exact ih _ _ _ _ _ run _ _ _ rfl _ hEnv closed closedI
        (pushClosed (ty := fun c : inductive.Ctor => c.d.ty) push closedC typed)

private theorem zeroRankCollectError (kAll gAux us args : Slice U32) (np : Usize)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (checks : nbe.Store)
    (tmp : inductive.Nested) :
    ∀ iter orig inp map found (out : CollectResult),
      inductive.Nested.zero_rank_nested_family_loop0_loop0 kAll gAux us args iter orig inp np map
        inds ctors checks tmp found = .ok out →
      ∀ r dst target, out = .inr (r, dst, target) → ∀ value, r ≠ .Ok value := by
  partial_induct inductive.Nested.zero_rank_nested_family_loop0_loop0
  intro loop ih iter orig inp map found out run r dst target shape value success
  subst out
  unwind run
  all_goals first
    | (cases Result.ok_injective run; done)
    | (cases Result.ok_injective run; cases success)
    | exact ih _ _ _ _ _ _ run _ _ _ rfl _ success

private theorem zeroRankIndexError (kAll : Slice U32)
    (ns : inductive.Nested) (np : Usize) (target : ZeroRankMap) (j : U32) (remaining : core.slice.iter.Iter U32)
    (j1 i1 : U32) (v : alloc.vec.Vec U32) (i2 : U32) (params indices : Usize)
    (ctors : alloc.vec.Vec U32) (b b1 : Bool) (i3 : Usize) (v1 : alloc.vec.Vec U32) (i4 i5 : U32)
    (b2 b3 : Bool) (ident : Option (alloc.sync.Arc env.Identity)) (params1 indices1 : Usize)
    (cs : alloc.vec.Vec U32) :
    ∀ (other : core.ops.range.Range Usize) (inp : parse.Input) (families : alloc.vec.Vec inductive.Ind)
      (ctors' : alloc.vec.Vec inductive.Ctor) (out : IndexOut),
      inductive.Nested.zero_rank_nested_family_loop0_loop1 kAll other ns inp np target families ctors' j
        remaining j1 i1 v i2 params indices ctors b b1 i3 v1 i4 i5 b2 b3 ident params1 indices1 cs = .ok out →
      ∀ r dst, out = .inr (r, dst) → ∀ value, r ≠ .Ok value := by
  partial_induct inductive.Nested.zero_rank_nested_family_loop0_loop1
  intro loop ih iter inp acc accC out run r dst shape value success
  subst out
  unwind run
  all_goals first
    | (cases Result.ok_injective run; done)
    | (cases Result.ok_injective run; cases success)
    | exact ih _ _ _ _ _ run _ _ rfl _ success


private structure ZeroRankGrowth (a b : parse.Input) : Prop where
  input : b = { a with t := b.t }
  terms : TermsGrow a.t b.t
  base : b.t.scope.base_len = a.t.scope.base_len

private theorem ZeroRankGrowth.refl (inp : parse.Input) : ZeroRankGrowth inp inp :=
  ⟨rfl, .refl _, rfl⟩

private structure ZeroRankEntry (n : inductive.Nested) (inp : parse.Input)
    (rows : U32 → Option env.Decl) (pqs : List (U32 × RawTerm)) : Prop where
  store : StoreOK inp.t.u.levels inp.t.scope
  level : LevelArenaWF inp.t.u.levels
  inst : InstOK inp.t
  env : EnvOK inp.t inp.env inp.context rows
  names : NameMapTotal inp.env
  route : SpellingRouteTotal inp
  cached : CachedContextOK inp
  tables : NameTablesOK inp.env
  holder : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2
  restore : NestedRestoreAt inp.t.scope n pqs

private theorem zeroRankFamilyGrowth {n : inductive.Nested} {rows pqs}
    {inp out : parse.Input} {np : Usize} {all aux us args : Slice U32} {old new : ZeroRankMap}
    {r : ZeroRankFamily}
    (entry : ZeroRankEntry n inp rows pqs)
    (levels : ∀ l ∈ us.val, l.val < arenaLen inp.t.u.levels)
    (arguments : ∀ p ∈ args.val, RawScoped inp.t.scope p (paramsF pqs))
    (h : inductive.Nested.zero_rank_nested_family n inp np all aux us args old = .ok (.Ok r, out, new)) :
    ZeroRankGrowth inp out := by
  have preserve :
      ∀ iter inp (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) result,
        inductive.Nested.zero_rank_nested_family_loop0 all aux us args iter n inp np old inds ctors = .ok result →
        ∀ value, result.1 = .Ok value →
        ZeroRankEntry n inp rows pqs →
        (∀ l ∈ us.val, l.val < arenaLen inp.t.u.levels) →
        (∀ p ∈ args.val, RawScoped inp.t.scope p (paramsF pqs)) →
        (∀ i ∈ inds.val, TermClosed inp.t i.d.ty) →
        (∀ c ∈ ctors.val, TermClosed inp.t c.d.ty) →
        ZeroRankGrowth inp result.2.1 := by
    partial_induct inductive.Nested.zero_rank_nested_family_loop0
    intro loop ih iter inp inds ctors out run result success entry levels arguments closedI closedC
    obtain ⟨⟨item, it⟩, _, run⟩ := bind_eq_ok run
    cases item with
    | none =>
      obtain ⟨default, init, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨⟨val1, inp1, store1⟩, create, run⟩ := bind_eq_ok run
      cases val1 with
      | Err _ =>
        cases Result.ok_injective run
        cases success
      | Ok nst =>
        obtain ⟨shape1, grow1, ⟨templateQs, restore1⟩, base1, localNames, ctors1, memo1⟩ :=
          nestedNewTemplateGrowth entry.store entry.level entry.inst entry.env entry.names entry.route
            entry.cached entry.tables entry.holder (by simpa only [vec_deref_val] using closedI) init create
        obtain ⟨⟨val2, nst2, inp2⟩, replace, run⟩ := bind_eq_ok run
        cases val2 with
        | Err _ =>
          cases Result.ok_injective run
          cases success
        | Ok u =>
          cases u
          obtain ⟨hok1, hw1, hi1, hx1, hl1⟩ := grow1 entry.store entry.level entry.inst
          have env1 : EnvOK inp1.t inp1.env inp1.context rows := by
            have sameEnv : inp1.env = inp.env := by rw [shape1]
            have sameCtx : inp1.context = inp.context := by rw [shape1]
            rw [sameEnv, sameCtx]
            exact entry.env.grow hx1 entry.level.mem hw1.mem hl1
          have typed1 : ∀ c ∈ nst.ctors.val, TermClosed inp1.t c.d.ty := by
            rw [sliceCloneFromEq (fun _ _ => cloneCtorEq) ctors1, vec_deref_val]
            exact fun c hc => termClosed_mono (closedC c hc) hx1
          have memoOK : CopyExprMemoOK inp1.t.scope (paramsF templateQs) nst.replaced := by
            intro e v member
            rw [memo1] at member
            cases member
          have ready : TemplatePrepared rows nst inp1 templateQs :=
            ⟨hok1, hw1, hi1, env1, localNames, restore1, typed1, memoOK⟩
          obtain ⟨grow2, shape2, base2, ready2⟩ := replaceCtorsTemplatePrepared replace ready
          obtain ⟨it2, iter2, run⟩ := bind_eq_ok run
          obtain ⟨step, collect, run⟩ := bind_eq_ok run
          have grow := grow1.trans grow2
          obtain ⟨hok2, hw2, hi2, hx2, hl2⟩ := grow entry.store entry.level entry.inst
          cases step with
          | inl step =>
            obtain ⟨value, dst, map⟩ := step
            have inMapping : ∀ m ∈ sliceRest it2, m ∈ nst2.mapping.val := by
              unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at iter2
              cases Result.ok_injective iter2
              change ∀ m ∈ nst2.mapping.val, m ∈ nst2.mapping.val
              exact fun _ mem => mem
            obtain ⟨grow3, shape3, base3⟩ :=
              zeroRankCollectGrowth all aux us args np n nst2 inds ctors store1 pqs templateQs _ _ _ _ _
                collect _ _ _ rfl hok2 hw2 hi2 (entry.restore.mono hx2) ready2.restore
                (fun l mem => (levels l mem).trans_le (arenaLen_le_of_extends entry.level.mem hw2.mem hl2))
                (fun p mem => (arguments p mem).mono hx2 (fun _ x => x)) inMapping
            cases Result.ok_injective run
            exact ⟨(InputTermsOnly.trans shape1 (InputTermsOnly.trans shape2 shape3)), grow.trans grow3,
              base3.trans (base2.trans base1)⟩
          | inr step =>
            obtain ⟨r, dst, map⟩ := step
            -- Every right return of the collection loop carries an error.
            cases Result.ok_injective run
            exact (zeroRankCollectError _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ collect _ _ _ rfl result success).elim
    | some j =>
      obtain ⟨row, get, run⟩ := bind_eq_ok run
      cases row with
      | Err _ =>
        cases Result.ok_injective run
        cases success
      | Ok d =>
        obtain ⟨jd, cloned, run⟩ := bind_eq_ok run
        have typed := entry.env.tyClosed _ _ ((env_get_rows entry.env.table j d).mp get)
        have same := decl_clone_eq cloned
        subst jd
        cases kind : d.kind <;> simp only [kind] at run <;> try
          (obtain ⟨_, _, run⟩ := bind_eq_ok run
           cases Result.ok_injective run
           cases success)
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨step, index, run⟩ := bind_eq_ok run
        cases step with
        | inl step =>
          obtain ⟨inp1, inds1, ctors1⟩ := step
          obtain ⟨sameInput, newI, newC⟩ := zeroRankIndexClosed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ index _ _ _ rfl _ entry.env typed closedI closedC
          have recRun := run
          rw [sameInput] at recRun newI newC
          exact ih _ _ _ _ _ recRun _ success entry levels arguments newI newC
        | inr step =>
          obtain ⟨r, dst⟩ := step
          cases Result.ok_injective run
          exact (zeroRankIndexError _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ index _ _ rfl result success).elim
  unfold inductive.Nested.zero_rank_nested_family at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact preserve _ _ _ _ _ h _ rfl entry levels arguments (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.new])



private theorem zeroRankFindContainer (res : U32) :
    ∀ nst inp g out, inductive.Nested.check_zero_rank_loop nst inp res g = .ok out →
      out.1 = nst ∧ out.2.1 = inp := by
  partial_induct inductive.Nested.check_zero_rank_loop
  intro loop ih nst inp g out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact ⟨rfl, rfl⟩)
    | exact ih _ _ _ _ h

private theorem zeroRankCalls {nst : inductive.Nested} {inp out : parse.Input} {res : U32}
    (h : inductive.Nested.check_zero_rank nst inp res = .ok (.Ok (), out)) :
    out = inp ∨ ∃ cp scratch t,
      term.Terms.checkpoint inp.t = .ok cp ∧
      inductive.Nested.check_zero_rank_inner nst inp = .ok (.Ok (), scratch) ∧
      term.Terms.rewind scratch.t cp = .ok t ∧ out = { scratch with t } := by
  unfold inductive.Nested.check_zero_rank at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · exact .inl (Prod.mk.inj (Result.ok_injective h)).2.symm
  · obtain ⟨⟨found, base, nested⟩, find, h⟩ := bind_eq_ok h
    have shape : found = nst ∧ base = inp := zeroRankFindContainer res _ _ _ _ find
    obtain ⟨hnst, hbase⟩ := shape
    subst found base
    cases nested with
    | false =>
      change Result.ok (core.result.Result.Ok (), inp) = _ at h
      exact .inl (Prod.mk.inj (Result.ok_injective h)).2.symm
    | true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨cp, mark, h⟩ := bind_eq_ok h
      obtain ⟨⟨r, scratch⟩, inner, h⟩ := bind_eq_ok h
      obtain ⟨t, rewind, h⟩ := bind_eq_ok h
      obtain ⟨rfl, fields⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .inr ⟨cp, scratch, t, mark, inner, rewind, fields.symm⟩

private theorem rewindTermsGrow {a b out : term.Terms} {cp : term.TermsCheckpoint}
    (grow : TermsGrow a b) (base : b.scope.base_len.val ≤ termLen a.scope)
    (mark : term.Terms.checkpoint a = .ok cp) (rewind : term.Terms.rewind b cp = .ok out) :
    TermsGrow a out := by
  intro ha la ia
  obtain ⟨hb, lb, ib, nodes, levels⟩ := grow ha la ia
  let wa := ha.terms.store
  let wb := hb.terms.store
  let pre : TermsPrefix a b :=
    ⟨arenaVals_prefix_of_extends wa.packed wb.packed nodes.packed,
      arenaVals_prefix_of_extends wa.extra wb.extra nodes.extra,
      arenaVals_prefix_of_extends wa.level_args wb.level_args nodes.level_args,
      arenaVals_prefix_of_extends wa.wide_masks wb.wide_masks nodes.wide_masks,
      arenaVals_prefix_of_extends wa.nats wb.nats nodes.nats,
      arenaVals_prefix_of_extends wa.strs wb.strs nodes.strs,
      arenaVals_prefix_of_extends la.mem lb.mem levels⟩
  obtain ⟨hout, heq, lev⟩ := terms_rewind_store_frame ⟨ha, la, ia⟩ ⟨hb, lb, ib⟩ pre base mark rewind
  refine ⟨hout.store, hout.levels, hout.inst, heq.symm.extends ha.terms.store hout.store.terms.store, ?_⟩
  intro i x cell
  rw [arenaCell_eq_vals hout.levels.mem, lev, ← arenaCell_eq_vals la.mem]
  exact cell

private theorem ZeroRankGrowth.trans {a b c : parse.Input}
    (h : ZeroRankGrowth a b) (h' : ZeroRankGrowth b c) : ZeroRankGrowth a c := by
  refine ⟨h'.input.trans ?_, h.terms.trans h'.terms, h'.base.trans h.base⟩
  rw [h.input]

private theorem ZeroRankEntry.advance {n : inductive.Nested} {a b : parse.Input} {rows pqs}
    (entry : ZeroRankEntry n a rows pqs) (step : ZeroRankGrowth a b) : ZeroRankEntry n b rows pqs := by
  obtain ⟨store, level, inst, hxN, hxL⟩ := step.terms entry.store entry.level entry.inst
  have sameEnv : b.env = a.env := by rw [step.input]
  have sameContext : b.context = a.context := by rw [step.input]
  have sameBase : b.base_verdicts = a.base_verdicts := by rw [step.input]
  refine ⟨store, level, inst, ?_, sameEnv.symm ▸ entry.names, ?_, ?_, sameEnv.symm ▸ entry.tables,
    ?_, entry.restore.mono hxN⟩
  · rw [sameEnv, sameContext]
    exact entry.env.grow hxN entry.level.mem level.mem hxL
  · rw [step.input]
    exact entry.route
  · rw [step.input]
    exact entry.cached
  · rw [sameEnv, sameBase]
    exact entry.holder.grow hxN hxL (.refl _) (.refl _) (rowsKept_refl _)

private theorem zeroRankArguments {n : inductive.Nested} {inp : parse.Input} {pqs : List (U32 × RawTerm)}
    {head occ aux : U32} {index : Usize} {buffer : small_args.Arguments}
    {slice : Slice U32} {vec : alloc.vec.Vec U32}
    (hwf : TermStoreWF inp.t.scope)
    (restore : NestedRestoreAt inp.t.scope n pqs)
    (pick : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U32 × U32)) n.mapping index =
      .ok (aux, occ))
    (spine : term.Terms.spine inp.t occ = .ok (head, buffer))
    (read : small_args.Arguments.as_slice buffer = .ok slice)
    (copy : alloc.slice.Slice.to_vec core.clone.CloneU32 slice = .ok vec) :
    ∀ p ∈ (alloc.vec.Vec.deref vec).val, RawScoped inp.t.scope p (paramsF pqs) := by
  have mem : (aux, occ) ∈ n.mapping.val := List.mem_of_getElem?
    (Layered.Nbe.vec_index (by rwa [alloc.vec.Vec.index_slice_index] at pick))
  obtain ⟨raw, decoded, inScope⟩ := restore.2.2.2 _ mem
  obtain ⟨okArgs, _, decodedArgs⟩ := terms_spine_spec hwf.packed hwf.extra decoded spine
  have defs := sliceCloneFromEq (inst := core.clone.CloneU32) (fun _ _ h => (Result.ok_injective h).symm) copy
  rw [vec_deref_val, defs, args_deref okArgs read]
  intro p member
  obtain ⟨arg, argMem, decode⟩ := List.Forall₂.mem_right decodedArgs.flip p member
  exact ⟨arg, decode, fun i h => inScope i (freeIn_spine_arg argMem h)⟩

private theorem zeroRankLevels {inp : parse.Input} {head nm : U32} {empty : Bool} {vec : alloc.vec.Vec U32}
    (store : StoreOK inp.t.u.levels inp.t.scope)
    (view : scope_backend.Storage.view_node inp.t.scope head = .ok (.Const nm empty))
    (read : (if empty then Result.ok (alloc.vec.Vec.new U32) else do
      let s ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp.t
      let args ← scope_backend.Storage.const_universe_args s head
      let sl ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT4.Insts.SmallvecArray U32) args
      alloc.slice.Slice.to_vec core.clone.CloneU32 sl) = .ok vec) :
    ∀ l ∈ (alloc.vec.Vec.deref vec).val, l.val < arenaLen inp.t.u.levels := by
  rw [vec_deref_val]
  cases empty
  · simp only [Bool.false_eq_true, ↓reduceIte] at read
    obtain ⟨store0, getStore, read⟩ := bind_eq_ok read
    change Result.ok inp.t.scope = Result.ok store0 at getStore
    cases Result.ok_injective getStore
    obtain ⟨us, unpack, read⟩ := bind_eq_ok read
    obtain ⟨slice, deref, copy⟩ := bind_eq_ok read
    rw [sliceCloneFromEq (inst := core.clone.CloneU32) (fun _ _ h => (Result.ok_injective h).symm) copy,
      smallvec_deref_val deref]
    exact nestedLevelsBound store view (by simpa only [Bool.false_eq_true, ↓reduceIte] using unpack)
  · simp only [↓reduceIte] at read
    cases Result.ok_injective read
    simp [alloc.vec.Vec.new]

private theorem zeroRankInnerGrowth {n : inductive.Nested} {a b : parse.Input} {rows pqs}
    (entry : ZeroRankEntry n a rows pqs)
    (hcall : inductive.Nested.check_zero_rank_inner n a = .ok (.Ok (), b)) :
    ZeroRankGrowth a b := by
  have preserve (ngroups : Usize)
      (groups : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global) :
      ∀ iter inp edges (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
        inductive.Nested.check_zero_rank_inner_loop1 iter n inp ngroups groups edges = .ok out →
        out.1 = .Ok () → ZeroRankEntry n inp rows pqs → ZeroRankGrowth inp out.2 := by
    partial_induct inductive.Nested.check_zero_rank_inner_loop1
    intro loop ih iter inp edges out h success prior
    obtain ⟨⟨item, it⟩, _, h⟩ := bind_eq_ok h
    cases item with
    | none =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact .refl _
    | some group =>
      obtain ⟨position, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨aux, occ⟩, pick, h⟩ := bind_eq_ok h
      obtain ⟨⟨head, buf⟩, spine, h⟩ := bind_eq_ok h
      obtain ⟨args, asSlice, h⟩ := bind_eq_ok h
      obtain ⟨argsVec, copyArgs, h⟩ := bind_eq_ok h
      obtain ⟨storage, readStore, h⟩ := bind_eq_ok h
      change Result.ok inp.t.scope = Result.ok storage at readStore
      cases Result.ok_injective readStore
      obtain ⟨node, readHead, h⟩ := bind_eq_ok h
      cases node <;> try
        (obtain ⟨_, _, h⟩ := bind_eq_ok h
         cases Result.ok_injective h
         cases success)
      rename_i container empty
      obtain ⟨levels, readLevels, h⟩ := bind_eq_ok h
      obtain ⟨row, get, h⟩ := bind_eq_ok h
      cases row with
      | Err _ =>
        cases Result.ok_injective h
        cases success
      | Ok d =>
        obtain ⟨d', clone, h⟩ := bind_eq_ok h
        have same := decl_clone_eq clone
        subst d'
        cases kind : d.kind <;> simp only [kind] at h <;> try
          (obtain ⟨_, _, h⟩ := bind_eq_ok h
           cases Result.ok_injective h
           cases success)
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          cases success
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨auxs, targets⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨family, dispatch, h⟩ := bind_eq_ok h
          have produced : ∃ current targetMap value,
              family = .inl (current, targetMap, value) ∧ ZeroRankGrowth inp current := by
            split at dispatch
            · obtain ⟨result, _, dispatch⟩ := bind_eq_ok dispatch
              cases result with
              | Err _ =>
                cases Result.ok_injective dispatch
                cases Result.ok_injective h
                cases success
              | Ok value =>
                cases Result.ok_injective dispatch
                exact ⟨_, _, _, rfl, .refl _⟩
            · obtain ⟨⟨result, current, targetMap⟩, call, dispatch⟩ := bind_eq_ok dispatch
              cases result with
              | Err _ =>
                cases Result.ok_injective dispatch
                cases Result.ok_injective h
                cases success
              | Ok value =>
                cases Result.ok_injective dispatch
                exact ⟨_, _, _, rfl, zeroRankFamilyGrowth prior
                  (zeroRankLevels prior.store readHead readLevels)
                  (zeroRankArguments prior.store.terms.store prior.restore pick spine asSlice copyArgs) call⟩
          obtain ⟨current, targetMap, value, rfl, step⟩ := produced
          obtain ⟨⟨checked, nextEdges⟩, _, h⟩ := bind_eq_ok h
          cases checked with
          | Err _ =>
            cases Result.ok_injective h
            cases success
          | Ok _ =>
            exact step.trans (ih _ _ _ _ h success (prior.advance step))
  unfold inductive.Nested.check_zero_rank_inner at hcall
  unwind hcall
  exact preserve _ _ _ _ _ _ hcall rfl entry

/-- A successful zero-rank check restores the term arenas at its checkpoint. -/
theorem check_zero_rank_growth {n : inductive.Nested} {a b : parse.Input} {res : U32}
    {rows : U32 → Option env.Decl} (store : StoreOK a.t.u.levels a.t.scope)
    (level : LevelArenaWF a.t.u.levels) (inst : InstOK a.t)
    (env : EnvOK a.t a.env a.context rows) (names : NameMapTotal a.env)
    (route : SpellingRouteTotal a) (cached : CachedContextOK a) (tables : NameTablesOK a.env)
    (holder : HolderOK a.t a.env a.base_verdicts.1 a.base_verdicts.2) (restore : NestedRestoreOK a.t n)
    (h : inductive.Nested.check_zero_rank n a res = .ok (.Ok (), b)) :
    b = { a with t := b.t } ∧ TermsGrow a.t b.t := by
  rcases zeroRankCalls h with rfl | ⟨cp, scratch, next, mark, body, rewind, rfl⟩
  · exact ⟨rfl, .refl _⟩
  · obtain ⟨pqs, restored⟩ := restore
    have entry : ZeroRankEntry n a rows pqs :=
      ⟨store, level, inst, env, names, route, cached, tables, holder, restored⟩
    have step := zeroRankInnerGrowth entry body
    refine ⟨?_, rewindTermsGrow step.terms (step.base.symm ▸ store.terms.freeBounds.baseLen) mark rewind⟩
    rw [step.input]


end Layered.Check

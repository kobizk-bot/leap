import Layered.Session.Spelling
import Layered.Check.CallFacts

/-!
# The physical core across the name builders

Interning a name component keeps every old row, cell and display, appends at most the key at the old length, and maps its text. A fixed spelling's text keeps mapping to its slot: an old slot's derivation reads only old cells, and a new slot's text is mapped to the one slot that denotes the spelling.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Check

namespace Layered.Session

/-- A derivation over grown keys whose parents precede their children reads only the old cells below its slot. -/
theorem denotes_restrict {keys keys' : Nat → Option env.NameKey} {L : Nat} (hagree : ∀ i < L, keys' i = keys i)
    (hs : ∀ i p s, keys' i = some (.Str p s) → p.val < i) (hn : ∀ i p k, keys' i = some (.Num p k) → p.val < i)
    {n : U32} {sp : Lean.Name} (hd : NameKeyDenotes keys' n sp) (hl : n.val < L) : NameKeyDenotes keys n sp := by
  induction hd with
  | root hk => exact .root (hagree _ hl ▸ hk)
  | str hk hu _ ih => exact .str (hagree _ hl ▸ hk) hu (ih (by have := hs _ _ _ hk; omega))
  | num hk _ ih => exact .num (hagree _ hl ▸ hk) (ih (by have := hn _ _ _ hk; omega))

/-- What a key needs to be interned: a live parent, and a text component that decodes. -/
private def KeyLive (ev : env.Environment) : env.NameKey → Prop
  | .Root => True
  | .Str p s => p.val < arenaLen ev.name_keys ∧ ∃ str, strToUTF8? s = some str
  | .Num p _ => p.val < arenaLen ev.name_keys

/-- Interning a live key keeps the name keys consistent. -/
private theorem keysOK_internIn {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} (hk : NameKeysOK ev) (hkey : KeyLive ev key)
    (h : env.Environment.intern_name_in ev key buf true = Result.ok (n, ev', buf')) : NameKeysOK ev' := by
  obtain ⟨hnt', hget, -, hxk⟩ := intern_name_tables hk.tables h
  obtain ⟨hcells, -, -⟩ := intern_name_shape hk.tables h
  have hnames := (intern_name_facts hk.tables h).2.1
  have hstr : ∀ i p s, arenaCell ev'.name_keys i = some (.Str p s) → p.val < i := by
    intro i p s hc
    rcases hcells i _ hc with hc | ⟨rfl, -, rfl, -⟩
    · exact hk.strParent i p s hc
    · exact hkey.1
  have hnum : ∀ i p k, arenaCell ev'.name_keys i = some (.Num p k) → p.val < i := by
    intro i p k hc
    rcases hcells i _ hc with hc | ⟨rfl, -, rfl, -⟩
    · exact hk.numParent i p k hc
    · exact hkey
  refine ⟨hnt', hstr, hnum, fun i p s hc => ?_, fun sp hsp m q hd hq => ?_⟩
  · rcases hcells i _ hc with hc | ⟨rfl, -, rfl, -⟩
    · exact hk.utf8 i p s hc
    · exact hkey.2
  · -- the text is mapped to some slot, which is then the slot denoting the spelling
    suffices hm : ∃ m', nameGet ev' q = Result.ok (some m') by
      obtain ⟨m', hm'⟩ := hm
      rw [spelling_of_mapped hnt' hsp hd hq hm'] at hm'
      exact hm'
    have hkm : ∃ x, arenaCell ev'.name_keys m.val = some x := by cases hd <;> exact ⟨_, ‹_›⟩
    obtain ⟨x, hx⟩ := hkm
    rcases hcells m.val x hx with hold | ⟨_, _, _, d, hd', hmd⟩
    · have hlt : m.val < arenaLen ev.name_keys := hk.tables.2.1.some_lt hold
      have hagree : ∀ i < arenaLen ev.name_keys, arenaCell ev'.name_keys i = arenaCell ev.name_keys i := by
        intro i hi
        obtain ⟨y, hy⟩ := arenaCell_of_lt hk.tables.2.1 hi
        rw [hy, hxk i y hy]
      have hdo := denotes_restrict hagree hstr hnum hd hlt
      obtain ⟨q0, hq0⟩ := arenaCell_of_lt hk.tables.1 (hk.tables.2.2.1 ▸ hlt)
      have hqq : q0 = q := Option.some.inj ((hnames _ _ hq0).symm.trans hq)
      subst hqq
      have hold' := hk.spelling sp hsp m q0 hdo hq0
      rcases hget q0 with hg | ⟨_, _, _, hg⟩
      · exact ⟨m, hg.trans hold'⟩
      · exact ⟨_, hg⟩
    · rw [hq] at hd'
      cases Option.some.inj hd'
      exact hmd rfl

/-- Interning a string component under a live parent (with no compact interner) keeps the name keys consistent. -/
theorem NameKeysOK.strName {ev ev' : env.Environment} {pre n : U32} {part : Str} (hk : NameKeysOK ev)
    (hcomp : ev.compact_name_intern = none)
    (hpre : pre.val < arenaLen ev.name_keys) (hutf : ∃ str, strToUTF8? part = some str)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    NameKeysOK ev' ∧ ev'.compact_name_intern = none := by
  obtain ⟨buf, buf', hin⟩ := str_name_intern hcomp h
  exact ⟨keysOK_internIn hk (key := .Str pre part) ⟨hpre, hutf⟩ hin, str_name_compact hcomp h⟩

/-- Interning a numeric component under a live parent (with no compact interner) keeps the name keys consistent. -/
theorem NameKeysOK.numName {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hk : NameKeysOK ev) (hcomp : ev.compact_name_intern = none) (hpre : pre.val < arenaLen ev.name_keys)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    NameKeysOK ev' ∧ ev'.compact_name_intern = none := by
  obtain ⟨buf, buf', hin⟩ := num_name_intern hcomp h
  exact ⟨keysOK_internIn hk (key := .Num pre num) hpre hin, num_name_compact hcomp h⟩

end Layered.Session

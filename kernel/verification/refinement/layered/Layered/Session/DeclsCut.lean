import Layered.Session.Reach
import Layered.Session.Spelling

/-!
# Literal support name spellings
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.SessionTheory
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms Leap.Refinement.Levels

namespace Layered.Session

theorem natLit_strLit : ∀ nm ∈ natLitNames, nm ∈ strLitNames := by decide

theorem strLit_fixed : ∀ nm ∈ strLitNames, nm ∈ fixedSpellings := by decide

/-- The unescaped dotted text of a name with a string last component. -/
theorem toStringWithSep_str (p : Lean.Name) (s : String) (hp : p ≠ .anonymous) :
    (Lean.Name.str p s).toStringWithSep "." false = p.toStringWithSep "." false ++ "." ++ s := by
  cases p with
  | anonymous => exact absurd rfl hp
  | str _ _ => rfl
  | num _ _ => rfl

/-- The unescaped dotted text of a plain name has its display bytes. -/
theorem plain_text_bytes : ∀ {nm : Lean.Name}, PlainName nm → nm ≠ .anonymous →
    (nm.toStringWithSep "." false).toList.map Char.toNat = joinBytes nm
  | .anonymous, _, h => absurd rfl h
  | .num _ _, h, _ => h.elim
  | .str p c, ⟨hp, _⟩, _ => by
    cases p with
    | anonymous => rfl
    | str p' c' =>
      rw [toStringWithSep_str _ _ (by simp), String.toList_append, String.toList_append, List.map_append,
        List.map_append, plain_text_bytes hp (by simp)]
      simp only [joinBytes, cb, List.append_assoc]
      rfl
    | num _ _ => exact hp.elim

theorem strLit_len : ∀ nm ∈ strLitNames, (joinBytes nm).length ≤ 1000 := by decide

/-- The text of a literal support name is its display bytes. -/
theorem bv_strLit {nm : Lean.Name} (hnm : nm ∈ strLitNames) :
    bv (toStr (nm.toStringWithSep "." false)) = joinBytes nm := by
  obtain ⟨hpl, hne⟩ := fixed_plain nm (strLit_fixed nm hnm)
  have hb := plain_text_bytes hpl hne
  have hlen : (nm.toStringWithSep "." false).length ≤ 1000 := by
    have h := congrArg List.length hb
    rw [List.length_map, String.length_toList] at h
    rw [h]
    exact strLit_len nm hnm
  have ha : ∀ c ∈ (nm.toStringWithSep "." false).toList, c.toNat < 128 := fun c hc =>
    joinBytes_lt hpl _ (hb ▸ List.mem_map_of_mem (f := Char.toNat) hc)
  unfold bv
  rw [toStr_ascii (lit_fits _ hlen) ha, hb]

end Layered.Session

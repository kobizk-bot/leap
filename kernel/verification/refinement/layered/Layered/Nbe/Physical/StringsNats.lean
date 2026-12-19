import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesC1
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L014_0

/-!
# Batch C1 (`StringsNats`): String Expansion and `as_nat` / `nat_from_whnf`

Proves the `Proof.Core` step theorems for the string and numeral components:
- `string_list_loop_step`
- `string_list_step`
- `string_constructor_step`
- `as_nat_step`
- `nat_from_whnf_loop_step` (the successor scan `nat_from_whnf_loop0`) and `nat_from_whnf_loop1_spec`
- `nat_from_whnf_step`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Small Pure Helpers -/

private theorem closed_of_named {W : World} {n : U32} {us : List Lvl} {c : CVal}
    (h : W.Named n us c) : Closed c := by
  obtain ⟨cls, _, rfl⟩ := h
  intro k
  exact .neutral .const (by simp)

private theorem usableBy_indep_eq {o : LocalOrigin} (h : UsableBy .independent o) :
    o = .independent := by
  cases o with
  | independent => rfl
  | dependent c =>
    have h0 := h (Δ := ⟨0, [], 0, false, false, fun _ => none, c + 1⟩) trivial
    change c + 1 = c at h0
    omega

private theorem scopedBy_closed2 {a b c : CVal} (ha : Closed a) (hb : Closed b)
    (hc : ScopedBy (fun k => a.Below k ∧ b.Below k) c) : Closed c :=
  fun k => hc k ⟨ha k, hb k⟩

private theorem array_empty_to_slice_val :
    (Array.to_slice (Std.Array.empty U32)).val = [] := by
  simp [Array.to_slice, Std.Array.empty]

private theorem array_one_zero_to_slice_val :
    (Array.to_slice (Array.make 1#usize [0#u32])).val = [0#u32] := by
  simp [Array.to_slice, Array.make]

private theorem evidence_of_usable {W L o₁ o₂ f}
    (hu : UsableBy o₁ o₂) (h : Evidence W L o₂ f) : Evidence W L o₁ f :=
  fun Δ hcur hal => h Δ hcur (hu Δ hal)

private theorem cast_fromChar_u32_val (c : Char) :
    (UScalar.cast_fromChar .U32 c).val = c.toNat := by
  unfold UScalar.cast_fromChar
  change (BitVec.ofNat 32 c.toNat).toNat = c.toNat
  rw [BitVec.toNat_ofNat]
  have hlt : c.toNat < 2 ^ 32 := by have := c.val.toBitVec.isLt; exact this
  exact Nat.mod_eq_of_lt hlt

/-! ### Forward `Chars` iteration -/

/-- UTF-8 bytes (as Aeneas `U8` values) of a character list. -/
private def charsBytes (cs : List Char) : List U8 :=
  (String.ofList cs).toByteArray.toList.map
    (fun b => U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega))

private theorem map_uint8_ofNat_u8_ofNatCore (bs : List UInt8) :
    (bs.map (fun b => U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega))).map
      (fun b => UInt8.ofNat b.val) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, ih]
    congr 1
    apply UInt8.eq_of_toBitVec_eq
    simp [UInt8.ofNat]

private theorem byteArray_toList_loop_eq (b : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  by_cases hi : i < b.size
  · simp only [hi, ↓reduceIte]
    have ih := byteArray_toList_loop_eq b (i + 1) (b.get! i :: acc)
    rw [ih]
    have hlt : i < b.data.toList.length := by rw [Array.length_toList]; exact hi
    have hget : b.get! i = b.data.toList[i] := by
      change b.data[i]! = b.data.toList[i]
      rw [getElem!_pos b.data i hi, Array.getElem_toList]
    rw [hget, List.reverse_cons, List.append_assoc, List.singleton_append,
      ← List.cons_getElem_drop_succ (h := hlt)]
  · simp only [hi, ↓reduceIte]
    have hge : b.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt hi
    simp only [List.drop_eq_nil_of_le hge, List.append_nil]
termination_by b.size - i

private theorem byteArray_toList_eq_data_toList (b : ByteArray) :
    b.toList = b.data.toList := by
  simpa [ByteArray.toList] using byteArray_toList_loop_eq b 0 []

private theorem byteArray_toList_append (a b : ByteArray) :
    (a ++ b).toList = a.toList ++ b.toList := by
  rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList,
    byteArray_toList_eq_data_toList]
  rw [ByteArray.data_append, Array.toList_append]

private theorem charsBytes_append (xs ys : List Char) :
    charsBytes (xs ++ ys) = charsBytes xs ++ charsBytes ys := by
  simp only [charsBytes, ← List.map_append]
  congr 1
  have hstr : String.ofList (xs ++ ys) = String.ofList xs ++ String.ofList ys := by
    simp [String.ofList_append]
  rw [hstr, String.toByteArray_append, byteArray_toList_append]

private theorem charsBytes_singleton_length (c : Char) :
    (charsBytes [c]).length = c.utf8Size := by
  simp only [charsBytes, List.length_map, ByteArray.length_toList, String.size_toByteArray]
  have hsing : String.ofList [c] = "".push c := rfl
  rw [hsing, String.utf8ByteSize_push, String.utf8ByteSize_empty, Nat.zero_add]

private theorem charsBytes_nil : charsBytes [] = [] := by
  have h := charsBytes_append [] []
  simp only [List.append_nil] at h
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  exact List.eq_nil_of_length_eq_zero (by omega)

private theorem fromUTF8_charsBytes (cs : List Char) :
    String.fromUTF8? ⟨((charsBytes cs).map (fun b => UInt8.ofNat b.val)).toArray⟩ =
      some (String.ofList cs) := by
  have hba : ByteArray.mk ((List.map (fun b => UInt8.ofNat b.val) (charsBytes cs)).toArray) =
      (String.ofList cs).toByteArray := by
    unfold charsBytes
    rw [map_uint8_ofNat_u8_ofNatCore, byteArray_toList_eq_data_toList, Array.toArray_toList]
  rw [hba, String.fromUTF8?, dite_eq_left_of_eq_true (eq_true (String.ofList cs).isValidUTF8)]
  rfl

private theorem chars_next_cons {sl : Slice U8} {i : Nat} {x : Char} {rest : List Char}
    (h : sl.val.drop i = charsBytes (x :: rest)) :
    core.str.iter.IteratorChars.next ⟨⟨sl, i⟩⟩ = ok (some x, ⟨⟨sl, i + x.utf8Size⟩⟩) ∧
      sl.val.drop (i + x.utf8Size) = charsBytes rest := by
  have hsplit : charsBytes (x :: rest) = charsBytes [x] ++ charsBytes rest := by
    rw [← charsBytes_append]; rfl
  have hlen := charsBytes_singleton_length x
  have hpos := Char.utf8Size_pos x
  have hlt : i < sl.val.length := by
    have h0 : 0 < (sl.val.drop i).length := by
      rw [h, hsplit, List.length_append, hlen]; omega
    simp only [List.length_drop] at h0; omega
  refine ⟨?_, ?_⟩
  · unfold core.str.iter.IteratorChars.next
    simp only [hlt, ↓reduceIte, h, fromUTF8_charsBytes, String.toList_ofList, List.head?_cons]
  · have hdd : sl.val.drop (i + x.utf8Size) = (sl.val.drop i).drop x.utf8Size := by
      simp [List.drop_drop]
    rw [hdd, h, hsplit, List.drop_left' hlen]

private theorem chars_next_nil {sl : Slice U8} {i : Nat} (h : sl.val.drop i = []) :
    core.str.iter.IteratorChars.next ⟨⟨sl, i⟩⟩ = ok (none, ⟨⟨sl, i⟩⟩) := by
  have hge : ¬ i < sl.val.length := by
    have := List.drop_eq_nil_iff.mp h; omega
  unfold core.str.iter.IteratorChars.next
  simp only [hge, ↓reduceIte]

private theorem iterToList_chars :
    ∀ (cs : List Char) (sl : Slice U8) (i : Nat) (acc r : List Char),
      sl.val.drop i = charsBytes cs →
      alloc.vec.FromIteratorVec.iterToList core.iter.traits.iterator.IteratorChars ⟨⟨sl, i⟩⟩ acc = ok r →
      r = acc.reverse ++ cs
  | [], sl, i, acc, r, hd, h => by
    rw [charsBytes_nil] at hd
    unfold alloc.vec.FromIteratorVec.iterToList at h
    simp only [core.iter.traits.iterator.IteratorChars, chars_next_nil hd, bind_ok] at h
    simpa using (Result.ok_injective h).symm
  | x :: rest, sl, i, acc, r, hd, h => by
    obtain ⟨hn, hd'⟩ := chars_next_cons hd
    unfold alloc.vec.FromIteratorVec.iterToList at h
    simp only [core.iter.traits.iterator.IteratorChars, hn, bind_ok] at h
    have := iterToList_chars rest sl _ (x :: acc) r hd' h
    simpa using this

/-- Collecting the characters of a string's UTF-8 encoding yields its characters. -/
private theorem chars_collect_toList {text : String} {s : Str} {c : core.str.iter.Chars}
    {v : alloc.vec.Vec Char}
    (hs : StdModel.strOfString text = ok s) (hc : core.str.Str.chars s = ok c)
    (hv : core.iter.traits.iterator.Iterator.collect.default core.iter.traits.iterator.IteratorChars
      (core.iter.traits.collect.FromIteratorVec Char) c = ok v) :
    v.val = text.toList := by
  unfold StdModel.strOfString at hs
  dsimp only at hs
  split at hs
  · cases Result.ok_injective hs
    unfold core.str.Str.chars at hc
    cases Result.ok_injective hc
    unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
      alloc.vec.FromIteratorVec.from_iter at hv
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hv
    obtain ⟨l, hl, hv⟩ := bind_eq_ok hv
    have hlEq := iterToList_chars text.toList _ 0 [] l
      (by simp [Slice.from_val, charsBytes, String.ofList_toList]) hl
    simp only [List.reverse_nil, List.nil_append] at hlEq
    split at hv
    · cases Result.ok_injective hv
      simp [alloc.vec.Vec.from_val, hlEq]
    · simp at hv
  · simp at hs

/-- A string literal handle reads the UTF-8 encoding of the world's string node. -/
private theorem str_literal_world_sn {W G Δ} {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {sa : alloc.sync.Arc String} {s1 : Str}
    (hinv : Inv W G Δ en) (hvw : nbe.Engine.view en = ok vw)
    (hsa : W.node e = some (.Str sa)) (h : nbe.View.str_literal vw e = ok s1) :
    StdModel.strOfString sa = ok s1 := by
  have h0 := h
  unfold nbe.View.str_literal at h0
  obtain ⟨st, -, h0⟩ := bind_eq_ok h0
  obtain ⟨pn, hpn, -⟩ := bind_eq_ok h0
  obtain ⟨n, hWn, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hN, hStr⟩ := hinv.world.packed vw e pn hvw hpn
  rw [hsa] at hWn
  cases hWn
  cases hk : pn.kind with
  | Str =>
    obtain ⟨s, hs, hlit⟩ := hStr hk
    cases hs
    exact hlit s1 h
  | Bound => cases hB hk
  | Free => cases hF hk
  | «Sort» => cases hS hk
  | Const => obtain ⟨us, hus, -⟩ := hC hk; cases hus
  | App => cases hA hk
  | Lam => cases hL hk
  | Pi => cases hP hk
  | Let => obtain ⟨v, b, hv, -⟩ := hLet hk; cases hv
  | Proj => obtain ⟨tn, idx, hv, -⟩ := hPr hk; cases hv
  | Nat => obtain ⟨bv, hv, -⟩ := hN hk; cases hv

/-! ### 2. `string_list_loop` and `string_list` -/

theorem string_list_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StringListLoopSpec W (Proof.Core.string_list_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.string_list_loop.eq_body]
  intro G Δ en chars of_nat list cons i cnC lVal c1Val ch co cn chC coC out hinv hile
    hOfR hOfCl hOfO hListR hListCl hListO hCo2R hCo2Cl hCo2O hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
    hCo2Ev hListEv hcall
  core_opaque dsimp only [Proof.Core.string_list_loop.body] at hcall
  by_cases hi : i > 0#usize
  · rw [ite_eq_left hi] at hcall
    have hpos : 0 < i.val := hi
    obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
    have hi1Val : i1.val = i.val - 1 := by
      rw [← Result.ok_injective hi1]
      exact Leap.Refinement.Models.uscalar_wrapping_sub_val i 1#usize hpos
    obtain ⟨c7, hc7, hcall⟩ := bind_eq_ok hcall
    have hlt1 : i.val - 1 < chars.val.length := by omega
    have hc7Eq : chars.val[i.val - 1]'hlt1 = c7 := by
      have hg := vec_index_usize_eq hc7
      rw [hi1Val, List.getElem?_eq_getElem hlt1] at hg
      exact Option.some.inj hg
    have hdrop : chars.val.drop i1.val = c7 :: chars.val.drop i.val := by
      rw [hi1Val, List.drop_eq_getElem_cons hlt1, hc7Eq, Nat.sub_add_cancel hpos]
    simp only [lift, bind_ok] at hcall
    obtain ⟨bu, hbu, hcall⟩ := bind_eq_ok hcall
    have hbuVal : bu.val = c7.toNat := by
      simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from_spec, Result.ok.injEq] at hbu
      rw [← hbu, cast_fromChar_u32_val]
    obtain ⟨⟨code, self1⟩, hnat, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hCodeR, hCodeO⟩ := Inv.of_nat hinv hnat
    rw [hbuVal] at hCodeR
    have hOfR1 : ReadsVal (EngineRd self1) of_nat cnC := hOfR.mono hp1.ext
    have hOfO1 : G1.handles.val of_nat = .independent := (hp1.ghost.valOrigin hOfR).trans hOfO
    have hCnCl : Closed cnC := closed_of_named hNmCn
    obtain ⟨⟨r1, self2⟩, happ1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G2, hp2, happ1Post⟩ := hc.apply hp1.inv hOfR1 hCodeR (hCnCl _) .nat
      (by rw [hOfO1]; trivial) (by rw [hCodeO]; trivial) happ1
    cases r1 with
    | Err err =>
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by
        cases heq; exact ⟨G2, hp1.trans hp2, (show FailureIn W G2 Δ self2 err by receipt)⟩,
        fun _ _ heq => nomatch heq⟩
    | Ok val =>
      obtain ⟨Ch, hChR, hChSc, hChU, hChEv⟩ := happ1Post
      rw [hOfO1, hCodeO, LocalOrigin.join_independent_left] at hChU hChEv
      have hChO : G2.handles.val val = .independent := usableBy_indep_eq hChU
      have hChCl : Closed Ch := scopedBy_closed2 hCnCl (fun _ => .nat) hChSc
      have hp02 := hp1.trans hp2
      have hCo2R2 : ReadsVal (EngineRd self2) cons c1Val := hCo2R.mono hp02.ext
      have hCo2O2 : G2.handles.val cons = .independent := (hp02.ghost.valOrigin hCo2R).trans hCo2O
      obtain ⟨⟨r2, self3⟩, happ2, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G3, hp3, happ2Post⟩ := hc.apply hp2.inv hCo2R2 hChR (hCo2Cl _) (hChCl _)
        (by rw [hCo2O2]; trivial) (by rw [hChO]; trivial) happ2
      have hp03 := hp02.trans hp3
      cases r2 with
      | Err err =>
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by
          cases heq; exact ⟨G3, hp03, (show FailureIn W G3 Δ self3 err by receipt)⟩,
          fun _ _ heq => nomatch heq⟩
      | Ok val1 =>
        obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := happ2Post
        rw [hCo2O2, hChO, LocalOrigin.join_independent_left] at hPU hPEv
        have hPO : G3.handles.val val1 = .independent := usableBy_indep_eq hPU
        have hPCl : Closed P := scopedBy_closed2 hCo2Cl hChCl hPSc
        have hListR3 : ReadsVal (EngineRd self3) list lVal := hListR.mono hp03.ext
        have hListO3 : G3.handles.val list = .independent := (hp03.ghost.valOrigin hListR).trans hListO
        obtain ⟨⟨r3, self4⟩, happ3, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G4, hp4, happ3Post⟩ := hc.apply hp3.inv hPR hListR3 (hPCl _) (hListCl _)
          (by rw [hPO]; trivial) (by rw [hListO3]; trivial) happ3
        have hp04 := hp03.trans hp4
        cases r3 with
        | Err err =>
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by
            cases heq; exact ⟨G4, hp04, (show FailureIn W G4 Δ self4 err by receipt)⟩,
            fun _ _ heq => nomatch heq⟩
        | Ok val2 =>
          obtain ⟨rVal', hR'R, hR'Sc, hR'U, hR'Ev⟩ := happ3Post
          rw [hPO, hListO3, LocalOrigin.join_independent_left] at hR'U hR'Ev
          have hR'O : G4.handles.val val2 = .independent := usableBy_indep_eq hR'U
          have hR'Cl : Closed rVal' := scopedBy_closed2 hPCl hListCl hR'Sc
          have hStrEv4 : Evidence W G4.locals .independent
              (.strList false (chars.val.drop i1.val) rVal') := by
            rw [hdrop]
            intro Δ' hcur _
            have hL4 := Evidence.mono_locals hp04.ghost.locals hListEv Δ' hcur trivial
            have hCo24 := Evidence.mono_locals hp04.ghost.locals hCo2Ev Δ' hcur trivial
            have hCh4 := Evidence.mono_locals (hp3.trans hp4).ghost.locals hChEv Δ' hcur trivial
            have hP4 := Evidence.mono_locals hp4.ghost.locals hPEv Δ' hcur trivial
            have hR4 := hR'Ev Δ' hcur trivial
            exact .strCons (T := .sort Lvl.zero) hL4 hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
              hCo24 hCh4 hP4 hR4 (fun h => by cases h)
          have hrec := hc.string_list_loop hp4.inv (by omega)
            (hOfR.mono hp04.ext) hOfCl ((hp04.ghost.valOrigin hOfR).trans hOfO)
            hR'R hR'Cl hR'O
            (hCo2R.mono hp04.ext) hCo2Cl ((hp04.ghost.valOrigin hCo2R).trans hCo2O)
            hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
            (Evidence.mono_locals hp04.ghost.locals hCo2Ev) hStrEv4 hcall
          refine ⟨fun r en' heq => ?_, fun vOut en' heq => ?_⟩
          · obtain ⟨G', hp', hr⟩ := hrec.1 r en' heq
            exact ⟨G', hp04.trans hp', hr⟩
          · obtain ⟨G', a, hp', h1, h2, h3, h4⟩ := hrec.2 vOut en' heq
            exact ⟨G', a, hp04.trans hp', h1, h2, h3, h4⟩
  · rw [ite_eq_right hi] at hcall
    have hzero : i.val = 0 := by have : ¬ (0 < i.val) := hi; omega
    cases Result.ok_injective hcall
    refine ⟨fun _ _ heq => (nomatch heq), fun vOut en' heq => ?_⟩
    cases heq
    exact ⟨G, lVal, EnginePost.refl hinv, hListR, hListCl, hListO, by simpa [hzero] using hListEv⟩

theorem string_list_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StringListSpec W (Proof.Core.string_list (Proof.Core.body fs)) := by
  rw [Proof.Core.string_list.eq_body]
  intro G Δ en en' s e r hinv hReadS hcall
  core_opaque dsimp only [Proof.Core.string_list.body] at hcall
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  simp only [hvw, bind_ok] at hcall
  obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  have hStrEq : v1 = .Str e := by
    cases hReadS with
    | str hsv0 => rw [hsv] at hsv0; exact Option.some.inj hsv0
  subst hStrEq
  obtain ⟨text, hWNode⟩ := hinv.extra.valsStr s e hsv
  obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨chIt, hchIt, hcall⟩ := bind_eq_ok hcall
  obtain ⟨chars, hchars, hcall⟩ := bind_eq_ok hcall
  have hcharsVal : chars.val = text.toList :=
    chars_collect_toList (str_literal_world_sn hinv hvw hWNode hs1) hchIt hchars
  obtain ⟨⟨rParts, self1⟩, hparts, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hpS, hself1Ok, hpartsPost⟩ := Inv.of_string_parts hinv hparts
  cases rParts with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, hpS, (by receipt)⟩
  | Ok parts =>
    have hself1Eq := hself1Ok parts rfl
    subst self1
    rcases parts with ⟨char_, nil, cons, of_nat, of_list⟩
    obtain ⟨hKnCh, hKnNi, hKnCo, hKnCn, hKnOl⟩ := hpartsPost
    simp only [lift, bind_ok] at hcall
    obtain ⟨⟨char_ty, self2⟩, hnm1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G2, cCh, hp2, hFitsCh, hChR, hChO⟩ :=
      Inv.of_named_empty hinv array_empty_to_slice_val hnm1
    obtain ⟨⟨nil1, self3⟩, hnm2, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G3, cNi, hp3, hFitsNi, hNiR, hNiO⟩ :=
      Inv.of_named_one_zero hp2.inv array_one_zero_to_slice_val hnm2
    obtain ⟨⟨cons1, self4⟩, hnm3, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G4, cCo, hp4, hFitsCo, hCoR, hCoO⟩ :=
      Inv.of_named_one_zero hp3.inv array_one_zero_to_slice_val hnm3
    obtain ⟨⟨of_nat1, self5⟩, hnm4, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G5, cCn, hp5, hFitsCn, hCnR, hCnO⟩ :=
      Inv.of_named_empty hp4.inv array_empty_to_slice_val hnm4
    have hp05 := hp2.trans (hp3.trans (hp4.trans hp5))
    have hNmCh : W.Named char_ [] (.neutral (.const char_ [] cCh) []) := ⟨cCh, hFitsCh, rfl⟩
    have hNmNi : W.Named nil [Lvl.zero] (.neutral (.const nil [Lvl.zero] cNi) []) := ⟨cNi, hFitsNi, rfl⟩
    have hNmCo : W.Named cons [Lvl.zero] (.neutral (.const cons [Lvl.zero] cCo) []) := ⟨cCo, hFitsCo, rfl⟩
    have hNmCn : W.Named of_nat [] (.neutral (.const of_nat [] cCn) []) := ⟨cCn, hFitsCn, rfl⟩
    have hChCl : Closed (.neutral (.const char_ [] cCh) []) := closed_of_named hNmCh
    have hNiCl : Closed (.neutral (.const nil [Lvl.zero] cNi) []) := closed_of_named hNmNi
    have hCoCl : Closed (.neutral (.const cons [Lvl.zero] cCo) []) := closed_of_named hNmCo
    have hChR5 := hChR.mono (hp3.trans (hp4.trans hp5)).ext
    have hChO5 := ((hp3.trans (hp4.trans hp5)).ghost.valOrigin hChR).trans hChO
    have hNiR5 := hNiR.mono (hp4.trans hp5).ext
    have hNiO5 := ((hp4.trans hp5).ghost.valOrigin hNiR).trans hNiO
    obtain ⟨⟨r1, self6⟩, happ1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G6, hp6, happ1Post⟩ := hc.apply hp5.inv hNiR5 hChR5 (hNiCl _) (hChCl _)
      (by rw [hNiO5]; trivial) (by rw [hChO5]; trivial) happ1
    have hp06 := hp05.trans hp6
    cases r1 with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G6, hp06, (by receipt)⟩
    | Ok val1 =>
      obtain ⟨l0, hl0R, hl0Sc, hl0U, hl0Ev⟩ := happ1Post
      rw [hNiO5, hChO5, LocalOrigin.join_independent_left] at hl0U hl0Ev
      have hl0O : G6.handles.val val1 = .independent := usableBy_indep_eq hl0U
      have hl0Cl : Closed l0 := scopedBy_closed2 hNiCl hChCl hl0Sc
      have hStr0 : Evidence W G6.locals .independent (.strList false [] l0) := by
        intro Δ' hcur _
        exact .strNil (T := .sort Lvl.zero) hKnCh hKnNi hKnCo.1 hKnCn.1 hKnOl hNmCh hNmNi
          (hl0Ev Δ' hcur trivial) (fun h => by cases h)
      have hp46 := hp5.trans hp6
      have hCoR7 := hCoR.mono hp46.ext
      have hCoO7 := (hp46.ghost.valOrigin hCoR).trans hCoO
      have hChR7 := hChR.mono (hp3.trans (hp4.trans hp46)).ext
      have hChO7 := ((hp3.trans (hp4.trans hp46)).ghost.valOrigin hChR).trans hChO
      obtain ⟨⟨r2, self8⟩, happ2, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G8, hp8, happ2Post⟩ := hc.apply hp6.inv hCoR7 hChR7 (hCoCl _) (hChCl _)
        (by rw [hCoO7]; trivial) (by rw [hChO7]; trivial) happ2
      have hp08 := hp06.trans hp8
      cases r2 with
      | Err err =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G8, hp08, (by receipt)⟩
      | Ok val2 =>
        obtain ⟨c1Val, hc1R, hc1Sc, hc1U, hc1Ev⟩ := happ2Post
        rw [hCoO7, hChO7, LocalOrigin.join_independent_left] at hc1U hc1Ev
        have hc1O : G8.handles.val val2 = .independent := usableBy_indep_eq hc1U
        have hc1Cl : Closed c1Val := scopedBy_closed2 hCoCl hChCl hc1Sc
        obtain ⟨s6, hs6, hcall⟩ := bind_eq_ok hcall
        have hp58 := hp6.trans hp8
        have hStr08 := Evidence.mono_locals hp8.ghost.locals hStr0
        have hloop := hc.string_list_loop hp8.inv (Nat.le_refl _)
          (hCnR.mono hp58.ext) (closed_of_named hNmCn) ((hp58.ghost.valOrigin hCnR).trans hCnO)
          (hl0R.mono hp8.ext) hl0Cl ((hp8.ghost.valOrigin hl0R).trans hl0O)
          hc1R hc1Cl hc1O
          hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn hc1Ev
          (by
            have hlen : (alloc.vec.Vec.len chars).val = chars.val.length := by
              simp [alloc.vec.Vec.len]
            rw [hlen, List.drop_length]; exact hStr08) hs6
        cases s6 with
        | inl p =>
          rcases p with ⟨r6, e6⟩
          obtain ⟨G9, hp9, hr9⟩ := hloop.1 r6 e6 rfl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          refine ⟨G9, hp08.trans hp9, ?_⟩
          cases r6 with
          | Err f => exact hr9
          | Ok vOut =>
            obtain ⟨a, h1, h2, h3, h4⟩ := hr9
            exact ⟨text, a, hWNode, h1, h2, h3, hcharsVal ▸ h4⟩
        | inr p =>
          rcases p with ⟨v3, e6⟩
          obtain ⟨G9, a, hp9, h1, h2, h3, h4⟩ := hloop.2 v3 e6 rfl
          simp only [Aeneas.Std.uncurry_apply_pair] at hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨G9, hp08.trans hp9, text, a, hWNode, h1, h2, h3, hcharsVal ▸ h4⟩

/-! ### 3. `string_constructor` and `string_type` -/

/-! ### Twin replay of `string_list_step` over the pure member -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

/-- The twin's pure member of `nbe.Engine.string_list`. -/
noncomputable abbrev stringListMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.string_list.member

/-- `string_list_step` over the twin's pure member. -/
theorem string_list_stepP {W : World} {c : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hApply : ∀ q, AllReplies (LegalReply c own) q →
      ApplySpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (x1, x2, x3)))
    (hLoop : ∀ q, AllReplies (LegalReply c own) q →
      StringListLoopSpec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.string_list_loop.index) q (x1, x2, x3, x4, x5, x6)))
    (hStrLit : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {vw : nbe.View} {e : U32} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en → en.view = ok vw →
      (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal vw e).eval
          (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal vw e).entry q = ok (out, q') →
      AllReplies (LegalReply c own) q → nbe.View.str_literal vw e = ok out)
    (hParts : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_parts en).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_parts en).entry q = ok (out, q') →
      AllReplies (LegalReply c own) q → nbe.Engine.string_parts en = ok out)
    (hNamed : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {s : Slice U32} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n s).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n s).entry q = ok (out, q') →
      AllReplies (LegalReply c own) q → nbe.Engine.named en n s = ok out) :
    ∀ q, AllReplies (LegalReply c own) q →
      StringListSpec W (fun en s =>
        atCursor (fun x => (stringListMember x).evalWith cc (stringListMember x).entry) q (en, s)) := by
  intro q hleg G Δ en en' s e r hinv hReadS h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [stringListMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.string_list.member.eq_body] at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨v1, hv1, h⟩ := bind_lift_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  have hStrEq : v1 = .Str e := by
    cases hReadS with
    | str hsv0 => rw [hsv] at hsv0; exact Option.some.inj hsv0
  subst hStrEq
  obtain ⟨text, hWNode⟩ := hinv.extra.valsStr s e hsv
  dsimp only at h
  obtain ⟨vw2, hvw2, h⟩ := bind_lift_ok h
  rw [hvw] at hvw2
  cases Result.ok_injective hvw2
  obtain ⟨s1, q2, hstrT, h⟩ := bind_body_ok h
  have hstr : nbe.View.str_literal vw e = ok s1 := hStrLit hinv hvw hstrT hleg
  have hleg2 : AllReplies (LegalReply c own) q2 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hstrT; exact allReplies_suffix hleg
  obtain ⟨chIt, hchIt, h⟩ := bind_lift_ok h
  obtain ⟨chars, hchars, h⟩ := bind_lift_ok h
  have hcharsVal : chars.val = text.toList :=
    chars_collect_toList (str_literal_world_sn hinv hvw hWNode hstr) hchIt hchars
  obtain ⟨⟨rParts, self1⟩, q3, hpartsT, h⟩ := bind_body_ok h
  have hparts : nbe.Engine.string_parts en = ok (rParts, self1) := hParts hinv hpartsT hleg2
  have hleg3 : AllReplies (LegalReply c own) q3 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hpartsT; exact allReplies_suffix hleg2
  obtain ⟨hpS, hself1Ok, hpartsPost⟩ := Inv.of_string_parts hinv hparts
  dsimp only at h
  cases rParts with
  | Err err =>
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, hpS, hpartsPost⟩
  | Ok parts =>
    have hself1Eq := hself1Ok parts rfl
    subst hself1Eq
    rcases parts with ⟨char_, nil, cons, of_nat, of_list⟩
    obtain ⟨hKnCh, hKnNi, hKnCo, hKnCn, hKnOl⟩ := hpartsPost
    obtain ⟨sl1, hsl1, h⟩ := bind_lift_ok h
    obtain ⟨⟨char_ty, self2⟩, q4, hnm1T, h⟩ := bind_body_ok h
    have hnm1 := hNamed hpS.inv hnm1T hleg3
    have hleg4 : AllReplies (LegalReply c own) q4 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hnm1T; exact allReplies_suffix hleg3
    obtain ⟨G2, cCh, hp2, hFitsCh, hChR, hChO⟩ :=
      Inv.of_named_empty hpS.inv (by rw [← Result.ok_injective hsl1]; exact array_empty_to_slice_val) hnm1
    obtain ⟨sl2, hsl2, h⟩ := bind_lift_ok h
    obtain ⟨⟨nil1, self3⟩, q5, hnm2T, h⟩ := bind_body_ok h
    have hnm2 := hNamed hp2.inv hnm2T hleg4
    have hleg5 : AllReplies (LegalReply c own) q5 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hnm2T; exact allReplies_suffix hleg4
    obtain ⟨G3, cNi, hp3, hFitsNi, hNiR, hNiO⟩ :=
      Inv.of_named_one_zero hp2.inv (by rw [← Result.ok_injective hsl2]; exact array_one_zero_to_slice_val) hnm2
    obtain ⟨sl3, hsl3, h⟩ := bind_lift_ok h
    obtain ⟨⟨cons1, self4⟩, q6, hnm3T, h⟩ := bind_body_ok h
    have hnm3 := hNamed hp3.inv hnm3T hleg5
    have hleg6 : AllReplies (LegalReply c own) q6 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hnm3T; exact allReplies_suffix hleg5
    obtain ⟨G4, cCo, hp4, hFitsCo, hCoR, hCoO⟩ :=
      Inv.of_named_one_zero hp3.inv (by rw [← Result.ok_injective hsl3]; exact array_one_zero_to_slice_val) hnm3
    obtain ⟨sl4, hsl4, h⟩ := bind_lift_ok h
    obtain ⟨⟨of_nat1, self5⟩, q7, hnm4T, h⟩ := bind_body_ok h
    have hnm4 := hNamed hp4.inv hnm4T hleg6
    have hleg7 : AllReplies (LegalReply c own) q7 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hnm4T; exact allReplies_suffix hleg6
    obtain ⟨G5, cCn, hp5, hFitsCn, hCnR, hCnO⟩ :=
      Inv.of_named_empty hp4.inv (by rw [← Result.ok_injective hsl4]; exact array_empty_to_slice_val) hnm4
    have hp05 := hp2.trans (hp3.trans (hp4.trans hp5))
    have hNmCh : W.Named char_ [] (.neutral (.const char_ [] cCh) []) := ⟨cCh, hFitsCh, rfl⟩
    have hNmNi : W.Named nil [Lvl.zero] (.neutral (.const nil [Lvl.zero] cNi) []) := ⟨cNi, hFitsNi, rfl⟩
    have hNmCo : W.Named cons [Lvl.zero] (.neutral (.const cons [Lvl.zero] cCo) []) := ⟨cCo, hFitsCo, rfl⟩
    have hNmCn : W.Named of_nat [] (.neutral (.const of_nat [] cCn) []) := ⟨cCn, hFitsCn, rfl⟩
    have hChCl : Closed (.neutral (.const char_ [] cCh) []) := closed_of_named hNmCh
    have hNiCl : Closed (.neutral (.const nil [Lvl.zero] cNi) []) := closed_of_named hNmNi
    have hCoCl : Closed (.neutral (.const cons [Lvl.zero] cCo) []) := closed_of_named hNmCo
    have hChR5 := hChR.mono (hp3.trans (hp4.trans hp5)).ext
    have hChO5 := ((hp3.trans (hp4.trans hp5)).ghost.valOrigin hChR).trans hChO
    have hNiR5 := hNiR.mono (hp4.trans hp5).ext
    have hNiO5 := ((hp4.trans hp5).ghost.valOrigin hNiR).trans hNiO
    obtain ⟨⟨r1, self6⟩, q8, happ1T, h⟩ := bind_call_ok h
    have hleg8 : AllReplies (LegalReply c own) q8 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happ1T; exact allReplies_suffix hleg7
    obtain ⟨G6, hp6, happ1Post⟩ := (hApply q7 hleg7) hp5.inv hNiR5 hChR5 (hNiCl _) (hChCl _)
      (by rw [hNiO5]; trivial) (by rw [hChO5]; trivial) (atCursor_of happ1T)
    have hp06 := hp05.trans hp6
    dsimp only at h
    cases r1 with
    | Err err =>
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G6, hp06, happ1Post⟩
    | Ok val1 =>
      obtain ⟨l0, hl0R, hl0Sc, hl0U, hl0Ev⟩ := happ1Post
      rw [hNiO5, hChO5, LocalOrigin.join_independent_left] at hl0U hl0Ev
      have hl0O : G6.handles.val val1 = .independent := usableBy_indep_eq hl0U
      have hl0Cl : Closed l0 := scopedBy_closed2 hNiCl hChCl hl0Sc
      have hStr0 : Evidence W G6.locals .independent (.strList false [] l0) := by
        intro Δ' hcur _
        exact .strNil (T := .sort Lvl.zero) hKnCh hKnNi hKnCo.1 hKnCn.1 hKnOl hNmCh hNmNi
          (hl0Ev Δ' hcur trivial) (fun h => by cases h)
      have hp46 := hp5.trans hp6
      have hCoR7 := hCoR.mono hp46.ext
      have hCoO7 := (hp46.ghost.valOrigin hCoR).trans hCoO
      have hChR7 := hChR.mono (hp3.trans (hp4.trans hp46)).ext
      have hChO7 := ((hp3.trans (hp4.trans hp46)).ghost.valOrigin hChR).trans hChO
      obtain ⟨⟨r2, self8⟩, q9, happ2T, h⟩ := bind_call_ok h
      have hleg9 : AllReplies (LegalReply c own) q9 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happ2T; exact allReplies_suffix hleg8
      obtain ⟨G8, hp8, happ2Post⟩ := (hApply q8 hleg8) hp6.inv hCoR7 hChR7 (hCoCl _) (hChCl _)
        (by rw [hCoO7]; trivial) (by rw [hChO7]; trivial) (atCursor_of happ2T)
      have hp08 := hp06.trans hp8
      dsimp only at h
      cases r2 with
      | Err err =>
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G8, hp08, happ2Post⟩
      | Ok val2 =>
        obtain ⟨c1Val, hc1R, hc1Sc, hc1U, hc1Ev⟩ := happ2Post
        rw [hCoO7, hChO7, LocalOrigin.join_independent_left] at hc1U hc1Ev
        have hc1O : G8.handles.val val2 = .independent := usableBy_indep_eq hc1U
        have hc1Cl : Closed c1Val := scopedBy_closed2 hCoCl hChCl hc1Sc
        obtain ⟨s6, q10, hloopT, h⟩ := bind_call_ok h
        have hleg10 : AllReplies (LegalReply c own) q10 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hloopT; exact allReplies_suffix hleg9
        have hp58 := hp6.trans hp8
        have hStr08 := Evidence.mono_locals hp8.ghost.locals hStr0
        have hloop := (hLoop q9 hleg9) hp8.inv (Nat.le_refl _)
          (hCnR.mono hp58.ext) (closed_of_named hNmCn) ((hp58.ghost.valOrigin hCnR).trans hCnO)
          (hl0R.mono hp8.ext) hl0Cl ((hp8.ghost.valOrigin hl0R).trans hl0O)
          hc1R hc1Cl hc1O
          hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn hc1Ev
          (by
            have hlen : (alloc.vec.Vec.len chars).val = chars.val.length := by
              simp [alloc.vec.Vec.len]
            rw [hlen, List.drop_length]; exact hStr08) (atCursor_of hloopT)
        cases s6 with
        | inl p =>
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          rcases p with ⟨r6, e6⟩
          obtain ⟨G9, hp9, hr9⟩ := hloop.1 r6 e6 rfl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨G9, hp08.trans hp9, ?_⟩
          cases r6 with
          | Err f => exact hr9
          | Ok vOut =>
            obtain ⟨a, h1, h2, h3, h4⟩ := hr9
            exact ⟨text, a, hWNode, h1, h2, h3, hcharsVal ▸ h4⟩
        | inr p =>
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          rcases p with ⟨v3, e6⟩
          obtain ⟨G9, a, hp9, h1, h2, h3, h4⟩ := hloop.2 v3 e6 rfl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G9, hp08.trans hp9, text, a, hWNode, h1, h2, h3, hcharsVal ▸ h4⟩

theorem string_constructor_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StringCtorSpec W (Proof.Core.string_constructor (Proof.Core.body fs)) := by
  rw [Proof.Core.string_constructor.eq_body]
  intro G Δ en en' s e r hinv hReadS hcall
  core_opaque dsimp only [Proof.Core.string_constructor.body] at hcall
  obtain ⟨⟨b, self1⟩, hsup, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hp1, hsupPost⟩ := Inv.of_string_expansion_supported hinv hsup
  cases b with
  | false =>
    change ok (core.result.Result.Ok none, self1) = ok (r, en') at hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, hp1, trivial⟩
  | true =>
    have hWrap := (hsupPost rfl).2
    obtain ⟨⟨r1, self2⟩, hlist, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G2, hp2, hlistPost⟩ := hc.string_list hp1.inv (hReadS.mono hp1.ext) hlist
    have hp02 := hp1.trans hp2
    cases r1 with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G2, hp02, (by receipt)⟩
    | Ok val =>
      obtain ⟨text, vOut, hWNode, hOutR, hOutCl, hOutO, hOutEv⟩ := hlistPost
      obtain ⟨⟨r2, self3⟩, hparts, hcall⟩ := bind_eq_ok hcall
      obtain ⟨hpP, hokP, hpartsPost⟩ := Inv.of_string_parts hp2.inv hparts
      cases r2 with
      | Err err =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G2, hp02.trans hpP, hpartsPost⟩
      | Ok parts =>
        have hself3 := hokP parts rfl
        subst self3
        rcases parts with ⟨_, _, _, _, of_list⟩
        have hKnOl := hpartsPost.2.2.2.2
        have hWrapOl : W.StringWrapper of_list := hWrap of_list hKnOl.1
        simp only [lift, bind_ok] at hcall
        obtain ⟨⟨of_list1, self4⟩, hnm, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G4, cOl, hp4, hFitsOl, hOlR, hOlO⟩ :=
          Inv.of_named_empty hp2.inv array_empty_to_slice_val hnm
        have hp04 := hp02.trans hp4
        have hNmOl : W.Named of_list [] (.neutral (.const of_list [] cOl) []) := ⟨cOl, hFitsOl, rfl⟩
        have hOlCl : Closed (.neutral (.const of_list [] cOl) []) := closed_of_named hNmOl
        obtain ⟨⟨r3, self5⟩, happ, hcall⟩ := bind_eq_ok hcall
        obtain ⟨G5, hp5, happPost⟩ := hc.apply hp4.inv hOlR (hOutR.mono hp4.ext) (hOlCl _) (hOutCl _)
          (by rw [hOlO]; trivial) (by rw [(hp4.ghost.valOrigin hOutR).trans hOutO]; trivial) happ
        have hp05 := hp04.trans hp5
        obtain ⟨r4, hr4, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        cases r3 with
        | Err err =>
          unfold core.result.Result.map at hr4
          cases Result.ok_injective hr4
          exact ⟨G5, hp05, (by receipt)⟩
        | Ok vCtor =>
          unfold core.result.Result.map core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
            core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr4
          simp only [bind_ok] at hr4
          cases Result.ok_injective hr4
          obtain ⟨vc, hvcR, hvcSc, hvcU, hvcEv⟩ := happPost
          rw [hOlO, (hp4.ghost.valOrigin hOutR).trans hOutO, LocalOrigin.join_independent_left] at hvcU hvcEv
          refine ⟨G5, hp05, vc, hvcR, scopedBy_closed2 hOlCl hOutCl hvcSc, usableBy_indep_eq hvcU, ?_⟩
          intro Δ' hcur _
          have hL5 := Evidence.mono_locals (hp4.trans hp5).ghost.locals hOutEv Δ' hcur trivial
          have hApp5 := hvcEv Δ' hcur trivial
          exact .strCtor hWNode hL5 hWrapOl hNmOl hApp5

/-! ### Twin replay of `string_constructor_step` over the pure member -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

/-- The twin's pure member of `nbe.Engine.string_constructor`. -/
noncomputable abbrev stringCtorMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.string_constructor.member

/-- `string_constructor_step` over the twin's pure member: the group's callees at their members, the embedded
bodies' source equations on a legal cursor as hypotheses. -/
theorem string_constructor_stepP {W : World} {c : PureClosures} {o : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hStringList : ∀ q, AllReplies (LegalReply c o) q →
      StringListSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.string_list.index) q (x1, x2)))
    (hApply : ∀ q, AllReplies (LegalReply c o) q →
      ApplySpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (x1, x2, x3)))
    (hSup : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported en).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported en).entry q =
        ok (out, q') →
      AllReplies (LegalReply c o) q → nbe.Engine.impl.string_expansion_supported en = ok out)
    (hParts : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_parts en).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_parts en).entry q = ok (out, q') →
      AllReplies (LegalReply c o) q → nbe.Engine.string_parts en = ok out)
    (hNamed : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {s : Slice U32} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n s).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.named en n s).entry q = ok (out, q') →
      AllReplies (LegalReply c o) q → nbe.Engine.named en n s = ok out) :
    ∀ q, AllReplies (LegalReply c o) q →
      StringCtorSpec W (fun en s =>
        atCursor (fun x => (stringCtorMember x).evalWith cc (stringCtorMember x).entry) q (en, s)) := by
  intro q hleg G Δ en en' s e r hinv hReadS h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [stringCtorMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.string_constructor.member.eq_body] at h
  obtain ⟨⟨b, self1⟩, q2, hsupT, h⟩ := bind_body_ok h
  have hsup : nbe.Engine.impl.string_expansion_supported en = ok (b, self1) := hSup hinv hsupT hleg
  have hleg2 : AllReplies (LegalReply c o) q2 := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hsupT; exact allReplies_suffix hleg
  obtain ⟨hp1, hsupPost⟩ := Inv.of_string_expansion_supported hinv hsup
  cases b with
  | false =>
    rw [dite_eq_right Bool.false_ne_true] at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, hp1, trivial⟩
  | true =>
    rw [dite_eq_left rfl] at h
    have hWrap := (hsupPost rfl).2
    obtain ⟨⟨r1, self2⟩, q3, hlistT, h⟩ := bind_call_ok h
    have hleg3 : AllReplies (LegalReply c o) q3 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hlistT; exact allReplies_suffix hleg2
    obtain ⟨G2, hp2, hlistPost⟩ := (hStringList q2 hleg2) hp1.inv (hReadS.mono hp1.ext)
      (atCursor_of hlistT)
    have hp02 := hp1.trans hp2
    cases r1 with
    | Err err =>
      dsimp only at h
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp02, (by receipt)⟩
    | Ok val =>
      dsimp only at h
      obtain ⟨text, vOut, hWNode, hOutR, hOutCl, hOutO, hOutEv⟩ := hlistPost
      obtain ⟨⟨r2, self3⟩, q4, hpartsT, h⟩ := bind_body_ok h
      have hparts : nbe.Engine.string_parts self2 = ok (r2, self3) := hParts hp2.inv hpartsT hleg3
      have hleg4 : AllReplies (LegalReply c o) q4 := by
        obtain ⟨u, rfl⟩ := body_prefix _ _ hpartsT; exact allReplies_suffix hleg3
      obtain ⟨hpP, hokP, hpartsPost⟩ := Inv.of_string_parts hp2.inv hparts
      cases r2 with
      | Err err =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp02.trans hpP, hpartsPost⟩
      | Ok parts =>
        dsimp only at h
        have hself3 := hokP parts rfl
        subst self3
        rcases parts with ⟨_, _, _, _, of_list⟩
        have hKnOl := hpartsPost.2.2.2.2
        have hWrapOl : W.StringWrapper of_list := hWrap of_list hKnOl.1
        obtain ⟨s1, hs1, h⟩ := bind_lift_ok h
        obtain ⟨⟨of_list1, self4⟩, q5, hnmT, h⟩ := bind_body_ok h
        have hnm : nbe.Engine.named self2 of_list s1 = ok (of_list1, self4) :=
          hNamed hp2.inv hnmT hleg4
        have hleg5 : AllReplies (LegalReply c o) q5 := by
          obtain ⟨u, rfl⟩ := body_prefix _ _ hnmT; exact allReplies_suffix hleg4
        obtain ⟨G4, cOl, hp4, hFitsOl, hOlR, hOlO⟩ :=
          Inv.of_named_empty hp2.inv (by rw [← Result.ok_injective hs1]; exact array_empty_to_slice_val) hnm
        have hp04 := hp02.trans hp4
        have hNmOl : W.Named of_list [] (.neutral (.const of_list [] cOl) []) := ⟨cOl, hFitsOl, rfl⟩
        have hOlCl : Closed (.neutral (.const of_list [] cOl) []) := closed_of_named hNmOl
        obtain ⟨⟨r3, self5⟩, q6, happT, h⟩ := bind_call_ok h
        have hleg6 : AllReplies (LegalReply c o) q6 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happT; exact allReplies_suffix hleg5
        obtain ⟨G5, hp5, happPost⟩ := (hApply q5 hleg5) hp4.inv hOlR (hOutR.mono hp4.ext) (hOlCl _) (hOutCl _)
          (by rw [hOlO]; trivial) (by rw [(hp4.ghost.valOrigin hOutR).trans hOutO]; trivial) (atCursor_of happT)
        have hp05 := hp04.trans hp5
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨r4, hr4, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        cases r3 with
        | Err err =>
          unfold core.result.Result.map at hr4
          cases Result.ok_injective hr4
          exact ⟨G5, hp05, (by receipt)⟩
        | Ok vCtor =>
          unfold core.result.Result.map core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
            core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr4
          simp only [bind_ok] at hr4
          cases Result.ok_injective hr4
          obtain ⟨vc, hvcR, hvcSc, hvcU, hvcEv⟩ := happPost
          rw [hOlO, (hp4.ghost.valOrigin hOutR).trans hOutO, LocalOrigin.join_independent_left] at hvcU hvcEv
          refine ⟨G5, hp05, vc, hvcR, scopedBy_closed2 hOlCl hOutCl hvcSc, usableBy_indep_eq hvcU, ?_⟩
          intro Δ' hcur _
          have hL5 := Evidence.mono_locals (hp4.trans hp5).ghost.locals hOutEv Δ' hcur trivial
          have hApp5 := hvcEv Δ' hcur trivial
          exact .strCtor hWNode hL5 hWrapOl hNmOl hApp5

theorem as_nat_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    AsNatSpec W (Proof.Core.as_nat (Proof.Core.body fs)) := by
  rw [Proof.Core.as_nat.eq_body]
  intro G Δ en en' v a r hinv hRead hBel hAllow hcall
  core_opaque dsimp only [Proof.Core.as_nat.body] at hcall
  obtain ⟨⟨r1, self1⟩, hwhnf, hcall⟩ := bind_eq_ok hcall
  obtain ⟨G1, hp1, hwhnfPost⟩ := hc.whnf hinv hRead hBel hAllow hwhnf
  cases r1 with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hwhnfPost
    have hbBel : b.Below self1.d.val := hbSc _ (hp1.sameD ▸ hBel)
    have hbAllow : (G1.handles.val val).Allows Δ := hbU Δ hAllow
    obtain ⟨G2, hp2, hnatPost⟩ := hc.nat_from_whnf hp1.inv hbR hbBel hbAllow hcall
    refine ⟨G2, hp1.trans hp2, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok opt =>
      cases opt with
      | none => trivial
      | some bu =>
        have hEv1 : Evidence W G2.locals (G.handles.val v) (.whnf a b) :=
          Evidence.mono_locals hp2.ghost.locals hbEv
        have hEv2 : Evidence W G2.locals (G.handles.val v) (.asNat b bu.val) :=
          evidence_of_usable hbU hnatPost.1
        exact Evidence.asNat_of_whnf hEv1 hEv2

/-- Publishing the scanned successors as stuck needs no evidence. -/
theorem nat_from_whnf_loop1_spec {W G Δ} :
    ∀ {pending : alloc.vec.Vec nbe.V} {en en' : nbe.Engine},
      Inv W G Δ en → nbe.Engine.nat_from_whnf_loop1 pending en = ok en' →
      EnginePost W G Δ en en' G := by
  partial_induct nbe.Engine.nat_from_whnf_loop1
  intro loop ih pending en en' hinv h
  dsimp only at h
  obtain ⟨⟨o, pending1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact EnginePost.refl hinv
  | some node =>
    simp only [lift, bind_ok] at h
    obtain ⟨s, -, h⟩ := bind_eq_ok h
    split at h
    · simp only [nbe_stuck_eq, bind_ok] at h
      obtain ⟨_, write, h⟩ := bind_eq_ok h
      have hp := hinv.recordStep write (fun _ hneSt => absurd rfl hneSt)
      exact hp.trans (ih hp.inv h)
    · exact ih hinv h

/-- A successful comparison of a known name slot against `some c` reads the slot as `c`. -/
private theorem known_slot_of_eq {k : Option U32} {c : U32}
    (hb : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 (some c) k = ok true) :
    k = some c := by
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at hb
  cases k with
  | none => simp at hb
  | some z =>
    simp only [core.cmp.impls.PartialEqU32.eq, liftFun2, Result.ok.injEq] at hb
    rw [of_decide_eq_true hb]

/-- A nullary constructor value reads as the constructor with an empty spine. -/
private theorem nat_zero_shape {W G Δ} {en : nbe.Engine} {v : nbe.V} {a : CVal} {c : U32}
    {lvls : nbe.List} {sp : U32}
    (hinv : Inv W G Δ en) (hRead : ReadsVal (EngineRd en) v a)
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Const c lvls .Constructor) sp)) (hsp0 : sp = 0#u32) :
    ∃ us, a = .neutral (.const c us .Constructor) [] := by
  cases hRead with
  | neutral hsv0 hhd0 hspR =>
    rw [hsv] at hsv0; cases hsv0
    cases hhd0 with
    | const hlv =>
      rw [hsp0] at hspR
      have hnil : _ = [] := Reads.functional hspR (Reads.spine_zero hinv.cache.spines0)
      exact ⟨_, by rw [hnil]⟩
  | sort hsv0 | nat hsv0 | str hsv0 | lam hsv0 | pi hsv0 | lamType hsv0 | unused hsv0 =>
    rw [hsv] at hsv0; cases hsv0

/-- A one-argument constructor value reads as the constructor applied to its argument `pred`. -/
private theorem nat_succ_shape {W G Δ} {en : nbe.Engine} {v pred : nbe.V} {a : CVal} {c : U32}
    {lvls : nbe.List} {sp len1 : U32} {vw vw' : nbe.View} {slArgs : Slice nbe.V}
    (hinv : Inv W G Δ en) (hRead : ReadsVal (EngineRd en) v a)
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Const c lvls .Constructor) sp))
    (hvw : nbe.Engine.view en = ok vw) (hlen1 : nbe.View.spine_len vw sp = ok len1) (hlenEq1 : len1 = 1#u32)
    (hvw' : nbe.Engine.view en = ok vw') (hslArgs : nbe.View.args vw' sp = ok slArgs)
    (hpred : Slice.index_usize slArgs 0#usize = ok pred) :
    ∃ us aPred, a = .neutral (.const c us .Constructor) [aPred] ∧
      ReadsVal (EngineRd en) pred aPred ∧ UsableBy (G.handles.val v) (G.handles.val pred) := by
  cases hRead with
  | neutral hsv0 hhd0 hspR =>
    rw [hsv] at hsv0; cases hsv0
    cases hhd0 with
    | const hlv =>
      obtain ⟨vs, hspH, hfor⟩ := SpineHandles.of_reads hspR
      have hvsLen : vs.length = 1 := by
        have := view_spine_len_spec hvw hspH hlen1
        rw [hlenEq1] at this
        exact this.symm
      have hslVal : slArgs.val = vs := view_args_spec hvw' hspH hslArgs
      cases vs with
      | nil => simp at hvsLen
      | cons p0 rest =>
        cases rest with
        | cons _ _ => simp at hvsLen
        | nil =>
          cases hfor with
          | cons hpR hnil =>
            cases hnil
            have hp0Eq : pred = p0 := by
              unfold Slice.index_usize at hpred
              have h0 : slArgs[0#usize]? = some p0 := by
                change slArgs.val[0]? = some p0
                rw [hslVal]; rfl
              rw [h0] at hpred
              exact (Result.ok_injective hpred).symm
            subst hp0Eq
            have hUs : UsableBy (G.handles.val v) (G.handles.val pred) :=
              (hinv.neuOrigin v _ sp [pred] hsv hspH).2 pred (by simp)
            exact ⟨_, _, rfl, hpR, hUs⟩
  | sort hsv0 | nat hsv0 | str hsv0 | lam hsv0 | pi hsv0 | lamType hsv0 | unused hsv0 =>
    rw [hsv] at hsv0; cases hsv0

/-- A constructor neutral whose name sits in `known.nat_zero` or `known.nat_succ` is reserved-safe. -/
private theorem reservedSafe_of_ctor_known {W : World} {G Δ} {en : nbe.Engine}
    {v : nbe.V} {c : U32} {lvls : nbe.List} {sp : U32} {k : Option U32}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Const c lvls .Constructor) sp))
    (hkind : k = en.known.nat_zero ∨ k = en.known.nat_succ)
    (hk : k = some c) :
    W.ReservedSafe k c := by
  have hfit : W.ClassFits c .Constructor := hinv.valsClass v _ sp c lvls .Constructor hsv rfl
  have hcls : W.cls c = .Constructor := by
    rcases hfit with h | h
    · exact h.symm
    · cases h
  cases hd : W.decl c with
  | none => simp [World.cls, classOf, hd] at hcls
  | some d => exact hinv.world.reservedPresentSafe k c d hkind hk hd

/-- The conclusion of `NatFromWhnfLoopSpec` for one call. -/
private abbrev NatLoopOut (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (v : nbe.V) (succs : U64)
    (a : CVal)
    (out : _root_.Sum (nbe.Engine × nbe.V × U64 × alloc.vec.Vec nbe.V × Option num_bigint.biguint.BigUint)
      ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail) × nbe.Engine)) : Prop :=
  (∀ res en', out = .inr (res, en') →
    ∃ G' err, res = .Err err ∧ EnginePost W G Δ en en' G' ∧ FailureIn W G' Δ en' err) ∧
  (∀ en' v' succs' pending' number, out = .inl (en', v', succs', pending', number) →
    ∃ G', EnginePost W G Δ en en' G' ∧
      ∀ bu, number = some bu →
        ∃ k, bu.val = k + succs.val ∧ Evidence W G'.locals (G.handles.val v) (.asNat a k) ∧
          (∀ s us aPred, a = .neutral (.const s us .Constructor) [aPred] →
            W.known.nat_succ = some s →
            ∃ kPred, k = kPred + 1 ∧
              Evidence W G'.locals (G.handles.val v) (.asNat aPred kPred)))

/-- A successor scan step that continues at `v1`, the predecessor of the successor `a`. -/
private theorem nat_from_whnf_loop_rec {W : World}
    {fn : nbe.Engine → nbe.V → U64 → alloc.vec.Vec nbe.V → env.Environment → synthetic.Context →
      Result (_root_.Sum (nbe.Engine × nbe.V × U64 × alloc.vec.Vec nbe.V × Option num_bigint.biguint.BigUint)
        ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail) × nbe.Engine))}
    (hspec : NatFromWhnfLoopSpec W fn) {G G1 Δ} {en en1 : nbe.Engine} {v v1 : nbe.V} {succs succs1 : U64}
    {pending1 : alloc.vec.Vec nbe.V} {e' : env.Environment} {c' : synthetic.Context}
    {a a1 aPred : CVal} {c : U32} {us : List Lvl}
    {out : _root_.Sum (nbe.Engine × nbe.V × U64 × alloc.vec.Vec nbe.V × Option num_bigint.biguint.BigUint)
      ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail) × nbe.Engine)}
    (hp1 : EnginePost W G Δ en en1 G1) (hR1 : ReadsVal (EngineRd en1) v1 a1)
    (hB1 : a1.Below en1.d.val) (hA1 : (G1.handles.val v1).Allows Δ)
    (hU : UsableBy (G.handles.val v) (G1.handles.val v1))
    (hwh : Evidence W G1.locals (G.handles.val v) (.whnf aPred a1))
    (ha : a = .neutral (.const c us .Constructor) [aPred]) (hcS : W.ReservedSafe W.known.nat_succ c)
    (hsv : succs1.val = succs.val + 1)
    (hcall : fn en1 v1 succs1 pending1 e' c' = ok out) :
    NatLoopOut W G Δ en v succs a out := by
  obtain ⟨hrecErr, hrecOk⟩ := hspec hp1.inv hR1 hB1 hA1 hcall
  refine ⟨fun res en' h => ?_, fun en' v' s' p' num h => ?_⟩
  · obtain ⟨G2, err, rfl, hp2, hf⟩ := hrecErr res en' h
    exact ⟨G2, err, rfl, hp1.trans hp2, hf⟩
  · obtain ⟨G2, hp2, hnum⟩ := hrecOk en' v' s' p' num h
    refine ⟨G2, hp1.trans hp2, fun bu hbu => ?_⟩
    obtain ⟨k, hk, hkEv, _⟩ := hnum bu hbu
    have hEvWhnf : Evidence W G2.locals (G.handles.val v) (.whnf aPred a1) :=
      Evidence.mono_locals hp2.ghost.locals hwh
    have hEvAs : Evidence W G2.locals (G.handles.val v) (.asNat a1 k) := evidence_of_usable hU hkEv
    have hEvPred := Evidence.asNat_of_whnf hEvWhnf hEvAs
    subst ha
    refine ⟨k + 1, by omega, ?_, fun s us' aPred' heq _ => ?_⟩
    · intro Δ' hcur hAl
      exact .asNatSucc .whnfRefl hcS (hEvPred Δ' hcur hAl)
    · cases heq
      exact ⟨k, rfl, hEvPred⟩

/-- The literal-zero arm of `nat_from_whnf`: it stops at the folded count or refuses an oversized one. -/
private theorem nat_zero_arm {en : nbe.Engine} {v : nbe.V} {succs : U64} {pending : alloc.vec.Vec nbe.V}
    {b : Bool} {sp : U32}
    {t : _root_.Sum (nbe.Engine × nbe.V × U64 × alloc.vec.Vec nbe.V × Option num_bigint.biguint.BigUint)
      ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail) × nbe.Engine)}
    (h : (if b then
        if sp = 0#u32 then do
          let s3 : _root_.Sum limits.Config ((core.result.Result (Option num_bigint.biguint.BigUint) nbe.Fail) ×
              nbe.Engine) ←
            if succs != 0#u64 then
              if en.config.nat_max_size < 8#u64 then do
                let (f, self1) ← nbe.Engine.oversized_nat en
                Result.ok (Sum.inr (core.result.Result.Err f, self1))
              else Result.ok (Sum.inl en.config)
            else Result.ok (Sum.inl en.config)
          match s3 with
          | Sum.inl c3 => do
            let bu ← num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from succs
            Result.ok (Sum.inr (Sum.inl ({ en with config := c3 }, v, succs, pending, some bu)))
          | Sum.inr p => Result.ok (Sum.inr (Sum.inr p))
        else Result.ok (Sum.inl ())
      else Result.ok (Sum.inl ())) = Result.ok (Sum.inr t)) :
    b = true ∧ sp = 0#u32 ∧
      ((∃ f self1, en.oversized_nat = Result.ok (f, self1) ∧ t = .inr (.Err f, self1)) ∨
        t = .inl (en, v, succs, pending, some ⟨succs.val⟩)) := by
  cases b with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    split at h
    · rename_i hsp0
      refine ⟨rfl, hsp0, ?_⟩
      obtain ⟨gate, hgate, h⟩ := bind_eq_ok h
      split at hgate
      · split at hgate
        · obtain ⟨⟨f, self1⟩, hov, hgate⟩ := bind_eq_ok hgate
          cases Result.ok_injective hgate
          cases Result.ok_injective h
          exact .inl ⟨f, self1, hov, rfl⟩
        · cases Result.ok_injective hgate
          obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
          simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from_spec, Result.ok.injEq] at hbu
          subst hbu
          cases Result.ok_injective h
          exact .inr rfl
      · cases Result.ok_injective hgate
        obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
        simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from_spec, Result.ok.injEq] at hbu
        subst hbu
        cases Result.ok_injective h
        exact .inr rfl
    · simp at h

theorem nat_from_whnf_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    NatFromWhnfLoopSpec W (Proof.Core.nat_from_whnf_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.nat_from_whnf_loop0.eq_body]
  intro G Δ en v succs pending e1 c1 a out hinv hRead hBel hAllow hcall
  core_opaque dsimp only [Proof.Core.nat_from_whnf_loop0.body] at hcall
  change NatLoopOut W G Δ en v succs a out
  obtain ⟨vw, hvw, hcall⟩ := bind_eq_ok hcall
  obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
  cases o with
  | some n =>
    have haEq : a = .nat n.val := view_nat_value_spec hvw hRead ho
    subst haEq
    obtain ⟨res, hres, hs⟩ := bind_eq_ok hs
    simp only [Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add_spec, Result.ok.injEq] at hres
    subst hres
    have hbreak : s = .inl (en, v, succs, pending, some ⟨n.val + succs.val⟩) →
        NatLoopOut W G Δ en v succs (.nat n.val) out := fun hsEq => by
      subst hsEq
      cases Result.ok_injective hcall
      refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => ?_⟩
      cases h
      exact ⟨G, EnginePost.refl hinv, fun bu hbu => by
        cases hbu
        exact ⟨n.val, rfl, (fun _ _ _ => .asNatLit .whnfRefl), fun _ _ _ heq _ => by cases heq⟩⟩
    split at hs
    · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      split at hs
      · obtain ⟨⟨f, self1⟩, hov, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        cases Result.ok_injective hcall
        obtain ⟨hpov, hfov⟩ := oversized_nat_post hinv hov
        exact ⟨fun _ _ h => (by cases h; exact ⟨G, f, rfl, hpov, hfov⟩), fun _ _ _ _ _ h => (by cases h)⟩
      · exact hbreak (Result.ok_injective hs).symm
    · exact hbreak (Result.ok_injective hs).symm
  | none =>
    have hstop : ∀ {en' : nbe.Engine} {v' : nbe.V} {succs' : U64} {pending' : alloc.vec.Vec nbe.V} {G'},
        EnginePost W G Δ en en' G' → out = .inl (en', v', succs', pending', none) →
        NatLoopOut W G Δ en v succs a out := by
      intro en' v' succs' pending' G' hp hout
      subst hout
      refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => ?_⟩
      cases h
      exact ⟨G', hp, fun _ hbu => by cases hbu⟩
    obtain ⟨_, hview, hs⟩ := bind_eq_ok hs
    obtain ⟨v2, hv2, hs⟩ := bind_eq_ok hs
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hview hv2
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    have hstop1 : s1 = .inl () → NatLoopOut W G Δ en v succs a out := fun h1 => by
      subst h1
      cases Result.ok_injective hs
      exact hstop (EnginePost.refl hinv) (Result.ok_injective hcall).symm
    cases v2 with
    | Neutral hd sp =>
      cases hd with
      | Const c lvls cls =>
        cases cls with
        | Constructor =>
          obtain ⟨b, hb, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
          cases s2 with
          | inr t =>
            obtain ⟨rfl, hsp0, hcase⟩ := nat_zero_arm hs2
            have hcZero : W.known.nat_zero = some c := hinv.world.known ▸ known_slot_of_eq hb
            rcases hcase with ⟨f, self1, hov, rfl⟩ | rfl
            · obtain ⟨hpov, hfov⟩ := oversized_nat_post hinv hov
              cases Result.ok_injective hs3
              cases Result.ok_injective hs1
              cases Result.ok_injective hs
              cases Result.ok_injective hcall
              exact ⟨fun _ _ h => (by cases h; exact ⟨G, f, rfl, hpov, hfov⟩), fun _ _ _ _ _ h => (by cases h)⟩
            · cases Result.ok_injective hs3
              cases Result.ok_injective hs1
              cases Result.ok_injective hs
              cases Result.ok_injective hcall
              have hResZero : W.ReservedSafe W.known.nat_zero c :=
                reservedSafe_of_ctor_known hinv hsv (.inl (by rw [hinv.world.known])) hcZero
              obtain ⟨us, rfl⟩ := nat_zero_shape hinv hRead hsv hsp0
              refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => ?_⟩
              cases h
              exact ⟨G, EnginePost.refl hinv, fun bu hbu => by
                cases hbu
                exact ⟨0, by simp, (fun _ _ _ => .asNatZero .whnfRefl hResZero),
                  fun _ _ _ heq _ => by cases heq⟩⟩
          | inl u =>
            obtain ⟨b1, hb1, hs3⟩ := bind_eq_ok hs3
            obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
            have hstop4 : s4 = .inl () → NatLoopOut W G Δ en v succs a out := fun h4 => by
              subst h4
              cases Result.ok_injective hs3
              cases Result.ok_injective hs1
              cases Result.ok_injective hs
              exact hstop (EnginePost.refl hinv) (Result.ok_injective hcall).symm
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs4
              exact hstop4 (Result.ok_injective hs4).symm
            | true =>
              simp only [↓reduceIte] at hs4
              have hcSucc : W.known.nat_succ = some c :=
                hinv.world.known ▸ known_slot_of_eq hb1
              have hResSucc : W.ReservedSafe W.known.nat_succ c :=
                reservedSafe_of_ctor_known hinv hsv (.inr (by rw [hinv.world.known])) hcSucc
              obtain ⟨vw3, hvw3, hs4⟩ := bind_eq_ok hs4
              obtain ⟨len1, hlen1, hs4⟩ := bind_eq_ok hs4
              split at hs4
              · rename_i hlenEq1
                simp only [lift, bind_ok] at hs4
                obtain ⟨succs1, hsuccs1, hs4⟩ := bind_eq_ok hs4
                have hsuccs1Val : succs1.val = succs.val + 1 :=
                  Leap.Refinement.Models.uscalar_checked_add_expect_val hsuccs1
                obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
                obtain ⟨pending1, -, hs4⟩ := bind_eq_ok hs4
                simp only [hvw3, bind_ok] at hs4
                obtain ⟨slArgs, hslArgs, hs4⟩ := bind_eq_ok hs4
                obtain ⟨pred, hpred, hs4⟩ := bind_eq_ok hs4
                have haShape := nat_succ_shape hinv hRead hsv hvw3 hlen1 hlenEq1 hvw3 hslArgs hpred
                obtain ⟨us, aPred, haEq, hPredR, hPredUs⟩ := haShape
                have hPredBel : aPred.Below en.d.val := by
                  subst haEq
                  cases hBel with
                  | neutral _ hargs => exact hargs aPred (by simp)
                have hPredAllow : (G.handles.val pred).Allows Δ := hPredUs Δ hAllow
                obtain ⟨⟨bc, selfc⟩, hcl, hs4⟩ := bind_eq_ok hs4
                obtain ⟨hpc, -, -⟩ := Inv.of_closed hinv hcl
                have hPredBelc : aPred.Below selfc.d.val := hpc.sameD ▸ hPredBel
                have hPredRc : ReadsVal (EngineRd selfc) pred aPred := hPredR.mono hpc.ext
                cases bc with
                | false =>
                  cases Result.ok_injective hs4
                  cases Result.ok_injective hs3
                  cases Result.ok_injective hs1
                  cases Result.ok_injective hs
                  exact hstop hpc (Result.ok_injective hcall).symm
                | true =>
                  obtain ⟨vw6, hvw6, hs4⟩ := bind_eq_ok hs4
                  obtain ⟨v7, hv7, hs4⟩ := bind_eq_ok hs4
                  obtain ⟨slP, hgetP, hslP, _⟩ := view_val_spec hvw6 hv7
                  obtain ⟨b3, hb3, hs4⟩ := bind_eq_ok hs4
                  cases v7 with
                  | Neutral hdP spP =>
                    cases Result.ok_injective hb3
                    simp only [↓reduceIte] at hs4
                    obtain ⟨⟨r1, self2⟩, hwalk, hs4⟩ := bind_eq_ok hs4
                    obtain ⟨G1, hp1, hwalkPost⟩ :=
                      hc.whnf_walk hpc.inv hgetP hslP hPredRc hPredBelc hPredAllow hwalk
                    cases r1 with
                    | Err err =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs3
                      cases Result.ok_injective hs1
                      cases Result.ok_injective hs
                      cases Result.ok_injective hcall
                      exact ⟨fun _ _ h => (by cases h; exact ⟨G1, err, rfl, hpc.trans hp1, hwalkPost⟩),
                        fun _ _ _ _ _ h => (by cases h)⟩
                    | Ok val =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs3
                      cases Result.ok_injective hs1
                      cases Result.ok_injective hs
                      obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hwalkPost
                      dsimp only at hcall
                      exact nat_from_whnf_loop_rec (pending1 := pending1) (e' := e1) (c' := c1)
                        hc.nat_from_whnf_loop (hpc.trans hp1) hbR (hbSc _ (hp1.sameD ▸ hPredBelc))
                        (hbU Δ hPredAllow) (LocalOrigin.Refines.trans hbU hPredUs)
                        (evidence_of_usable hPredUs hbEv) haEq hResSucc hsuccs1Val hcall
                  | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
                    cases Result.ok_injective hb3
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs4
                    cases Result.ok_injective hs4
                    cases Result.ok_injective hs3
                    cases Result.ok_injective hs1
                    cases Result.ok_injective hs
                    dsimp only at hcall
                    exact nat_from_whnf_loop_rec (pending1 := pending1) (e' := e1) (c' := c1)
                      hc.nat_from_whnf_loop hpc hPredRc hPredBelc hPredAllow hPredUs
                      (fun _ _ _ => .whnfRefl) haEq hResSucc hsuccs1Val hcall
              · exact hstop4 (Result.ok_injective hs4).symm
        | _ => exact hstop1 (Result.ok_injective hs1).symm
      | _ => exact hstop1 (Result.ok_injective hs1).symm
    | _ => exact hstop1 (Result.ok_injective hs1).symm

theorem nat_from_whnf_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    NatFromWhnfSpec W (Proof.Core.nat_from_whnf (Proof.Core.body fs)) := by
  rw [Proof.Core.nat_from_whnf.eq_body]
  intro G Δ en en' v a r hinv hRead hBel hAllow hcall
  core_opaque dsimp only [Proof.Core.nat_from_whnf.body] at hcall
  obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hErr, hOk⟩ := hc.nat_from_whnf_loop hinv hRead hBel hAllow hs
  cases s with
  | inr p =>
    obtain ⟨res, e1⟩ := p
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨G1, err, rfl, hp1, hf1⟩ := hErr res e1 rfl
    exact ⟨G1, hp1, hf1⟩
  | inl t =>
    obtain ⟨e, v', succs', pending', number⟩ := t
    obtain ⟨G1, hp1, hnum⟩ := hOk e v' succs' pending' number rfl
    cases number with
    | none =>
      simp only [core.option.Option.is_none, ↓reduceIte] at hcall
      obtain ⟨e2, hloop1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have hp2 := nat_from_whnf_loop1_spec hp1.inv hloop1
      exact ⟨G1, hp1.trans hp2, trivial⟩
    | some bu =>
      simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      refine ⟨G1, hp1, ?_⟩
      obtain ⟨k, hk, hkEv, hPred⟩ := hnum bu rfl
      have hkEq : bu.val = k := by simpa using hk
      dsimp only
      rw [hkEq]
      refine ⟨hkEv, fun s us aPred ha hs => ?_⟩
      obtain ⟨kPred, hkPred, hkPredEv⟩ := hPred s us aPred ha hs
      exact ⟨kPred, hkPred, hkPredEv⟩


/-! ### Twin replay of `string_list_loop`, `as_nat`, `nat_from_whnf_loop`, and `nat_from_whnf` -/

private noncomputable abbrev stringListLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.string_list_loop.member

/-- `string_list_loop_step` over the twin's pure member. -/
theorem string_list_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hApply : ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply.index) q (x1, x2, x3)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      StringListLoopSpec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.string_list_loop.index) q (x1, x2, x3, x4, x5, x6))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      StringListLoopSpec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (fun arg => (stringListLoopMember arg).evalWith cc (stringListLoopMember arg).entry)
          q (x1, x2, x3, x4, x5, x6)) := by
  intro q hleg G Δ en chars of_nat list cons i cnC lVal c1Val ch co cn chC coC out hinv hile
    hOfR hOfCl hOfO hListR hListCl hListO hCo2R hCo2Cl hCo2O hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
    hCo2Ev hListEv hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [stringListLoopMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.string_list_loop.member.eq_body] at hcall
  by_cases hi : i > 0#usize
  · rw [evalWith_dite_pos (p := (i > 0#usize)) hi] at hcall
    have hpos : 0 < i.val := hi
    obtain ⟨i1, hi1, hcall⟩ := bind_lift_ok hcall
    have hi1Val : i1.val = i.val - 1 := by
      rw [← Result.ok_injective hi1]
      exact Leap.Refinement.Models.uscalar_wrapping_sub_val i 1#usize hpos
    obtain ⟨c7, hc7, hcall⟩ := bind_lift_ok hcall
    have hlt1 : i.val - 1 < chars.val.length := by omega
    have hc7Eq : chars.val[i.val - 1]'hlt1 = c7 := by
      have hg := vec_index_usize_eq hc7
      rw [hi1Val, List.getElem?_eq_getElem hlt1] at hg
      exact Option.some.inj hg
    have hdrop : chars.val.drop i1.val = c7 :: chars.val.drop i.val := by
      rw [hi1Val, List.drop_eq_getElem_cons hlt1, hc7Eq, Nat.sub_add_cancel hpos]
    obtain ⟨c7u, hc7u, hcall⟩ := bind_lift_ok hcall
    obtain ⟨bu, hbu, hcall⟩ := bind_lift_ok hcall
    have hbuVal : bu.val = c7.toNat := by
      rw [← Result.ok_injective hc7u] at hbu
      simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from_spec, Result.ok.injEq] at hbu
      rw [← hbu, cast_fromChar_u32_val]
    obtain ⟨⟨code, self1⟩, hnat, hcall⟩ := bind_lift_ok hcall
    obtain ⟨G1, hp1, hCodeR, hCodeO⟩ := Inv.of_nat hinv hnat
    rw [hbuVal] at hCodeR
    have hOfR1 : ReadsVal (EngineRd self1) of_nat cnC := hOfR.mono hp1.ext
    have hOfO1 : G1.handles.val of_nat = .independent := (hp1.ghost.valOrigin hOfR).trans hOfO
    have hCnCl : Closed cnC := closed_of_named hNmCn
    obtain ⟨⟨r1, self2⟩, q1, happ1, hcall⟩ := bind_call_ok hcall
    have hq1 : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happ1; exact allReplies_suffix hleg
    obtain ⟨G2, hp2, happ1Post⟩ := hApply q hleg hp1.inv hOfR1 hCodeR (hCnCl _) .nat
      (by rw [hOfO1]; trivial) (by rw [hCodeO]; trivial) (atCursor_of happ1)
    cases r1 with
    | Err err =>
      obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall
      exact ⟨fun r en' heq => by
        cases heq; exact ⟨G2, hp1.trans hp2, (show FailureIn W G2 Δ self2 err by receipt)⟩,
        fun _ _ heq => nomatch heq⟩
    | Ok val =>
      obtain ⟨Ch, hChR, hChSc, hChU, hChEv⟩ := happ1Post
      rw [hOfO1, hCodeO, LocalOrigin.join_independent_left] at hChU hChEv
      have hChO : G2.handles.val val = .independent := usableBy_indep_eq hChU
      have hChCl : Closed Ch := scopedBy_closed2 hCnCl (fun _ => .nat) hChSc
      have hp02 := hp1.trans hp2
      have hCo2R2 : ReadsVal (EngineRd self2) cons c1Val := hCo2R.mono hp02.ext
      have hCo2O2 : G2.handles.val cons = .independent := (hp02.ghost.valOrigin hCo2R).trans hCo2O
      obtain ⟨⟨r2, self3⟩, q2, happ2, hcall⟩ := bind_call_ok hcall
      have hq2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happ2; exact allReplies_suffix hq1
      obtain ⟨G3, hp3, happ2Post⟩ := hApply q1 hq1 hp2.inv hCo2R2 hChR (hCo2Cl _) (hChCl _)
        (by rw [hCo2O2]; trivial) (by rw [hChO]; trivial) (atCursor_of happ2)
      have hp03 := hp02.trans hp3
      cases r2 with
      | Err err =>
        obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
        cases Result.ok_injective hcall
        exact ⟨fun r en' heq => by
          cases heq; exact ⟨G3, hp03, (show FailureIn W G3 Δ self3 err by receipt)⟩,
          fun _ _ heq => nomatch heq⟩
      | Ok val1 =>
        obtain ⟨P, hPR, hPSc, hPU, hPEv⟩ := happ2Post
        rw [hCo2O2, hChO, LocalOrigin.join_independent_left] at hPU hPEv
        have hPO : G3.handles.val val1 = .independent := usableBy_indep_eq hPU
        have hPCl : Closed P := scopedBy_closed2 hCo2Cl hChCl hPSc
        have hListR3 : ReadsVal (EngineRd self3) list lVal := hListR.mono hp03.ext
        have hListO3 : G3.handles.val list = .independent := (hp03.ghost.valOrigin hListR).trans hListO
        obtain ⟨⟨r3, self4⟩, q3, happ3, hcall⟩ := bind_call_ok hcall
        have hq3 : AllReplies (LegalReply cl own) q3 := by
          obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ happ3; exact allReplies_suffix hq2
        obtain ⟨G4, hp4, happ3Post⟩ := hApply q2 hq2 hp3.inv hPR hListR3 (hPCl _) (hListCl _)
          (by rw [hPO]; trivial) (by rw [hListO3]; trivial) (atCursor_of happ3)
        have hp04 := hp03.trans hp4
        cases r3 with
        | Err err =>
          obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
          cases Result.ok_injective hcall
          exact ⟨fun r en' heq => by
            cases heq; exact ⟨G4, hp04, (show FailureIn W G4 Δ self4 err by receipt)⟩,
            fun _ _ heq => nomatch heq⟩
        | Ok val2 =>
          obtain ⟨rVal', hR'R, hR'Sc, hR'U, hR'Ev⟩ := happ3Post
          rw [hPO, hListO3, LocalOrigin.join_independent_left] at hR'U hR'Ev
          have hR'O : G4.handles.val val2 = .independent := usableBy_indep_eq hR'U
          have hR'Cl : Closed rVal' := scopedBy_closed2 hPCl hListCl hR'Sc
          have hStrEv4 : Evidence W G4.locals .independent
              (.strList false (chars.val.drop i1.val) rVal') := by
            rw [hdrop]
            intro Δ' hcur _
            have hL4 := Evidence.mono_locals hp04.ghost.locals hListEv Δ' hcur trivial
            have hCo24 := Evidence.mono_locals hp04.ghost.locals hCo2Ev Δ' hcur trivial
            have hCh4 := Evidence.mono_locals (hp3.trans hp4).ghost.locals hChEv Δ' hcur trivial
            have hP4 := Evidence.mono_locals hp4.ghost.locals hPEv Δ' hcur trivial
            have hR4 := hR'Ev Δ' hcur trivial
            exact .strCons (T := .sort Lvl.zero) hL4 hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
              hCo24 hCh4 hP4 hR4 (fun h => by cases h)
          have hrec := hLoop q3 hq3 hp4.inv (by omega)
            (hOfR.mono hp04.ext) hOfCl ((hp04.ghost.valOrigin hOfR).trans hOfO)
            hR'R hR'Cl hR'O
            (hCo2R.mono hp04.ext) hCo2Cl ((hp04.ghost.valOrigin hCo2R).trans hCo2O)
            hKnCh hKnCo hKnCn hNmCh hNmCo hNmCn
            (Evidence.mono_locals hp04.ghost.locals hCo2Ev) hStrEv4 (atCursor_of (MBody.evalWith_call_ok hcall))
          refine ⟨fun r en' heq => ?_, fun vOut en' heq => ?_⟩
          · obtain ⟨G', hp', hr⟩ := hrec.1 r en' heq
            exact ⟨G', hp04.trans hp', hr⟩
          · obtain ⟨G', a, hp', h1, h2, h3, h4⟩ := hrec.2 vOut en' heq
            exact ⟨G', a, hp04.trans hp', h1, h2, h3, h4⟩
  · rw [evalWith_dite_neg (p := (i > 0#usize)) hi] at hcall
    obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
    have hzero : i.val = 0 := by have : ¬ (0 < i.val) := hi; omega
    cases Result.ok_injective hcall
    refine ⟨fun _ _ heq => (nomatch heq), fun vOut en' heq => ?_⟩
    cases heq
    exact ⟨G, lVal, EnginePost.refl hinv, hListR, hListCl, hListO, by simpa [hzero] using hListEv⟩

private noncomputable abbrev asNatMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.as_nat.member

/-- `as_nat_step` over the twin's pure member. -/
theorem as_nat_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hNatFromWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      NatFromWhnfSpec W (fun en v => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf.index) q (en, v))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      AsNatSpec W (fun en v =>
        atCursor (fun arg => (asNatMember arg).evalWith cc (asNatMember arg).entry) q (en, v)) := by
  intro q hleg G Δ en en' v a r hinv hRead hBel hAllow hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [asNatMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.as_nat.member.eq_body] at hcall
  obtain ⟨⟨r1, self1⟩, q1, hwhnf, hcall⟩ := bind_call_ok hcall
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwhnf; exact allReplies_suffix hleg
  obtain ⟨G1, hp1, hwhnfPost⟩ := hWhnf q hleg hinv hRead hBel hAllow (atCursor_of hwhnf)
  cases r1 with
  | Err err =>
    obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hwhnfPost
    have hbBel : b.Below self1.d.val := hbSc _ (hp1.sameD ▸ hBel)
    have hbAllow : (G1.handles.val val).Allows Δ := hbU Δ hAllow
    obtain ⟨G2, hp2, hnatPost⟩ := hNatFromWhnf q1 hq1 hp1.inv hbR hbBel hbAllow (atCursor_of (MBody.evalWith_call_ok hcall))
    refine ⟨G2, hp1.trans hp2, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok opt =>
      cases opt with
      | none => trivial
      | some bu =>
        have hEv1 : Evidence W G2.locals (G.handles.val v) (.whnf a b) :=
          Evidence.mono_locals hp2.ghost.locals hbEv
        have hEv2 : Evidence W G2.locals (G.handles.val v) (.asNat b bu.val) :=
          evidence_of_usable hbU hnatPost.1
        exact Evidence.asNat_of_whnf hEv1 hEv2

private noncomputable abbrev natFromWhnfLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf_loop0.member

/-- `nat_from_whnf_loop_step` over the twin's pure member. -/
theorem nat_from_whnf_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWalk : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfWalkSpec W (fun en v b => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf_walk.index) q (en, v, b)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      NatFromWhnfLoopSpec W (fun en v succs pending e c =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf_loop0.index) q
          (en, v, succs, pending, e, c))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      NatFromWhnfLoopSpec W (fun en v succs pending e c =>
        atCursor (fun arg => (natFromWhnfLoopMember arg).evalWith cc (natFromWhnfLoopMember arg).entry)
          q (en, v, succs, pending, e, c)) := by
  intro q hleg G Δ en v succs pending e1 c1 a out hinv hRead hBel hAllow hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [natFromWhnfLoopMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf_loop0.member.eq_body] at hcall
  change NatLoopOut W G Δ en v succs a out
  obtain ⟨vw, hvw, hcall⟩ := bind_lift_ok hcall
  obtain ⟨o, ho, hcall⟩ := bind_lift_ok hcall
  obtain ⟨s, mid, h1, h2⟩ := MBody.evalWith_bind_ok hcall
  clear hcall hcall0
  have hlegMid : AllReplies (LegalReply cl own) mid := by
    obtain ⟨u, rfl⟩ := member_prefix hpre _ _ h1; exact allReplies_suffix hleg
  have finBreak : ∀ t, s = .inl t → out = .inl t := by
    intro t hs; subst hs
    obtain ⟨h2, _⟩ := MBody.evalWith_lift_ok h2
    exact (Result.ok_injective h2).symm
  have finErr : ∀ p, s = .inr (.inr p) → out = .inr p := by
    intro p hs; subst hs
    obtain ⟨h2, _⟩ := MBody.evalWith_lift_ok h2
    exact (Result.ok_injective h2).symm
  have finRec : ∀ t, s = .inr (.inl t) →
      atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf_loop0.index) mid
        (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2) = ok out := by
    intro t hs; subst hs
    exact atCursor_of (MBody.evalWith_call_ok h2)
  have hstop : ∀ {en' : nbe.Engine} {v' : nbe.V} {succs' : U64} {pending' : alloc.vec.Vec nbe.V} {G'},
      EnginePost W G Δ en en' G' → s = .inl (en', v', succs', pending', none) →
      NatLoopOut W G Δ en v succs a out := by
    intro en' v' succs' pending' G' hp hs
    rw [finBreak _ hs]
    refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => ?_⟩
    cases h
    exact ⟨G', hp, fun _ hbu => by cases hbu⟩
  cases o with
  | some n =>
    obtain ⟨hs, _⟩ := MBody.evalWith_lift_ok h1
    have haEq : a = .nat n.val := view_nat_value_spec hvw hRead ho
    subst haEq
    obtain ⟨res, hres, hs⟩ := bind_eq_ok hs
    simp only [Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add_spec, Result.ok.injEq] at hres
    subst hres
    have hbreak : s = .inl (en, v, succs, pending, some ⟨n.val + succs.val⟩) →
        NatLoopOut W G Δ en v succs (.nat n.val) out := fun hsEq => by
      rw [finBreak _ hsEq]
      refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => ?_⟩
      cases h
      exact ⟨G, EnginePost.refl hinv, fun bu hbu => by
        cases hbu
        exact ⟨n.val, rfl, (fun _ _ _ => .asNatLit .whnfRefl), fun _ _ _ heq _ => by cases heq⟩⟩
    split at hs
    · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      split at hs
      · obtain ⟨⟨f, self1⟩, hov, hs⟩ := bind_eq_ok hs
        rw [finErr _ (Result.ok_injective hs).symm]
        obtain ⟨hpov, hfov⟩ := oversized_nat_post hinv hov
        exact ⟨fun _ _ h => (by cases h; exact ⟨G, f, rfl, hpov, hfov⟩), fun _ _ _ _ _ h => (by cases h)⟩
      · exact hbreak (Result.ok_injective hs).symm
    · exact hbreak (Result.ok_injective hs).symm
  | none =>
    obtain ⟨_, hview, h1⟩ := bind_lift_ok h1
    obtain ⟨v2, hv2, h1⟩ := bind_lift_ok h1
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hview hv2
    obtain ⟨s1, mid1, h1a, h1b⟩ := MBody.evalWith_bind_ok h1
    obtain ⟨hs1map, -⟩ := MBody.evalWith_lift_ok h1b
    have hstop1 : s1 = .inl () → NatLoopOut W G Δ en v succs a out := fun h => by
      subst h
      exact hstop (EnginePost.refl hinv) (Result.ok_injective hs1map).symm
    have hlift1 : ∀ {x : _root_.Sum Unit _}, (MBody.lift (ok x)).evalWith cc (MBody.lift (ok x)).entry q =
        ok (s1, mid1) → s1 = x := fun h => (Result.ok_injective (MBody.evalWith_lift_ok h).1).symm
    cases v2 with
    | Neutral hd sp =>
      cases hd with
      | Const c lvls cls =>
        cases cls with
        | Constructor =>
          obtain ⟨b, hb, h1a⟩ := bind_lift_ok h1a
          obtain ⟨s2, hs2, h1a⟩ := bind_lift_ok h1a
          obtain ⟨s3, mid3, h3a, h3b⟩ := MBody.evalWith_bind_ok h1a
          obtain ⟨hs3map, -⟩ := MBody.evalWith_lift_ok h3b
          cases s2 with
          | inr t =>
            obtain ⟨hs3, -⟩ := MBody.evalWith_lift_ok h3a
            obtain ⟨rfl, hsp0, hcase⟩ := nat_zero_arm hs2
            have hcZero : W.known.nat_zero = some c := hinv.world.known ▸ known_slot_of_eq hb
            rcases hcase with ⟨f, self1, hov, rfl⟩ | rfl
            · obtain ⟨hpov, hfov⟩ := oversized_nat_post hinv hov
              cases Result.ok_injective hs3
              cases Result.ok_injective hs3map
              rw [finErr _ (Result.ok_injective hs1map).symm]
              exact ⟨fun _ _ h => (by cases h; exact ⟨G, f, rfl, hpov, hfov⟩), fun _ _ _ _ _ h => (by cases h)⟩
            · cases Result.ok_injective hs3
              cases Result.ok_injective hs3map
              rw [finBreak _ (Result.ok_injective hs1map).symm]
              have hResZero : W.ReservedSafe W.known.nat_zero c :=
                reservedSafe_of_ctor_known hinv hsv (.inl (by rw [hinv.world.known])) hcZero
              obtain ⟨us, rfl⟩ := nat_zero_shape hinv hRead hsv hsp0
              refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => ?_⟩
              cases h
              exact ⟨G, EnginePost.refl hinv, fun bu hbu => by
                cases hbu
                exact ⟨0, by simp, (fun _ _ _ => .asNatZero .whnfRefl hResZero),
                  fun _ _ _ heq _ => by cases heq⟩⟩
          | inl u =>
            obtain ⟨b1, hb1, h3a⟩ := bind_lift_ok h3a
            obtain ⟨s4, mid4, h4a, h4b⟩ := MBody.evalWith_bind_ok h3a
            obtain ⟨hs4map, -⟩ := MBody.evalWith_lift_ok h4b
            have hstop4 : s4 = .inl () → NatLoopOut W G Δ en v succs a out := fun h => by
              subst h
              cases Result.ok_injective hs4map
              cases Result.ok_injective hs3map
              exact hstop (EnginePost.refl hinv) (Result.ok_injective hs1map).symm
            cases b1 with
            | false =>
              rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h4a
              exact hstop4 (Result.ok_injective (MBody.evalWith_lift_ok h4a).1).symm
            | true =>
              rw [evalWith_dite_pos (p := (true = true)) rfl] at h4a
              have hcSucc : W.known.nat_succ = some c :=
                hinv.world.known ▸ known_slot_of_eq hb1
              have hResSucc : W.ReservedSafe W.known.nat_succ c :=
                reservedSafe_of_ctor_known hinv hsv (.inr (by rw [hinv.world.known])) hcSucc
              obtain ⟨vw3, hvw3, h4a⟩ := bind_lift_ok h4a
              obtain ⟨len1, hlen1, h4a⟩ := bind_lift_ok h4a
              by_cases hlenEq1 : len1 = 1#u32
              · rw [evalWith_dite_pos (p := (len1 = 1#u32)) hlenEq1] at h4a
                obtain ⟨oAdd, hoAdd, h4a⟩ := bind_lift_ok h4a
                obtain ⟨succs1, hsuccs1, h4a⟩ := bind_lift_ok h4a
                have hsuccs1Val : succs1.val = succs.val + 1 := by
                  rw [← Result.ok_injective hoAdd] at hsuccs1
                  exact Leap.Refinement.Models.uscalar_checked_add_expect_val hsuccs1
                obtain ⟨_, -, h4a⟩ := bind_lift_ok h4a
                obtain ⟨_, -, h4a⟩ := bind_lift_ok h4a
                obtain ⟨pending1, -, h4a⟩ := bind_lift_ok h4a
                obtain ⟨vw4, hvw4, h4a⟩ := bind_lift_ok h4a
                obtain ⟨slArgs, hslArgs, h4a⟩ := bind_lift_ok h4a
                obtain ⟨pred, hpred, h4a⟩ := bind_lift_ok h4a
                have haShape := nat_succ_shape hinv hRead hsv hvw3 hlen1 hlenEq1 hvw4 hslArgs hpred
                obtain ⟨us, aPred, haEq, hPredR, hPredUs⟩ := haShape
                have hPredBel : aPred.Below en.d.val := by
                  subst haEq
                  cases hBel with
                  | neutral _ hargs => exact hargs aPred (by simp)
                have hPredAllow : (G.handles.val pred).Allows Δ := hPredUs Δ hAllow
                obtain ⟨⟨bc, selfc⟩, hcl, h4a⟩ := bind_lift_ok h4a
                obtain ⟨hpc, -, -⟩ := Inv.of_closed hinv hcl
                have hPredBelc : aPred.Below selfc.d.val := hpc.sameD ▸ hPredBel
                have hPredRc : ReadsVal (EngineRd selfc) pred aPred := hPredR.mono hpc.ext
                cases bc with
                | false =>
                  rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h4a
                  cases Result.ok_injective (MBody.evalWith_lift_ok h4a).1
                  cases Result.ok_injective hs4map
                  cases Result.ok_injective hs3map
                  exact hstop hpc (Result.ok_injective hs1map).symm
                | true =>
                  rw [evalWith_dite_pos (p := (true = true)) rfl] at h4a
                  obtain ⟨vw6, hvw6, h4a⟩ := bind_lift_ok h4a
                  obtain ⟨v7, hv7, h4a⟩ := bind_lift_ok h4a
                  obtain ⟨slP, hgetP, hslP, _⟩ := view_val_spec hvw6 hv7
                  obtain ⟨b3, hb3, h4a⟩ := bind_lift_ok h4a
                  cases v7 with
                  | Neutral hdP spP =>
                    cases Result.ok_injective hb3
                    rw [evalWith_dite_pos (p := (true = true)) rfl] at h4a
                    obtain ⟨⟨r1, self2⟩, q1, hwalk, h4a⟩ := bind_call_ok h4a
                    have hq1 : AllReplies (LegalReply cl own) q1 := by
                      obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwalk; exact allReplies_suffix hleg
                    obtain ⟨G1, hp1, hwalkPost⟩ :=
                      hWalk q hleg hpc.inv hgetP hslP hPredRc hPredBelc hPredAllow (atCursor_of hwalk)
                    obtain ⟨hs4, -⟩ := MBody.evalWith_lift_ok h4a
                    cases r1 with
                    | Err err =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs4map
                      cases Result.ok_injective hs3map
                      rw [finErr _ (Result.ok_injective hs1map).symm]
                      exact ⟨fun _ _ h => (by cases h; exact ⟨G1, err, rfl, hpc.trans hp1, hwalkPost⟩),
                        fun _ _ _ _ _ h => (by cases h)⟩
                    | Ok val =>
                      cases Result.ok_injective hs4
                      cases Result.ok_injective hs4map
                      cases Result.ok_injective hs3map
                      obtain ⟨b, hbR, hbSc, hbU, hbEv⟩ := hwalkPost
                      exact nat_from_whnf_loop_rec (pending1 := pending1) (e' := e1) (c' := c1)
                        (hLoop mid hlegMid) (hpc.trans hp1) hbR
                        (hbSc _ (hp1.sameD ▸ hPredBelc)) (hbU Δ hPredAllow) (LocalOrigin.Refines.trans hbU hPredUs)
                        (evidence_of_usable hPredUs hbEv) haEq hResSucc hsuccs1Val
                        (finRec _ (Result.ok_injective hs1map).symm)
                  | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
                    cases Result.ok_injective hb3
                    rw [evalWith_dite_neg (p := (false = true)) (by decide)] at h4a
                    cases Result.ok_injective (MBody.evalWith_lift_ok h4a).1
                    cases Result.ok_injective hs4map
                    cases Result.ok_injective hs3map
                    exact nat_from_whnf_loop_rec (pending1 := pending1) (e' := e1) (c' := c1)
                      (hLoop mid hlegMid) hpc hPredRc hPredBelc hPredAllow hPredUs
                      (fun _ _ _ => .whnfRefl) haEq hResSucc hsuccs1Val
                      (finRec _ (Result.ok_injective hs1map).symm)
              · rw [evalWith_dite_neg (p := (len1 = 1#u32)) hlenEq1] at h4a
                exact hstop4 (Result.ok_injective (MBody.evalWith_lift_ok h4a).1).symm
        | _ => exact hstop1 (hlift1 (x := .inl ()) h1a)
      | _ => exact hstop1 (hlift1 (x := .inl ()) h1a)
    | _ => exact hstop1 (hlift1 (x := .inl ()) h1a)

private noncomputable abbrev natFromWhnfMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf.member

/-- `nat_from_whnf_step` over the twin's pure member. -/
theorem nat_from_whnf_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      NatFromWhnfLoopSpec W (fun en v succs pending e c =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf_loop0.index) q
          (en, v, succs, pending, e, c))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      NatFromWhnfSpec W (fun en v =>
        atCursor (fun arg => (natFromWhnfMember arg).evalWith cc (natFromWhnfMember arg).entry) q (en, v)) := by
  intro q hleg G Δ en en' v a r hinv hRead hBel hAllow hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [natFromWhnfMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_from_whnf.member.eq_body] at hcall
  obtain ⟨s, q1, hs, hcall⟩ := bind_call_ok hcall
  obtain ⟨hErr, hOk⟩ := hLoop q hleg hinv hRead hBel hAllow (atCursor_of hs)
  obtain ⟨hcall, _⟩ := MBody.evalWith_lift_ok hcall
  cases s with
  | inr p =>
    obtain ⟨res, e1⟩ := p
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨G1, err, rfl, hp1, hf1⟩ := hErr res e1 rfl
    exact ⟨G1, hp1, hf1⟩
  | inl t =>
    obtain ⟨e, v', succs', pending', number⟩ := t
    obtain ⟨G1, hp1, hnum⟩ := hOk e v' succs' pending' number rfl
    cases number with
    | none =>
      simp only [core.option.Option.is_none, ↓reduceIte] at hcall
      obtain ⟨e2, hloop1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have hp2 := nat_from_whnf_loop1_spec hp1.inv hloop1
      exact ⟨G1, hp1.trans hp2, trivial⟩
    | some bu =>
      simp only [core.option.Option.is_none, Bool.false_eq_true] at hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      refine ⟨G1, hp1, ?_⟩
      obtain ⟨k, hk, hkEv, hPred⟩ := hnum bu rfl
      have hkEq : bu.val = k := by simpa using hk
      dsimp only
      rw [hkEq]
      refine ⟨hkEv, fun s us aPred ha hs => ?_⟩
      obtain ⟨kPred, hkPred, hkPredEv⟩ := hPred s us aPred ha hs
      exact ⟨kPred, hkPred, hkPredEv⟩

end Layered.Nbe.Physical

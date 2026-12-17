module
public import Mathlib.Data.List.Nodup

/-! `split` on a `match` realizes the matcher's splitter and equations (`realizeConst`), whose proofs run `SplitIf`'s
simprocs: the extra module uses they record stay in the realization's environment, which `realizeConst` replays into
the module without them. -/

@[expose] public section

def zzM (a : Nat) (i : Nat) : Nat :=
  match i with
  | 0 => 2 * a
  | 1 => a + 1
  | _ => 3 * a

theorem zzMatchUnfold (a i : Nat) : zzM a i ≤ 3 * a + 1 := by
  unfold zzM
  split <;> omega

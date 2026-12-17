module

public import CompPoly.Data.Bytes.Bias
import all CompPoly.Data.Bytes.Bias

public section

theorem runCfg_go_terminal_b (n : Nat) (c : Cfg) (h : ∀ k, runCfg.go n c ≠ .atBlock k) : True := by
  fun_induction runCfg.go n c <;> trivial

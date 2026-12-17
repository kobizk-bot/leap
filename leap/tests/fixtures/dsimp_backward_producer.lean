def wrap (n : Nat) : Nat := n

-- Realizes `wrap.eq_1` in this module, tagged `@[backward_defeq]` only (`wrap` unfolds at default transparency).
theorem wrap_self : wrap 0 = 0 := wrap.eq_1 0

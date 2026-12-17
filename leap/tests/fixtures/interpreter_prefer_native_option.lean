/-! `interpreter.prefer_native`, which Lean's C++ interpreter registers at startup, is a known option. -/

set_option interpreter.prefer_native false

example : 1 + 1 = 2 := rfl

import Init.Data.Nat.Basic
import Init.Data.List.Basic

/-! A source with CRLF line endings parses as its LF form, as `mkInputContext` normalizes it (`String.crlfToLf`):
an `import` after the first line is still in the header. -/

def crlfSource : Nat := 1

example : crlfSource = 1 := rfl

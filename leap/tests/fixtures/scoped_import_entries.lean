import CompPoly.Bivariate.Bytes

open Lean

namespace LateOpen
def marker : Nat := 0
run_cmd delayedScope.add 1 .scoped
run_cmd customScope.add 1 .scoped
run_cmd customFullScope.add 1 .scoped
run_cmd delayedScope.add 3 .scoped
run_cmd customScope.add 3 .scoped
run_cmd customFullScope.add 3 .scoped
end LateOpen
run_cmd delayedScope.add 2 .global
run_cmd customScope.add 2 .global
run_cmd customFullScope.add 2 .global

run_cmd modifyEnv fun env => independent.addEntry env 17
run_cmd summarized.add 2 .global
run_cmd summarized.add 3 .global

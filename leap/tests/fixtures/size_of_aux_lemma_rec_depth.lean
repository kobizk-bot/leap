-- `mkSizeOfAuxLemma` recurses on the nested occurrence through `id` under `withIncRecDepth`: the recursion limit, a
-- runtime error, ends the command without `SizeOf`'s `prependError` prefix.
/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs(pass trace, all) in
inductive Tree
  | node (children : List (id Tree))

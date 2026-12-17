def wfHalf (n : Nat) : Nat := if h : n = 0 then 0 else wfHalf (n / 2) + 1
termination_by n
decreasing_by omega

private def wfDown (k n : Nat) : Nat := if h : n ≤ 1 then n + k else wfDown k (n - 2)
termination_by n
decreasing_by omega

def wfDownPublic (n : Nat) : Nat := wfDown 0 n

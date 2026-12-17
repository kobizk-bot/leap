module
public meta import CompPoly.Bivariate.Bytes

def declinedPending : Nat := declineAfter! Pick.value

def declinedLogged : Nat := declineAfter! Missing.value

example : declinedPending = 0 ∧ declinedLogged = 0 := ⟨rfl, rfl⟩

module

mutual
  public unsafe def fixtureLeft (n : Nat) : Nat := fixtureRight n
  public unsafe def fixtureRight (n : Nat) : Nat := fixtureLeft n
end

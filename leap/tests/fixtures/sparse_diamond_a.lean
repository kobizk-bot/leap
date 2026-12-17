module

public section

inductive Cfg where
  | atBlock (n : Nat)
  | inBlock (n : Nat) (k : Nat)
  | terminal (n : Nat)

def stepCfg : Cfg → Cfg
  | .atBlock n => .inBlock n 0
  | .inBlock n _ => .terminal n
  | .terminal n => .terminal n

abbrev runCfg (fuel : Nat) (c : Cfg) : Cfg :=
  go fuel c
where
  go : Nat → Cfg → Cfg
    | n, c =>
      match c with
      | .terminal _ => c
      | _ =>
        match n with
        | 0 => c
        | n + 1 => go n (stepCfg c)

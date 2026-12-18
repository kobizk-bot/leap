import Init
set_option maxHeartbeats 20000

-- The repeated squaring and modular reduction in the KoalaBear trace certificate.
def traceStep (x : Nat) : Nat := x * x % 2130706433

def traceChain : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => traceChain n (traceStep x)

set_option maxRecDepth 4096 in
theorem trace_chain : traceChain 258 7 = 2073820975 := by rfl

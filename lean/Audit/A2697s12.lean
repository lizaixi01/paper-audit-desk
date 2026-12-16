import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2697s12

def claim_1 : Prop :=
  ∀ (p : ℕ) (m : ℕ),
    p.Prime →
    ∀ N : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod p),
      (1 + N) ^ p = 1 + N ^ p

end Audit.A2697s12

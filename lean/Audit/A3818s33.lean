import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3818s33

def claim_1 : Prop :=
  ∀ (k : ℕ → ℕ) (L : ℕ), 2 ≤ L → 2 ≤ k L

end Audit.A3818s33

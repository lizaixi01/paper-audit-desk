import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s23

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (n A Am dy : ℤ), ((n:ℚ)-1)*((n:ℚ)/2-1) ≤ (A:ℚ) → (dy:ℚ) ≤ (n:ℚ)/2-1 → Am = A-dy → ((n:ℚ)-1)*((n:ℚ)/2-3/2) < (Am:ℚ)

end Audit.A2897s23

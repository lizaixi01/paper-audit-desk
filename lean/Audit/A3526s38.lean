import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s38

def claim_1 : Prop :=
  ∀ (k s i : ℕ), 0 < s → 1 ≤ i → i < k →
    (1 / (s : ℚ)) < ((k : ℚ) / ((k - 1 : ℕ) * (s : ℚ))) ∧
    ((k : ℚ) / ((k - 1 : ℕ) * (s : ℚ))) ≤ ((i : ℚ) + 1) / ((i : ℚ) * (s : ℚ))

end Audit.A3526s38

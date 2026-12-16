import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s9

def claim_1 : Prop :=
  ∀ (N : ℕ) (s : ℕ → ℤ) (i k : ℕ),
    (∀ j, 1 ≤ j → j ≤ N → s j = 1 ∨ s j = -1) →
    1 ≤ i - k → i + k ≤ N →
    s (i - k) * s i + s i * s (i + k) = s i * (s (i - k) + s (i + k))

end Audit.A3489s9

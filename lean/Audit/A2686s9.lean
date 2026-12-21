import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2686s9

def claim_1 : Prop :=
  ∀ (q : ℕ), 2 ≤ q →
    let n : ℕ := q ^ 2 * (q ^ 2 - q + 1)
    (n : ℝ) ≥ (q : ℝ) ^ (4 : ℕ) / 2 + (q : ℝ)

end Audit.A2686s9

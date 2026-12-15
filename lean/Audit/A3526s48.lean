import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s48

def claim_1 : Prop :=
  ∀ k d : ℕ, ∀ s : ℕ → ℕ, 1 ≤ d → d < k → (∀ n : ℕ, s n = n / k - 1) →
    Filter.Tendsto
      (fun n : ℕ =>
        (((n - s n - d).choose (k - d) : ℕ) : ℚ) /
          (((n - d).choose (k - d) : ℕ) : ℚ))
      Filter.atTop
      (nhds ((1 - (1 : ℚ) / (k : ℚ)) ^ (k - d)))

end Audit.A3526s48

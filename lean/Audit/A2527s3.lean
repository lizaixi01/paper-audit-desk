import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2527s3

def claim_1 : Prop :=
  ∀ (lam : ℝ), lam ≠ 0 →
    ∀ (x : ℝ) (n k : ℕ)
      (bstar : ℝ → ℕ → ℕ → ℝ → ℝ)
      (betaStar : ℝ → ℕ → ℝ → ℝ → ℝ)
      (S1 : ℝ → ℕ → ℕ → ℝ),
      bstar lam n k x =
        ∑ l ∈ Finset.range (n + 1), betaStar lam l (-(k : ℝ)) x * S1 lam n l

end Audit.A2527s3

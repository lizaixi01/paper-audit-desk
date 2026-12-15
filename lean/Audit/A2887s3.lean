import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s3

def claim_1 : Prop :=
  ∀ (x : ℕ → ℝ) (ε : ℝ),
    0 < ε →
    x =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (1 / 2 - ε)) →
    (fun n : ℕ => (1 + x n / (n : ℝ)) ^ n / Real.exp (x n) - 1)
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (-ε))

end Audit.A2887s3

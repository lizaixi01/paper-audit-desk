import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5820s4

def claim_1 : Prop :=
  ∀ (m n N : ℕ), 0 < m → 0 < n → n ≤ m → 2 ≤ N →
    ∀ x : Fin N → EuclideanSpace ℝ (Fin (m * (m + 1) / 2 - 1)),
      (∀ i, ‖x i‖ ^ 2 = (n : ℝ) * ((m : ℝ) - (n : ℝ)) / (m : ℝ)) →
      ∃ i j : Fin N, i ≠ j ∧
        (1 / 2 : ℝ) * ‖x i - x j‖ ^ 2 ≤
          ((n : ℝ) * ((m : ℝ) - (n : ℝ)) / (m : ℝ)) * ((N : ℝ) / ((N : ℝ) - 1))

end Audit.A5820s4

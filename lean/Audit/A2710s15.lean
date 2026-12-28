import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s15

noncomputable def quantityS (alpha beta : ℝ) (n : ℕ) : ℝ :=
  (1 / 2) * (alpha + beta) + 1 / 2 + 1 / (4 * Real.log (n : ℝ))

noncomputable def quantityT (alpha beta : ℝ) (n : ℕ) : ℝ :=
  ((alpha + beta) / 2) *
      (Real.log ((alpha + beta) / 2) + 2 * Real.log (n : ℝ) - 1) +
    Real.log (n : ℝ) + 5 / 2

def claim_1 : Prop :=
  ∀ (alpha beta tau : ℝ), 0 < alpha → 0 < beta → 0 < tau →
    ∃ C_S C_T : ℝ, 0 < C_S ∧ 0 < C_T ∧
      (∀ (n : ℕ), 2 ≤ n → quantityS alpha beta n ≤ C_S) ∧
      (∀ (n : ℕ), 2 ≤ n → quantityT alpha beta n ≤ C_T * Real.log (n : ℝ))

end Audit.A2710s15

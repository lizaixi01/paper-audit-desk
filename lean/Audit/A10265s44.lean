import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s44

noncomputable def upBranch (c0 theta : ℝ) : ℝ × ℝ :=
  (Real.sqrt c0 * Real.cosh (theta / 2), Real.sqrt c0 * Real.sinh (theta / 2))

noncomputable def downBranch (c0 theta : ℝ) : ℝ × ℝ :=
  (Real.sqrt c0 * Real.sinh (theta / 2), Real.sqrt c0 * Real.cosh (theta / 2))

noncomputable def claim_1 : Prop :=
  ∀ (a b c0 theta : ℝ),
    0 ≤ c0 →
      ((a ^ 2 > b ^ 2 ∧ a = (upBranch c0 theta).1 ∧ b = (upBranch c0 theta).2) ∨
       (a ^ 2 < b ^ 2 ∧ a = (downBranch c0 theta).1 ∧ b = (downBranch c0 theta).2)) →
        a + b > 0 ∧
        (a ^ 2 - b ^ 2 = c0 ∨ a ^ 2 - b ^ 2 = -c0)

end Audit.A10265s44

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4283s13

open scoped BigOperators

noncomputable def gueJointDensity (n : ℕ) (Z : ℝ) (x : Fin n → ℝ) : ℝ :=
  Z ^ (-(n : ℝ) / 2) *
    (∏ i : Fin n, ∏ j : Fin n, if i < j then |x i - x j| ^ 2 else 1) *
    Real.exp (-(∑ i : Fin n, x i ^ 2) / (2 * (n : ℝ)))

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ Z : ℝ, 0 < Z ∧
      ∀ x : Fin n → ℝ,
        gueJointDensity n Z x =
          Z ^ (-(n : ℝ) / 2) *
            (∏ i : Fin n, ∏ j : Fin n, if i < j then |x i - x j| ^ 2 else 1) *
            Real.exp (-(∑ i : Fin n, x i ^ 2) / (2 * (n : ℝ)))

end Audit.A4283s13

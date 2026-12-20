import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6050s16

open scoped Pointwise

def claim_1 : Prop :=
  ∀ (n : ℕ) (c ε : ℝ), 2 < n → 0 < c → 0 < ε →
    ∃ c' ε' : ℝ, 0 < c' ∧ 0 < ε' ∧
      ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
        c * (A.card : ℝ) ^ (1 + ε) <
          (((insert 1 (A ∪ A⁻¹)) ^ n).card : ℝ) →
        c' * (A.card : ℝ) ^ (1 + ε') < (((A * A) * A).card : ℝ)

end Audit.A6050s16

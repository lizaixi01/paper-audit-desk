import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s9

open Filter Topology

noncomputable def liouvilleFun (n : ℕ) : ℝ := (-1 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors n)

def claim_1 : Prop :=
  ∀ a₁ a₂ : ℕ, ∀ b₁ b₂ : ℤ,
    (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 →
    ∀ ω : ℝ → ℝ, (∀ x : ℝ, 1 ≤ ω x ∧ ω x ≤ x) →
      Tendsto ω atTop atTop →
      ∀ ε : ℝ, ε > 0 → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
        |∑ n ∈ Finset.Ioc ⌊x / ω x⌋₊ ⌊x⌋₊,
          liouvilleFun (Int.toNat ((a₁ : ℤ) * (n : ℤ) + b₁)) *
          liouvilleFun (Int.toNat ((a₂ : ℤ) * (n : ℤ) + b₂)) / (n : ℝ)| ≤ ε * Real.log (ω x)

end Audit.A3478s9

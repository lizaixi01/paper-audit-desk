import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10337s1

-- 2109.01382v1, Proposition 3.4 (paper.tex, lines 1013–1024).
def claim_1 : Prop :=
  let ψ : ℝ → ℝ := fun t => Int.fract t - 1 / 2
  -- Lines 409–410. Since d, ℓ ≥ 1 and d²ℓ ≤ 2D, both indices are at most ⌊2D⌋.
  let S : ℝ → ℝ → ℝ → ℝ := fun x D δ =>
    let B := Finset.Icc 1 ⌊2 * D⌋₊
    ∑ d ∈ B, ∑ ℓ ∈ B,
      let n : ℝ := (d : ℝ) ^ 2 * (ℓ : ℝ)
      if D < n ∧ n ≤ 2 * D then
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ψ (x / (n + δ))
      else 0
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ x D δ : ℝ, 3 ≤ x → 1 ≤ D → D ≤ x ^ (8 / 11 : ℝ) →
      0 ≤ δ → δ ≤ ε⁻¹ →
      |S x D δ| ≤ C * ((x * D ^ 3) ^ (1 / 7 : ℝ) +
        (x * D ^ 2) ^ (1 / 6 : ℝ)) * x ^ ε

end Audit.A10337s1

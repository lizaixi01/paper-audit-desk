import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9835s1

def scaleOK (c : ℝ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
  ∀ (x : ℝ) (μ : Fin m → Fin n → ℝ), 0 < x → (∀ i j, 0 < μ i j) →
    let B := fun t : ℝ => 1 / (Real.exp (x / t) - 1)
    (∑ i, B (∑ j, μ i j)) + (∑ j, B (∑ i, μ i j)) ≥
      c * ∑ i, ∑ j, B (μ i j)

def claim_1 : Prop :=
  scaleOK 2 ∧ ∀ c : ℝ, scaleOK c → c ≤ 2

end Audit.A9835s1

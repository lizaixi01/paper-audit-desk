import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s15

open scoped Classical

def claim_1 : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ m n k : ℕ, 0 < n → n ≤ m → k ≤ m * n →
      let α : ℝ := (m : ℝ) / n
      let ε : ℝ := (k : ℝ) / Real.sqrt ((m : ℝ) * n)
      C₁ * Real.log n ≤ ε →
        let samples := Finset.powersetCard k (Finset.univ : Finset (Fin m × Fin n))
        let good := samples.filter fun E =>
          ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
            (∑ e ∈ E, x e.1 * y e.2) ≤
              C₂ * ε / ((n : ℝ) * Real.sqrt α) * (∑ i, |x i|) * (∑ j, |y j|) +
              C₂ * Real.sqrt (α * ε) *
                Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ j, (y j) ^ 2)
        (good.card : ℝ) / samples.card > 1 - 1 / (n : ℝ) ^ 5

end Audit.A10903s15

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10683s2

open MeasureTheory

-- Lemma 1. The last value is at most the order statistic of rank
-- ceil (α * N) iff strictly fewer than α * N values are smaller.
def claim_1 : Prop :=
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin (n + 1) → ℝ), Measurable Z →
    (∀ σ : Equiv.Perm (Fin (n + 1)),
      Measure.map (fun ω i => Z ω (σ i)) μ = Measure.map Z μ) →
    ∀ α : ℝ, 0 < α → α < 1 →
    let p := μ.real {ω | (((Finset.univ.filter
      (fun i => Z ω i < Z ω (Fin.last n))).card : ℕ) : ℝ) < α * (n + 1 : ℝ)}
    α ≤ p ∧ ((∀ᵐ ω ∂μ, Function.Injective (Z ω)) → p ≤ α + 1 / (n + 1 : ℝ))

end Audit.A10683s2

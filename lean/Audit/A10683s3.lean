import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10683s3

open MeasureTheory

-- The last value is at most the kth order statistic iff fewer than k
-- calibration values are strictly smaller. Ties count in the event.
-- [REPAIR] Domain: n is positive since the inflation factor contains 1/n.
-- [REPAIR] Endpoint: rank n+1 among n values means positive infinity,
-- as required by the full-sample rank identity in the proof of Lemma 2.
def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin (n + 1) → ℝ), Measurable Z →
    (∀ σ : Equiv.Perm (Fin (n + 1)), μ.map (fun ω i => Z ω (σ i)) = μ.map Z) →
    ∀ α : ℝ, 0 < α → α < 1 →
      let k := ⌈α * ((n : ℝ) + 1)⌉₊
      let p := μ.real {ω | (Finset.univ.filter
        (fun i : Fin n => Z ω i.castSucc < Z ω (Fin.last n))).card < k}
      α ≤ p ∧ ((∀ᵐ ω ∂μ, Function.Injective (Z ω)) → p ≤ α + 1 / (n : ℝ))

end Audit.A10683s3

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3069s7

noncomputable def hausdorffDeltaS (X : Type*) [MetricSpace X] (s ε : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ E : ℕ → Set X, (⋃ n, E n) = Set.univ ∧ (∀ n, Metric.diam (E n) < ε) ∧ t = ∑' n, (Metric.diam (E n)) ^ s}

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (s δ : ℝ), 0 ≤ s → 0 < δ →
    ∀ (N : ℕ), 0 < N →
      ∀ (a : Fin N → ℕ), (∀ i, 0 < a i) →
        ∀ (m : ℕ), 0 < m →
          ∀ (r : Fin N → ℝ) (x : Fin N → X), (∀ i, 0 < r i) → (∀ i, r i < δ) →
            Set.univ = {y : X | (m : ℝ) ≤ ∑ i, (a i : ℝ) * (Metric.ball (x i) (r i)).indicator (fun _ => (1 : ℝ)) y} →
            hausdorffDeltaS X s (6 * δ) ≤ (m : ℝ)⁻¹ * (6 : ℝ) ^ s * ∑ i, (a i : ℝ) * (r i) ^ s

end Audit.A3069s7

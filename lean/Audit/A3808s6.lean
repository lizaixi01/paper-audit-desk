import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s6

def claim_1 : Prop :=
  ∃ N0 : ℕ, ∀ (n m : ℕ) (hn : 0 < n) (hm : 0 < m), N0 ≤ n →
  ∀ (src tgt : Fin m → Fin n) (w R Z : Fin m → ℝ),
  (∀ i, 0 < w i) →
  (∀ i, 0 < R i) →
  ∀ (alpha eps : ℝ), 1 ≤ alpha →
  1 / Real.sqrt (n : ℝ) < eps → eps ≤ 1 →
  (∀ i, R i / alpha ≤ Z i) →
  Finset.sum Finset.univ (fun i => w i * Z i) ≤
    alpha * Finset.sum Finset.univ (fun i => w i * R i) →
  ∃ mu : MeasureTheory.Measure (Fin m → ℝ),
    MeasureTheory.IsProbabilityMeasure mu ∧
    (1 / 2 : ℝ) ≤
      (mu {wt0 : Fin m → ℝ | ∀ x : Fin n → ℝ,
        (1 - eps * alpha) *
          Finset.sum Finset.univ
            (fun i => (x (src i) - x (tgt i)) ^ 2 * wt0 i) ≤
        Finset.sum Finset.univ
          (fun i => (x (src i) - x (tgt i)) ^ 2 * w i) ∧
        Finset.sum Finset.univ
          (fun i => (x (src i) - x (tgt i)) ^ 2 * w i) ≤
        (1 + eps * alpha) *
          Finset.sum Finset.univ
            (fun i => (x (src i) - x (tgt i)) ^ 2 * wt0 i)}).toReal

end Audit.A3808s6

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s25

open MeasureTheory
open scoped BigOperators

def homogeneousAtPoint {d : ℕ} (q : Fin d → ℝ)
    (S : Fin (d + 1) → Set (Fin d → ℝ)) : Prop :=
  (∀ v : Fin (d + 1) → Fin d → ℝ,
    (∀ i, v i ∈ S i) → q ∈ convexHull ℝ (Set.range v)) ∨
  (∀ v : Fin (d + 1) → Fin d → ℝ,
    (∀ i, v i ∈ S i) → q ∉ convexHull ℝ (Set.range v))

def claim_1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ c_d : ℝ, 0 < c_d ∧
    ∀ (μ : Measure (Fin d → ℝ)),
      IsFiniteMeasure μ →
      (∀ (a : Fin d → ℝ) (b : ℝ), a ≠ 0 →
        μ ({x : Fin d → ℝ | ∑ i : Fin d, a i * x i = b}) = 0) →
      ∀ (S : Fin (d + 1) → Set (Fin d → ℝ)),
        (∀ i, MeasurableSet (S i)) →
        ∀ q : Fin d → ℝ,
          ∃ Y : Fin (d + 1) → Set (Fin d → ℝ),
            (∀ i, Y i ⊆ S i) ∧
            (∀ i, ENNReal.ofReal c_d * μ (S i) ≤ μ (Y i)) ∧
            homogeneousAtPoint q Y

end Audit.A3555s25

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4456s8

def CoverExponents (Y : Type) [MetricSpace Y] : Set ℝ :=
  {s | ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
    ∃ (n : ℕ) (U : Fin n → Set Y), (n : ℝ) ≤ C * r ^ (-s) ∧
      (∀ y : Y, ∃ i, y ∈ U i) ∧
      ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ r}

def claim_1 : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (d : ℝ), IsGLB (CoverExponents Y) d →
    ∀ b r₀ : ℝ, b < d → 0 < r₀ →
      ∃ r ∈ Set.Ioo (0 : ℝ) r₀, ∃ S : Finset Y, r ^ (-b) ≤ (S.card : ℝ) ∧
        (S : Set Y).PairwiseDisjoint (fun y => Metric.ball y r)

end Audit.A4456s8

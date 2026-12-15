import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s27

def BoundedGeometry (α : Type) [MetricSpace α] : Prop :=
  ∀ r : ℝ, 0 < r → ∃ N : ℕ,
    ∀ x : α, (Metric.ball x r).Finite ∧ (Metric.ball x r).ncard ≤ N

def PropertyA (α : Type) [MetricSpace α] : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ S : ℝ, 0 < S ∧
      ∃ U : α → Set α,
        (∀ x : α, x ∈ U x) ∧
        (∀ x : α, ∀ u : α, u ∈ U x → ∀ v : α, v ∈ U x → dist u v ≤ S) ∧
        ∀ x : α, ∀ y : α, x ≠ y →
          ∀ u : α, u ∈ U x → u ∈ U y →
            ∀ v : α, v ∈ U x → v ∈ U y → dist u v ≥ R

def ExactMetricSpace (α : Type) [MetricSpace α] : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∃ (ι : Type) (U : ι → Set α) (φ : ι → α → ℝ) (B : ℝ),
      0 ≤ B ∧
      (∀ i : ι, ∀ u : α, u ∈ U i → ∀ v : α, v ∈ U i → dist u v ≤ B) ∧
      (∀ x : α, ∃ i : ι, x ∈ U i) ∧
      (∀ i : ι, ∀ x : α, x ∉ U i → φ i x = 0) ∧
      (∀ i : ι, ∀ x : α, 0 ≤ φ i x ∧ φ i x ≤ 1) ∧
      (∀ x : α, Summable fun i : ι => φ i x) ∧
      (∀ x : α, ∑' i : ι, φ i x = 1) ∧
      (∀ x : α, ∀ y : α, dist x y ≤ R →
        Summable fun i : ι => |φ i x - φ i y|) ∧
      (∀ x : α, ∀ y : α, dist x y ≤ R →
        ∑' i : ι, |φ i x - φ i y| ≤ ε)

def claim_1 : Prop :=
  ∀ (α : Type) [MetricSpace α],
    (PropertyA α → ExactMetricSpace α) ∧
    (BoundedGeometry α → ExactMetricSpace α → PropertyA α)

end Audit.A3637s27

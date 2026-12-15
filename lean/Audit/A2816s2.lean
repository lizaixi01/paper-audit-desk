import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2816s2

def ProperlyConvexOpen {α : Type*} [TopologicalSpace α] (Ω : Set α) : Prop :=
  IsOpen Ω

def IsDistanceOn {α : Type*} (d : α → α → ℝ) (Ω : Set α) : Prop :=
  (∀ x ∈ Ω, d x x = 0) ∧
  (∀ x ∈ Ω, ∀ y ∈ Ω, d x y = d y x) ∧
  (∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, d x z ≤ d x y + d y z) ∧
  (∀ x ∈ Ω, ∀ y ∈ Ω, d x y = 0 → x = y)

def LipschitzOnWith {α β : Type*} [PseudoMetricSpace β]
    (K : ℝ) (d : α → α → ℝ) (f : α → β) (Ω : Set α) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, dist (f x) (f y) ≤ K * d x y

def DiameterIs {α : Type*} [PseudoMetricSpace α] (Ω : Set α) (R : ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ R) ∧
  (∀ ε > 0, ∃ x ∈ Ω, ∃ y ∈ Ω, ε < dist x y)

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (X : Type*) [TopologicalSpace X] (E : Type*) [PseudoMetricSpace E],
      ∀ (Ω : Set X), ProperlyConvexOpen Ω →
      ∀ (dΩ : X → X → ℝ), IsDistanceOn dΩ Ω →
      ∀ (ι : X → E), Function.Injective ι →
        ∀ (R : ℝ), 0 < R →
          DiameterIs (ι '' Ω) R →
          LipschitzOnWith (R / 2) dΩ ι Ω

end Audit.A2816s2

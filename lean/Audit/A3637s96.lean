import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s96

def ripsComplexSimplices (Γ : Type*) [PseudoMetricSpace Γ] (d : ℝ) (C : Set Γ) :
    Set (Set Γ) :=
  {s | s.Nonempty ∧ s.Finite ∧ s ⊆ C ∧ ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d}

def ripsComplexOfFamily (Γ : Type*) [PseudoMetricSpace Γ] (d : ℝ) (ι : Type*)
    (C : ι → Set Γ) : Set (Set Γ) :=
  ⋃ i, ripsComplexSimplices Γ d (C i)

def disjointFamilyAtScale (Γ : Type*) [PseudoMetricSpace Γ] (d : ℝ) (ι : Type*)
    (C : ι → Set Γ) : Prop :=
  ∀ i j : ι, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, d ≤ dist x y

def locallyFiniteSpace (Γ : Type*) [PseudoMetricSpace Γ] : Prop :=
  ∀ (x : Γ) (r : ℝ), (Metric.ball x r).Finite

def pointsAtLeastOneApart (Γ : Type*) [PseudoMetricSpace Γ] : Prop :=
  ∀ x y : Γ, x ≠ y → 1 ≤ dist x y

def claim_1 : Prop :=
  ∀ (Γ : Type*) [PseudoMetricSpace Γ],
    locallyFiniteSpace Γ → pointsAtLeastOneApart Γ →
    ∀ (ι : Type*) (C : ι → Set Γ) (d : ℝ), 0 ≤ d →
      disjointFamilyAtScale Γ d ι C →
      ripsComplexOfFamily Γ d ι C = ripsComplexSimplices Γ d (⋃ i, C i)

end Audit.A3637s96

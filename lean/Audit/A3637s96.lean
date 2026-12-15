import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s96

variable {α : Type*} [MetricSpace α]

def ripsOfSet (d : ℝ) (X : Set α) : Set (Finset α) :=
  {S | (S : Set α) ⊆ X ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ d}

def disjointFamily (d : ℝ) (C : Set (Set α)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, d ≤ dist x y

def claim_1 : Prop :=
  ∀ (d : ℝ) (C : Set (Set α)),
    disjointFamily d C →
    (⋃ A ∈ C, ripsOfSet d A) = ripsOfSet d (⋃ A ∈ C, A)

end Audit.A3637s96

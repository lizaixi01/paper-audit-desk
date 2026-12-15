import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s24

def RDisjoint (X : Type*) [MetricSpace X] (r : ℝ) (p : ℕ → Set X) : Prop :=
  ∀ j k : ℕ, j ≠ k → ∀ x ∈ p j, ∀ y ∈ p k, r ≤ dist x y

def HasFAsdim (X : Type*) [MetricSpace X] : Prop :=
  ∃ d : ℕ, ∀ r : ℝ, 0 < r →
    ∃ p : Fin (d + 1) → ℕ → Set X,
      (Set.univ = ⋃ i : Fin (d + 1), ⋃ j : ℕ, p i j) ∧
      (∀ i : Fin (d + 1), RDisjoint X r (p i)) ∧
      (∃ c : ℝ, ∀ i : Fin (d + 1), ∀ j : ℕ, ∀ x ∈ p i j, ∀ y ∈ p i j, dist x y ≤ c)

def CFam (X : Type*) [MetricSpace X] : ℕ → Set X → Prop
  | 0, Z => ∃ c : ℝ, ∀ x ∈ Z, ∀ y ∈ Z, dist x y ≤ c
  | n + 1, Z =>
      ∀ r : ℝ, 0 < r →
        ∃ p : Fin 2 → ℕ → Set X,
          (Z = ⋃ i : Fin 2, ⋃ j : ℕ, p i j) ∧
          (∀ i : Fin 2, RDisjoint X r (p i)) ∧
          (∀ i : Fin 2, ∀ j : ℕ, CFam X n (p i j : Set X))

def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X], HasFAsdim X ↔ ∃ n : ℕ, CFam X n (Set.univ : Set X)

end Audit.A3637s24

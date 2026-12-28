import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s12

open scoped BigOperators

def isProjection {E : Type*} [NormedAddCommGroup E] (X : Set E) (z p : E) : Prop :=
  p ∈ X ∧ ∀ y ∈ X, ‖z - p‖ ≤ ‖z - y‖

def weightedAverage {m n : ℕ} (a : Fin m → ℕ → Fin m → ℝ)
    (x : Fin m → ℕ → EuclideanSpace ℝ (Fin n)) (i : Fin m) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m, a i k j • x j k

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (X : Fin m → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i : Fin m, (X i).Nonempty) →
      (∀ i : Fin m, IsClosed (X i)) →
      (∀ i : Fin m, Convex ℝ (X i)) →
      Set.Nonempty (⋂ i : Fin m, X i) →
      ∀ (a : Fin m → ℕ → Fin m → ℝ),
        (∀ (i : Fin m) (k : ℕ) (j : Fin m), 0 ≤ a i k j) →
        (∀ (i : Fin m) (k : ℕ), (∑ j : Fin m, a i k j) = 1) →
        (∀ (k : ℕ) (j : Fin m), (∑ i : Fin m, a i k j) = 1) →
        ∀ (x : Fin m → ℕ → EuclideanSpace ℝ (Fin n)),
          (∀ i : Fin m, x i 0 ∈ X i) →
          (∀ (i : Fin m) (k : ℕ),
            isProjection (X i) (weightedAverage a x i k) (x i (k + 1))) →
          ∀ z ∈ (⋂ i : Fin m, X i),
            ∀ k : ℕ,
              ((∑ i : Fin m, ‖weightedAverage a x i (k + 1) - z‖ ^ 2) ≤
                  (∑ i : Fin m, ‖weightedAverage a x i k - z‖ ^ 2)) ∧
                ((∑ i : Fin m, ‖x i (k + 1) - z‖ ^ 2) ≤
                  (∑ i : Fin m, ‖x i k - z‖ ^ 2))

end Audit.A3619s12

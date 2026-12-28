import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s21

open scoped BigOperators
open scoped Classical

noncomputable def euclidProjection (n : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if h : ∃ x : EuclideanSpace ℝ (Fin n),
      x ∈ X ∧ ∀ z ∈ X, ‖y - x‖ ≤ ‖y - z‖ then
    Classical.choose h
  else y

noncomputable def weightedAverage (n m : ℕ)
    (a : Fin m → ℕ → Fin m → ℝ)
    (x : Fin m → ℕ → EuclideanSpace ℝ (Fin n))
    (i : Fin m) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m, a i k j • x j k

noncomputable def projectionError (n : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  euclidProjection n X y - y

def commonSet (n m : ℕ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, z ∈ X i}

def claim_1 : Prop :=
  ∀ (n m : ℕ), 0 < m →
  ∀ (X : Fin m → Set (EuclideanSpace ℝ (Fin n))),
    (∀ i : Fin m, (X i).Nonempty) →
    (∀ i : Fin m, IsClosed (X i)) →
    (∀ i : Fin m, Convex ℝ (X i)) →
    (commonSet n m X).Nonempty →
  ∀ (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ),
    (∀ i : Fin m,
      ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (f i)) →
  ∀ (a : Fin m → ℕ → Fin m → ℝ),
    (∃ η : ℝ, 0 < η ∧ η < 1 ∧
      (∀ (i : Fin m) (k : ℕ), η ≤ a i k i) ∧
      (∀ (i : Fin m) (k : ℕ) (j : Fin m),
        0 < a i k j → η ≤ a i k j)) →
    (∀ (i : Fin m) (k : ℕ) (j : Fin m), 0 ≤ a i k j) →
    (∀ (i : Fin m) (k : ℕ), (∑ j : Fin m, a i k j) = 1) →
    (∀ (j : Fin m) (k : ℕ), (∑ i : Fin m, a i k j) = 1) →
  ∀ (α : ℕ → ℝ), (∀ k : ℕ, 0 < α k) →
  ∀ (x : Fin m → ℕ → EuclideanSpace ℝ (Fin n)),
    (∀ i : Fin m, x i 0 ∈ X i) →
  ∀ (d : Fin m → ℕ → EuclideanSpace ℝ (Fin n)),
    (∀ (i : Fin m) (k : ℕ) (y : EuclideanSpace ℝ (Fin n)),
      f i (weightedAverage n m a x i k) +
          inner ℝ (d i k) (y - weightedAverage n m a x i k) ≤ f i y) →
    (∀ (i : Fin m) (k : ℕ),
      x i (k + 1) = euclidProjection n (X i)
        (weightedAverage n m a x i k - α k • d i k)) →
    ∀ (z : EuclideanSpace ℝ (Fin n)),
      z ∈ commonSet n m X →
      ∀ k : ℕ,
        (∑ i : Fin m, ‖x i (k + 1) - z‖ ^ 2)
        ≤ (∑ i : Fin m, ‖x i k - z‖ ^ 2)
          + (α k) ^ 2 * (∑ i : Fin m, ‖d i k‖ ^ 2)
          - 2 * α k * (∑ i : Fin m,
              (f i (weightedAverage n m a x i k) - f i z))
          - (∑ i : Fin m,
              ‖projectionError n (X i)
                (weightedAverage n m a x i k - α k • d i k)‖ ^ 2)

end Audit.A3619s21

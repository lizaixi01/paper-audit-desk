import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s9

open scoped BigOperators

def DoublyStochastic {m : ℕ} (a : Fin m → Fin m → ℕ → ℝ) : Prop :=
  (∀ (i j : Fin m) (k : ℕ), 0 ≤ a i j k) ∧
  (∀ (i : Fin m) (k : ℕ), ∑ j : Fin m, a i j k = 1) ∧
  (∀ (j : Fin m) (k : ℕ), ∑ i : Fin m, a i j k = 1)

def IsProjection {E : Type*} [NormedAddCommGroup E]
    (X : Set E) (u v : E) : Prop :=
  v ∈ X ∧ ∀ z : E, z ∈ X → ‖u - v‖ ≤ ‖u - z‖

def claim_1 : Prop :=
  ∀ (n m : ℕ), 0 < m →
  ∀ (X : Fin m → Set (EuclideanSpace ℝ (Fin n))),
    (∀ i : Fin m, Convex ℝ (X i)) →
    (∀ i : Fin m, IsClosed (X i)) →
    (∃ p : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, p ∈ X i) →
  ∀ (a : Fin m → Fin m → ℕ → ℝ),
    DoublyStochastic a →
  ∀ (x : Fin m → ℕ → EuclideanSpace ℝ (Fin n)),
    (∀ i : Fin m, x i 0 ∈ X i) →
  ∀ (w : Fin m → ℕ → EuclideanSpace ℝ (Fin n)),
    (∀ (i : Fin m) (k : ℕ), w i k = ∑ j : Fin m, a i j k • x j k) →
    (∀ (i : Fin m) (k : ℕ), IsProjection (X i) (w i k) (x i (k + 1))) →
  ∀ (e : Fin m → ℕ → EuclideanSpace ℝ (Fin n)),
    (∀ (i : Fin m) (k : ℕ), e i k = x i (k + 1) - w i k) →
  ∀ (k : ℕ) (p : EuclideanSpace ℝ (Fin n)),
    (∀ i : Fin m, p ∈ X i) →
    ∀ i : Fin m,
      ‖x i (k + 1) - p‖ ^ 2 ≤ ‖w i k - p‖ ^ 2 - ‖e i k‖ ^ 2

end Audit.A3619s9

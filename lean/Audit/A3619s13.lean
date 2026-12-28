import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s13

def weightedEstimate {m n : ℕ}
    (a : ℕ → Fin m → Fin m → ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m, a k i j • x k j

def commonSet {m n : ℕ}
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i : Fin m, z ∈ X i}

def IsProjection {n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (v p : EuclideanSpace ℝ (Fin n)) : Prop :=
  p ∈ X ∧ ∀ y ∈ X, ‖v - p‖ ≤ ‖v - y‖

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m →
  ∀ (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (a : ℕ → Fin m → Fin m → ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ i : Fin m, (X i).Nonempty) →
    (∀ i : Fin m, IsClosed (X i)) →
    (∀ i : Fin m, Convex ℝ (X i)) →
    (commonSet X).Nonempty →
    (∀ k : ℕ, ∀ i j : Fin m, 0 ≤ a k i j) →
    (∀ k : ℕ, ∀ i : Fin m, ∑ j : Fin m, a k i j = 1) →
    (∀ k : ℕ, ∀ j : Fin m, ∑ i : Fin m, a k i j = 1) →
    (∀ k : ℕ, ∀ i : Fin m, x k i ∈ X i) →
    (∀ k : ℕ, ∀ i : Fin m,
      IsProjection (X i) (weightedEstimate a x k i) (x (k + 1) i)) →
    ∀ z : EuclideanSpace ℝ (Fin n),
      z ∈ commonSet X →
        (Antitone (fun k : ℕ => ∑ i : Fin m, ‖weightedEstimate a x k i - z‖) ∧
         Antitone (fun k : ℕ => ∑ i : Fin m, ‖x k i - z‖))

end Audit.A3619s13

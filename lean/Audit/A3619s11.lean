import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s11

def claimWeightedSum {m n : ℕ}
    (a : ℕ → Fin m → Fin m → ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m, a k i j • x k j

def claimIsNearest {n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (v p : EuclideanSpace ℝ (Fin n)) : Prop :=
  p ∈ X ∧ (∀ q, q ∈ X → ‖v - p‖ ≤ ‖v - q‖)

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (Xs : Fin m → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i : Fin m, (Xs i).Nonempty ∧ IsClosed (Xs i) ∧ Convex ℝ (Xs i)) →
      (⋂ i : Fin m, Xs i).Nonempty →
      ∀ (a : ℕ → Fin m → Fin m → ℝ),
        (∀ (k : ℕ) (i j : Fin m), 0 ≤ a k i j) →
        (∀ (k : ℕ) (i : Fin m), (∑ j : Fin m, a k i j) = 1) →
        (∀ (k : ℕ) (j : Fin m), (∑ i : Fin m, a k i j) = 1) →
        ∀ (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
          (∀ i : Fin m, x 0 i ∈ Xs i) →
          (∀ (k : ℕ) (i : Fin m),
            claimIsNearest (Xs i) (claimWeightedSum a x k i) (x (k + 1) i)) →
          ∀ z : EuclideanSpace ℝ (Fin n),
            z ∈ (⋂ i : Fin m, Xs i) →
            ∀ k : ℕ,
              (∑ i : Fin m, ‖claimWeightedSum a x k i - z‖) ≤
                (∑ i : Fin m, ‖x k i - z‖)

end Audit.A3619s11

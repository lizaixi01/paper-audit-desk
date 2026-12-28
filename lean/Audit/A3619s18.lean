import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s18

def claimProj {E : Type*} [NormedAddCommGroup E] (X : Set E) (z p : E) : Prop :=
  p ∈ X ∧ ∀ y ∈ X, ‖z - p‖ ≤ ‖z - y‖

def claim_1 : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m →
  ∀ (X : Fin m → Set (EuclideanSpace ℝ (Fin n))),
    (∀ i : Fin m, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i)) →
    Set.Nonempty (⋂ i : Fin m, X i) →
    ∀ (a : ℕ → Fin m → Fin m → ℝ),
      (∃ η : ℝ, 0 < η ∧ η < 1 ∧
        (∀ (k : ℕ) (i : Fin m), η ≤ a k i i) ∧
        (∀ (k : ℕ) (i j : Fin m), 0 < a k i j → η ≤ a k i j)) →
      (∀ (k : ℕ) (i : Fin m),
        (∀ j : Fin m, 0 ≤ a k i j) ∧
        (∑ j : Fin m, a k i j) = 1) →
      (∀ (k : ℕ) (j : Fin m),
        (∑ i : Fin m, a k i j) = 1) →
      (∀ u v : Fin m,
        Relation.ReflTransGen
          (fun (p q : Fin m) => ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 0 < a k q p)
          u v) →
      (∃ B : ℕ, 1 ≤ B ∧
        ∀ u v : Fin m,
          (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 0 < a k v u) →
          ∀ k : ℕ, ∃ r : ℕ, k ≤ r ∧ r < k + B ∧ 0 < a r v u) →
      ∀ (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)),
        (∀ (k : ℕ) (i : Fin m), x k i ∈ X i) →
        (∀ (k : ℕ) (i : Fin m),
          claimProj (X i)
            (∑ j : Fin m, a k i j • x k j)
            (x (k + 1) i)) →
        let w : ℕ → Fin m → EuclideanSpace ℝ (Fin n) :=
          fun k i => ∑ j : Fin m, a k i j • x k j;
        ∃ xtilde : EuclideanSpace ℝ (Fin n),
          xtilde ∈ (⋂ i : Fin m, X i) ∧
          ∀ i : Fin m,
            Filter.Tendsto (fun k : ℕ => ‖x k i - xtilde‖) Filter.atTop (nhds (0 : ℝ)) ∧
            Filter.Tendsto (fun k : ℕ => ‖w k i - xtilde‖) Filter.atTop (nhds (0 : ℝ))

end Audit.A3619s18

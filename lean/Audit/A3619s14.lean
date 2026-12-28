import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s14

open scoped BigOperators
open Classical

noncomputable def setProj {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if h : ∃ y, y ∈ X ∧ ∀ z, z ∈ X → ‖x - y‖ ≤ ‖x - z‖ then
    Classical.choose h
  else
    x

def weightedAvg {m n : ℕ} (a : ℕ → Fin m → Fin m → ℝ)
    (s : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m, a k i j • s k j

noncomputable def projectedSeq {m n : ℕ}
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (a : ℕ → Fin m → Fin m → ℝ)
    (x0 : Fin m → EuclideanSpace ℝ (Fin n)) :
    ℕ → Fin m → EuclideanSpace ℝ (Fin n) :=
  Nat.rec (motive := fun _ => Fin m → EuclideanSpace ℝ (Fin n))
    x0
    (fun k prev i => setProj (X i) (∑ j : Fin m, a k i j • prev j))

noncomputable def projectionError {m n : ℕ}
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (a : ℕ → Fin m → Fin m → ℝ)
    (s : ℕ → Fin m → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  setProj (X i) (weightedAvg a s k i) - weightedAvg a s k i

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m →
  ∀ (X : Fin m → Set (EuclideanSpace ℝ (Fin n))),
    (∀ i : Fin m, (X i).Nonempty) →
    (∀ i : Fin m, IsClosed (X i)) →
    (∀ i : Fin m, Convex ℝ (X i)) →
    (⋂ i : Fin m, X i).Nonempty →
  ∀ (a : ℕ → Fin m → Fin m → ℝ),
    (∀ k : ℕ, ∀ i j : Fin m, 0 ≤ a k i j) →
    (∀ k : ℕ, ∀ i : Fin m, (∑ j : Fin m, a k i j) = 1) →
    (∀ k : ℕ, ∀ j : Fin m, (∑ i : Fin m, a k i j) = 1) →
  ∀ (x0 : Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ i : Fin m, x0 i ∈ X i) →
    ∀ i : Fin m,
      Filter.Tendsto
        (fun k : ℕ => projectionError X a (projectedSeq X a x0) k i)
        Filter.atTop (nhds (0 : EuclideanSpace ℝ (Fin n)))

end Audit.A3619s14

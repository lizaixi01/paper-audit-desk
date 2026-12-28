import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s10

open scoped BigOperators

abbrev Vec (n : ℕ) := Fin n → ℝ

def sqNorm {n : ℕ} (v : Vec n) : ℝ :=
  ∑ t : Fin n, (v t) ^ 2

def IsMetricProjection {n : ℕ} (X : Set (Vec n)) (z p : Vec n) : Prop :=
  p ∈ X ∧ ∀ y : Vec n, y ∈ X → sqNorm (z - p) ≤ sqNorm (z - y)

def wVector {m n : ℕ} (a : ℕ → Fin m → Fin m → ℝ)
    (xs : Fin m → ℕ → Vec n) (k : ℕ) (i : Fin m) : Vec n :=
  ∑ j : Fin m, (a k i j) • (xs j k)

def InCommon {m n : ℕ} (X : Fin m → Set (Vec n)) (z : Vec n) : Prop :=
  ∀ i : Fin m, z ∈ X i

def IsDoublyStochastic {m : ℕ} (a : ℕ → Fin m → Fin m → ℝ) : Prop :=
  (∀ (k : ℕ) (i j : Fin m), 0 ≤ a k i j) ∧
  (∀ (k : ℕ) (i : Fin m), ∑ j : Fin m, a k i j = 1) ∧
  (∀ (k : ℕ) (j : Fin m), ∑ i : Fin m, a k i j = 1)

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
  ∀ (X : Fin m → Set (Vec n)),
    (∀ i : Fin m, (X i).Nonempty) →
    (∀ i : Fin m, IsClosed (X i)) →
    (∀ i : Fin m, Convex ℝ (X i)) →
    (∃ z : Vec n, InCommon X z) →
  ∀ (a : ℕ → Fin m → Fin m → ℝ),
    IsDoublyStochastic a →
  ∀ (xs : Fin m → ℕ → Vec n),
    (∀ (i : Fin m) (k : ℕ), xs i k ∈ X i) →
    (∀ (i : Fin m) (k : ℕ),
      IsMetricProjection (X i) (wVector a xs k i) (xs i (k + 1))) →
  ∀ (z : Vec n), InCommon X z →
  ∀ k : ℕ,
    ∑ i : Fin m, sqNorm (wVector a xs k i - z) ≤
      ∑ i : Fin m, sqNorm (xs i k - z)

end Audit.A3619s10

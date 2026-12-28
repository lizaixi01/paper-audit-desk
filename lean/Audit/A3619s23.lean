import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s23

open scoped BigOperators

abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def sqNorm {n : ℕ} (x : Vec n) : ℝ :=
  ∑ r : Fin n, x r * x r

noncomputable def eNorm {n : ℕ} (x : Vec n) : ℝ :=
  Real.sqrt (sqNorm x)

noncomputable def eDist {n : ℕ} (x y : Vec n) : ℝ :=
  eNorm (x - y)

noncomputable def dot {n : ℕ} (x y : Vec n) : ℝ :=
  ∑ r : Fin n, x r * y r

def convexFunc {n : ℕ} (f : Vec n → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f

def isSubgrad {n : ℕ} (f : Vec n → ℝ) (x d : Vec n) : Prop :=
  ∀ y : Vec n, f x + dot d (y - x) ≤ f y

def isProj {n : ℕ} (X : Set (Vec n)) (w p : Vec n) : Prop :=
  p ∈ X ∧ ∀ z : Vec n, z ∈ X → eDist w p ≤ eDist w z

def isClosedConvex {n : ℕ} (X : Set (Vec n)) : Prop :=
  IsClosed X ∧ Convex ℝ X

def weightsRule {m : ℕ} (a : Fin m → Fin m → ℕ → ℝ) : Prop :=
  ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧
    ∀ (i j : Fin m) (k : ℕ),
      eta ≤ a i i k ∧ (0 < a i j k → eta ≤ a i j k)

def doublyStochastic {m : ℕ} (a : Fin m → Fin m → ℕ → ℝ) : Prop :=
  (∀ (i : Fin m) (k : ℕ),
    (∀ j : Fin m, 0 ≤ a i j k) ∧ (∑ j : Fin m, a i j k) = 1) ∧
  (∀ (j : Fin m) (k : ℕ), (∑ i : Fin m, a i j k) = 1)

def infOften {m : ℕ} (a : Fin m → Fin m → ℕ → ℝ)
    (src dst : Fin m) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 0 < a dst src k

def stronglyConnected {m : ℕ} (a : Fin m → Fin m → ℕ → ℝ) : Prop :=
  ∀ i j : Fin m, Relation.ReflTransGen (infOften a) i j

def boundedIntervals {m : ℕ} (a : Fin m → Fin m → ℕ → ℝ) : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧
    ∀ (src dst : Fin m), infOften a src dst →
      ∀ k : ℕ, ∃ r : ℕ, k ≤ r ∧ r ≤ k + B - 1 ∧ 0 < a dst src r

noncomputable def mix {n m : ℕ} (a : Fin m → Fin m → ℕ → ℝ)
    (x : Fin m → ℕ → Vec n) (i : Fin m) (k : ℕ) : Vec n :=
  ∑ j : Fin m, a i j k • x j k

noncomputable def average {n m : ℕ} (x : Fin m → ℕ → Vec n) (k : ℕ) : Vec n :=
  ((m : ℝ)⁻¹) • ∑ j : Fin m, x j k

def claim_1 : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m →
  ∀ (X : Fin m → Set (Vec n)) (f : Fin m → Vec n → ℝ)
    (a : Fin m → Fin m → ℕ → ℝ) (alpha : ℕ → ℝ)
    (x : Fin m → ℕ → Vec n) (d : Fin m → ℕ → Vec n),
    (∀ i : Fin m, (X i).Nonempty ∧ isClosedConvex (X i)) →
    (∀ i : Fin m, convexFunc (f i)) →
    weightsRule a →
    doublyStochastic a →
    stronglyConnected a →
    boundedIntervals a →
    (∃ Xbar : Set (Vec n), Xbar.Nonempty ∧ isClosedConvex Xbar ∧
      (∀ i : Fin m, X i = Xbar)) →
    (∃ L : ℝ, 0 < L ∧ ∀ (i : Fin m) (z g : Vec n),
      z ∈ X i → isSubgrad (f i) z g → eNorm g ≤ L) →
    (∀ k : ℕ, 0 < alpha k) →
    (∀ i : Fin m, x i 0 ∈ X i) →
    (∀ (i : Fin m) (k : ℕ),
      isSubgrad (f i) (mix a x i k) (d i k)) →
    (∀ (i : Fin m) (k : ℕ),
      isProj (X i) (mix a x i k - alpha k • d i k) (x i (k + 1))) →
    Summable (fun k : ℕ => alpha k ^ 2) →
    ∀ i : Fin m,
      Summable (fun k : ℕ =>
        alpha (k + 1) * eNorm (x i (k + 1) - average x (k + 1)))

end Audit.A3619s23

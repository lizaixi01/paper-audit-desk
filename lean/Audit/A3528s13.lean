import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s13

noncomputable def ord2 (x : Int) : WithTop Nat :=
  if x = 0 then ⊤ else ((Int.natAbs x).factorization 2 : WithTop Nat)

def natGcdList : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl Nat.gcd x

def isPermutationMatrix {n : Nat} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i, ∑ j, M i j = 1) ∧
    (∀ j, ∑ i, M i j = 1) ∧
    (∀ i j, M i j = 0 ∨ M i j = 1)

def hasNoFixedPoints {n : Nat} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i, M i i = 0

structure AssociationScheme where
  n : Nat
  d : Nat
  classes : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ
  zeroClass : Fin (d + 1)
  oneClass : Fin (d + 1)
  zeroClass_eq : classes zeroClass = 1
  oneClass_eq : classes oneClass = 1
  classes_entry : ∀ i a b, classes i a b = 0 ∨ classes i a b = 1
  symmetric : ∀ i, classes i = Matrix.transpose (classes i)
  sumClasses : ∑ i, classes i = Matrix.of (fun _ _ => (1 : ℂ))
  intersectionNumbers :
    ∀ i j, ∃ c : Fin (d + 1) → Nat,
      classes i * classes j = ∑ k, (c k : ℂ) • classes k

structure SchemeGraph extends AssociationScheme where
  adjacencyClass : Fin (d + 1)
  adjacencyMatrix : Matrix (Fin n) (Fin n) ℂ
  adjacency_eq : adjacencyMatrix = classes adjacencyClass
  eigenvalues : Fin (d + 1) → Int
  strictEigenvalueOrder :
    ∀ i j, i < j → eigenvalues i > eigenvalues j
  idempotents : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ
  idempotent :
    ∀ i, idempotents i * idempotents i = idempotents i
  orthogonalIdempotents :
    ∀ i j, i ≠ j → idempotents i * idempotents j = 0
  sumIdempotents : ∑ i, idempotents i = 1
  eigenvalueEquation :
    ∀ i, adjacencyMatrix * idempotents i = (eigenvalues i : ℂ) • idempotents i
  alpha : Nat
  alpha_pos : 0 < alpha
  alpha_eq :
    alpha =
      natGcdList
        (List.map
          (fun k => Int.natAbs (eigenvalues ⟨0, Nat.zero_lt_succ d⟩ - eigenvalues k))
          (List.finRange (d + 1)))

def basisVector {n : Nat} (u : Fin n) : Fin n → ℂ :=
  fun v => if v = u then 1 else 0

noncomputable def walkOperator (X : SchemeGraph) (t : ℝ) : Matrix (Fin X.n) (Fin X.n) ℂ :=
  ∑ j,
    Complex.exp (Complex.I * (t : ℂ) * (X.eigenvalues j : ℂ)) •
      X.idempotents j

noncomputable def perfectStateTransfer (X : SchemeGraph) (t : ℝ) (u v : Fin X.n) : Prop :=
  ∃ z : ℂ,
    (walkOperator X t).mulVec (basisVector u) =
      z • basisVector v

def positiveIndices (X : SchemeGraph) (tIndex : Fin (X.d + 1)) :
    Set (Fin (X.d + 1)) :=
  {j | X.classes tIndex * X.idempotents j = X.idempotents j}

def negativeIndices (X : SchemeGraph) (tIndex : Fin (X.d + 1)) :
    Set (Fin (X.d + 1)) :=
  Set.univ \ positiveIndices X tIndex

noncomputable def claim_1 : Prop :=
  ∀ (X : SchemeGraph) (u v : Fin X.n) (t : ℝ) (tIndex : Fin (X.d + 1)),
    u ≠ v ∧ 0 ≤ t ∧ X.classes tIndex u v = 1 →
      perfectStateTransfer X t u v ↔
        isPermutationMatrix (X.classes tIndex) ∧
        X.classes tIndex * X.classes tIndex = 1 ∧
        hasNoFixedPoints (X.classes tIndex) ∧
        (∀ j, ∃ m : Int, (X.eigenvalues j : ℝ) = (m : ℝ)) ∧
        (∀ j ∈ positiveIndices X tIndex,
          ord2 (X.eigenvalues ⟨0, Nat.zero_lt_succ X.d⟩ - X.eigenvalues j) >
            ord2 (X.alpha : Int)) ∧
        (∀ l ∈ negativeIndices X tIndex,
          ord2 (X.eigenvalues ⟨0, Nat.zero_lt_succ X.d⟩ - X.eigenvalues l) =
            ord2 (X.alpha : Int)) ∧
        ∃ k : Int,
          Odd k ∧
          t = (k : ℝ) * (Real.pi / (X.alpha : ℝ))

end Audit.A3528s13

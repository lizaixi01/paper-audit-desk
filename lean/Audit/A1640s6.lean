import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s6

def IsPartitionOf (lam : List Nat) (n : Nat) : Prop :=
  0 < n ∧ lam ≠ [] ∧
  (∀ a ∈ lam, 0 < a) ∧
  List.Pairwise (fun a b => a ≥ b) lam ∧
  lam.sum = n

def insertAsc (a : Nat) (l : List Nat) : List Nat :=
  match l with
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertAsc a bs

def sortAsc (l : List Nat) : List Nat :=
  match l with
  | [] => []
  | a :: as => insertAsc a (sortAsc as)

def insertDesc (a : Nat) (l : List Nat) : List Nat :=
  match l with
  | [] => [a]
  | b :: bs => if a ≥ b then a :: b :: bs else b :: insertDesc a bs

def sortDesc (l : List Nat) : List Nat :=
  match l with
  | [] => []
  | a :: as => insertDesc a (sortDesc as)

noncomputable def valuesOfA (n : Nat) (A : Finset (Fin n)) : List Nat :=
  A.toList.map (fun i : Fin n => i.val + 1)

def gapsAux (n first prev : Nat) : List Nat → List Nat
  | [] => [n - prev + first]
  | y :: ys => (y - prev) :: gapsAux n first y ys

def gapsPrinted (n : Nat) : List Nat → List Nat
  | [] => []
  | a :: rest => a :: gapsAux n a a rest

noncomputable def lambdaOfA (n : Nat) (A : Finset (Fin n)) : List Nat :=
  sortDesc (gapsPrinted n (sortAsc (valuesOfA n A)))

def cyclicPrefixSum (n : Nat) (m : Fin n) (j : Nat)
    (x : Fin (2 * n) → ℝ) : ℝ :=
  ∑ k : Fin (2 * n),
    if ((k.val + 2 * n - 2 * m.val) % (2 * n)) < 2 * j
    then x k else 0

def InShiftedCatalan (n : Nat) (m : Fin n)
    (x : Fin (2 * n) → ℝ) : Prop :=
  (∀ k, 0 ≤ x k) ∧
  (∑ k : Fin (2 * n), x k = (n : ℝ)) ∧
  ∀ j : Nat, 1 ≤ j → j < n →
    cyclicPrefixSum n m j x ≥ (j : ℝ)

def Q (n : Nat) (A : Finset (Fin n)) : Set (Fin (2 * n) → ℝ) :=
  {x | ∀ i ∈ A, InShiftedCatalan n i x}

def blockSum (n start len : Nat) (x : Fin (2 * n) → ℝ) : ℝ :=
  ∑ k : Fin (2 * n),
    if start ≤ k.val ∧ k.val < start + 2 * len then x k else 0

def BlockIsCatalan (n start len : Nat)
    (x : Fin (2 * n) → ℝ) : Prop :=
  blockSum n start len x = (len : ℝ) ∧
  ∀ j : Nat, 1 ≤ j → j < len →
    blockSum n start j x ≥ (j : ℝ)

def BlocksAreCatalan (n start : Nat)
    (x : Fin (2 * n) → ℝ) : List Nat → Prop
  | [] => True
  | a :: as =>
      BlockIsCatalan n start a x ∧
      BlocksAreCatalan n (start + 2 * a) x as

def CProduct (n : Nat) (lam : List Nat) :
    Set (Fin (2 * n) → ℝ) :=
  {x | (∀ k, 0 ≤ x k) ∧ BlocksAreCatalan n 0 x lam}

noncomputable def indicatorFun {n : Nat}
    (S : Set (Fin (2 * n) → ℝ)) :
    (Fin (2 * n) → ℝ) → ℤ :=
  fun x =>
    letI : Decidable (x ∈ S) := Classical.propDecidable (x ∈ S)
    if x ∈ S then (1 : ℤ) else 0

def claim_1 : Prop :=
  ∀ (n : Nat) (lam : List Nat) (A : Finset (Fin n)),
    IsPartitionOf lam n →
    lambdaOfA n A = lam →
    indicatorFun (Q n A) = indicatorFun (CProduct n lam)

end Audit.A1640s6

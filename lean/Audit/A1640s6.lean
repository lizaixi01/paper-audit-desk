import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s6

def insertDesc (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: bs => if b ≤ a then a :: b :: bs else b :: insertDesc a bs

def sortDesc : List ℕ → List ℕ
  | [] => []
  | a :: as => insertDesc a (sortDesc as)

def gapTail (n first prev : ℕ) : List ℕ → List ℕ
  | [] => [n - prev + first]
  | a :: as => (a - prev) :: gapTail n first a as

def rawGaps (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => a :: gapTail n a a as

def subsetList (n : ℕ) (A : Finset ℕ) : List ℕ :=
  List.map (fun i => i + 1)
    (List.filter (fun i => decide (i + 1 ∈ A)) (List.range n))

def lambdaA (n : ℕ) (A : Finset ℕ) : List ℕ :=
  sortDesc (rawGaps n (subsetList n A))

def nonIncreasing : List ℕ → Prop
  | [] => True
  | _ :: [] => True
  | a :: b :: rest => b ≤ a ∧ nonIncreasing (b :: rest)

def isPartitionOf (l : List ℕ) (n : ℕ) : Prop :=
  l.sum = n ∧ nonIncreasing l ∧ ∀ a ∈ l, 0 < a

def rangeSum {N : ℕ} (x : Fin N → ℝ) (l r : ℕ) : ℝ :=
  ∑ i : Fin N, if l ≤ i.val ∧ i.val < r then x i else 0

def cyclicSum {N : ℕ} (x : Fin N → ℝ) (start len : ℕ) : ℝ :=
  ∑ i : Fin N,
    if (i.val + N - (start % N)) % N < len then x i else 0

def catalanBlock {N : ℕ} (x : Fin N → ℝ) (start k : ℕ) : Prop :=
  rangeSum x start (start + 2 * k) = (k : ℝ) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
      rangeSum x start (start + 2 * j) ≥ (j : ℝ)

def catalanProductFrom (N : ℕ) (x : Fin N → ℝ) :
    List ℕ → ℕ → Prop
  | [], _ => True
  | k :: ks, start =>
      catalanBlock x start k ∧
        catalanProductFrom N x ks (start + 2 * k)

def inCatalanProduct (n : ℕ) (parts : List ℕ) :
    Set (Fin (2 * n) → ℝ) :=
  {x | (∀ i : Fin (2 * n), 0 ≤ x i) ∧
    catalanProductFrom (2 * n) x parts 0}

def inCnShift (n : ℕ) (x : Fin (2 * n) → ℝ) (m : ℕ) : Prop :=
  (∀ i : Fin (2 * n), 0 ≤ x i) ∧
    (∑ i : Fin (2 * n), x i = (n : ℝ)) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
      cyclicSum x (2 * m) (2 * j) ≥ (j : ℝ)

def Q (n : ℕ) (A : Finset ℕ) : Set (Fin (2 * n) → ℝ) :=
  {x | ∀ a ∈ A, inCnShift n x (a - 1)}

noncomputable def paperIndicator {N : ℕ} (S : Set (Fin N → ℝ)) :
    (Fin N → ℝ) → ℤ :=
  Set.indicator S (fun _ => (1 : ℤ))

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (lam : List ℕ) (A : Finset ℕ),
      isPartitionOf lam n →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      lambdaA n A = lam →
      paperIndicator (Q n A) =
        paperIndicator (inCatalanProduct n lam)

end Audit.A1640s6

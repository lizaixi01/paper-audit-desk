import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7033

open SimpleGraph

/-- A rainbow S-tree in G: a tree subgraph on some vertex set W containing S,
whose edges are edges of G and receive pairwise distinct colours. -/
def rxSTree {V : Type*} (G : SimpleGraph V) {kappa : Type*} (c : Sym2 V → kappa)
    (S : Finset V) : Prop :=
  ∃ (W : Finset V) (T : SimpleGraph ↥(W : Set V)),
    S ⊆ W ∧ T ≤ G.induce (W : Set V) ∧ T.IsTree ∧
      Set.InjOn (fun e : Sym2 ↥(W : Set V) => c (Sym2.map Subtype.val e)) T.edgeSet

/-- The k-rainbow index of G is at most l: some colouring with l colours gives,
for every k-subset S of vertices, a rainbow S-tree. -/
def rxIndexLe {V : Type*} (G : SimpleGraph V) (k l : ℕ) : Prop :=
  ∃ c : Sym2 V → Fin l, ∀ S : Finset V, S.card = k → rxSTree G c S

/-- t(n,k,l): the minimum number of edges of a connected graph of order n
with k-rainbow index at most l; infinite when there is no such graph. -/
noncomputable def tMin (n k l : ℕ) : ℕ∞ :=
  ⨅ (G : SimpleGraph (Fin n)) (_ : G.Connected) (_ : rxIndexLe G k l),
    (by classical exact (G.edgeFinset.card : ℕ∞))

/-- The number of edges in the four-branch construction of Theorem 2.15. -/
def rosePathEdges (n l : ℕ) : ℕ := 3 * (n - l) + (2 * l - n - 1)

def ceilDivNat (a b : ℕ) : ℕ := (a + b - 1) / b

def thm211T (n l : ℕ) : ℕ := ceilDivNat (n - 2) (l - 3)

def thm211Q (n l : ℕ) : ℕ := (n - 2) / (l - 3)

def thm211RHS (n l : ℕ) : ℕ :=
  n + thm211T n l
    + Nat.choose (thm211T n l) 2 * (n - 2 - thm211Q n l * (l - 3))
    + Nat.choose (thm211T n l + thm211Q n l - thm211T n l) 2
        * (l + 1 + thm211Q n l * (l - 3) - n)

/-- Proposition 2.1: the exact values of t(n,3,2) and t(n,3,3) for n up to 5,
the non-existence of a connected graph with 3-rainbow index at most 2 for n at least 6,
and the upper bounds on t(n,3,3) for n at least 6. -/
def claim_1 : Prop :=
  (tMin 3 3 2 = 2 ∧ tMin 4 3 2 = 4 ∧ tMin 5 3 2 = (Nat.choose 5 2 : ℕ∞) ∧
      ∀ n : ℕ, 6 ≤ n → ¬ ∃ G : SimpleGraph (Fin n), G.Connected ∧ rxIndexLe G 3 2) ∧
    (tMin 3 3 3 = 2 ∧ tMin 4 3 3 = 3 ∧ tMin 5 3 3 = 5 ∧
      ∀ n : ℕ, 6 ≤ n → Even n → tMin n 3 3 ≤ ((n * n / 4 : ℕ) : ℕ∞)) ∧
    (∀ n : ℕ, 6 ≤ n → Odd n →
      tMin n 3 3 ≤ (((n + 3) * (n - 1) / 4 : ℕ) : ℕ∞))

/-- Theorem 2.7: t(n,3,4) is at most (n choose 2) - n + 1 for n at least 3. -/
def claim_2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → tMin n 3 4 ≤ ((Nat.choose n 2 - n + 1 : ℕ) : ℕ∞)

/-- Proposition 2.9: t(n,3,5) is at most 2n - 2 for n at least 3. -/
def claim_3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → tMin n 3 5 ≤ ((2 * n - 2 : ℕ) : ℕ∞)

/-- Theorem 2.10: t(n,3,6) is at most 2n - 3 for n at least 3. -/
def claim_4 : Prop :=
  ∀ n : ℕ, 3 ≤ n → tMin n 3 6 ≤ ((2 * n - 3 : ℕ) : ℕ∞)

/-- Theorem 2.11: for 7 at most l at most (n-1)/2, t(n,3,l) is at most the printed
expression with t the ceiling of (n-2)/(l-3). -/
def claim_5 : Prop :=
  ∀ n l : ℕ, 7 ≤ l → 2 * l ≤ n - 1 → tMin n 3 l ≤ (thm211RHS n l : ℕ∞)

/-- Theorem 2.12: for n/2 at most l at most n-3, t(n,3,l) is at most 2n-l-1. -/
def claim_6 : Prop :=
  ∀ n l : ℕ, n ≤ 2 * l → l ≤ n - 3 → tMin n 3 l ≤ ((2 * n - l - 1 : ℕ) : ℕ∞)

/-- Proposition 2.13: for n at least 4, t(n,3,n-2) = n and t(n,3,n-1) = n-1. -/
def claim_7 : Prop :=
  ∀ n : ℕ, 4 ≤ n → tMin n 3 (n - 2) = (n : ℕ∞) ∧ tMin n 3 (n - 1) = ((n - 1 : ℕ) : ℕ∞)

/-- Theorem 2.15: t(n,n-1,n-2) is at most 2n - 4. -/
def claim_8 : Prop :=
  ∀ n : ℕ, tMin n (n - 1) (n - 2) ≤ ((2 * n - 4 : ℕ) : ℕ∞)

end Audit.A7033

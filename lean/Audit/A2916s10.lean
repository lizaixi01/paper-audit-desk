import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s10

structure Hypergraph (n k : ℕ) where
  edgeSet : Finset (Finset (Fin n))
  uniform : ∀ e ∈ edgeSet, e.card = k
  nontrivial : edgeSet.Nonempty

def Hypergraph.degree {n k : ℕ} (G : Hypergraph n k) (i : Fin n) : ℕ :=
  (G.edgeSet.filter (fun e => i ∈ e)).card

def Hypergraph.Cored {n k : ℕ} (G : Hypergraph n k) (i : Fin n) : Prop :=
  G.degree i = 1

def Hypergraph.Intersectional {n k : ℕ} (G : Hypergraph n k) (i : Fin n) : Prop :=
  1 < G.degree i

def Hypergraph.IsCored {n k : ℕ} (G : Hypergraph n k) : Prop :=
  ∀ e ∈ G.edgeSet, ∃ i ∈ e, G.Cored i

def Hypergraph.IsPower {n k : ℕ} (G : Hypergraph n k) : Prop :=
  ∃ base : Finset (Finset (Fin n)),
    (∀ e ∈ base, e.card = 2) ∧
    ∃ added : Finset (Fin n) → Finset (Fin n),
      (∀ e ∈ base, (added e).card = k - 2) ∧
      (∀ e ∈ base, Disjoint e (added e)) ∧
      (∀ e ∈ base, ∀ f ∈ base, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ base, ∀ f ∈ base, e ≠ f → Disjoint (added e) (added f)) ∧
      G.edgeSet = base.image (fun e => e ∪ added e)

def Hypergraph.HEigenvector {n k : ℕ} (G : Hypergraph n k)
    (x : Fin n → ℝ) (lam : ℝ) : Prop :=
  ∀ i, lam * x i ^ (k - 1) =
    (G.degree i : ℝ) * x i ^ (k - 1) -
      ((G.edgeSet.filter (fun e => i ∈ e)).card : ℝ) /
        (Nat.factorial (k - 1) : ℝ) *
        ∑ e ∈ G.edgeSet.filter (fun e => i ∈ e),
          ∏ s ∈ e.erase i, x s

def claim_1 : Prop :=
  ∀ (n k : ℕ), 3 ≤ k → Odd k → k ≤ n →
    ∀ (G : Hypergraph n k), G.IsPower →
      ∀ (x : Fin n → ℝ) (lam : ℝ), 1 < lam →
        G.HEigenvector x lam →
        ∀ e ∈ G.edgeSet,
          ((∀ i ∈ e, G.Intersectional i →
              (∀ j ∈ e, j ≠ i → ¬ G.Intersectional j)) →
            ∀ s ∈ e, G.Cored s → x s ≠ 0 →
              ∀ i ∈ e, G.Intersectional i → x i * x s < 0) ∧
          ((∀ i ∈ e, G.Intersectional i →
              ∀ j ∈ e, G.Intersectional j → j = i) →
            ∀ s ∈ e, G.Cored s → x s ≠ 0 →
              ∀ i ∈ e, G.Intersectional i →
                ∀ j ∈ e, G.Intersectional j → x i * x j < 0)

end Audit.A2916s10

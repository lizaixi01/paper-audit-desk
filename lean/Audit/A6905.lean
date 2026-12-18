import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6905

open scoped BigOperators

/- Auxiliary definitions and Lemma 7 for arXiv math/0611932. -/

/-- The graph G(A) of a matrix: an edge from j to i when A i j is positive. -/
def graphEdgeB {ι : Type*} (A : Matrix ι ι ℝ) : ι → ι → Prop :=
  fun j i => 0 < A i j

/-- Reachability in the graph G(A). -/
def graphReachB {ι : Type*} (A : Matrix ι ι ℝ) (a b : ι) : Prop :=
  Relation.ReflTransGen (graphEdgeB A) a b

/-- The graph G(A) contains a spanning tree rooted at some vertex. -/
def HasSpanningTreeB {ι : Type*} (A : Matrix ι ι ℝ) : Prop :=
  ∃ root, ∀ v, graphReachB A root v

/-- Membership in Gamma_s: spanning tree rooted at a vertex with a self-loop. -/
def InGammaSB {ι : Type*} (A : Matrix ι ι ℝ) : Prop :=
  ∃ root, 0 < A root root ∧ ∀ v, graphReachB A root v

/-- The block matrix M_0 of Lemma 7: identity in the first diagonal block and on
the subdiagonal. -/
def blockM0 (mu n : ℕ) : Matrix (Fin mu × Fin n) (Fin mu × Fin n) ℝ :=
  fun a b =>
    if (a.1.val = 0 ∧ b.1.val = 0) ∨ (b.1.val + 1 = a.1.val) then
      (if a.2 = b.2 then (1 : ℝ) else 0)
    else 0

/-- The block matrix N of Lemma 7: first block row [A_1, ..., A_mu], other rows
zero. -/
def blockN {mu n : ℕ} (A : Fin mu → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin mu × Fin n) (Fin mu × Fin n) ℝ :=
  fun a b => if a.1.val = 0 then A b.1 a.2 b.2 else 0

/-- The block matrices M_i = M_0^i + N of Lemma 7. -/
def blockM {mu n : ℕ} (A : Fin mu → Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    Matrix (Fin mu × Fin n) (Fin mu × Fin n) ℝ :=
  blockM0 mu n ^ i + blockN A

/-- The sum F(M) of the blocks in the first block row. -/
def blockF {mu n : ℕ} (h : 0 < mu)
    (M : Matrix (Fin mu × Fin n) (Fin mu × Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun r c => ∑ b : Fin mu, M (⟨0, h⟩, r) (b, c)

/-- Lemma 7: if the graph of the first block row sum of M_i contains a spanning
tree, then M_i lies in Gamma_s. -/
def claim_7 : Prop :=
  ∀ (mu n : ℕ) (h : 0 < mu) (A : Fin mu → Matrix (Fin n) (Fin n) ℝ),
    (∀ (j : Fin mu) (r c : Fin n), 0 ≤ A j r c) →
    ∀ i : ℕ, 1 ≤ i → i ≤ mu - 1 →
      HasSpanningTreeB (blockF h (blockM A i)) → InGammaSB (blockM A i)

end Audit.A6905

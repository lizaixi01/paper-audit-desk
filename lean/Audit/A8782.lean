import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8782

-- A rainbow S-tree in G: a tree subgraph on some vertex set W containing S,
-- whose edges are edges of G and receive pairwise distinct colours.
def rxSTree {V : Type*} (G : SimpleGraph V) {kappa : Type*} (c : Sym2 V → kappa)
    (S : Finset V) : Prop :=
  ∃ (W : Finset V) (T : SimpleGraph ↥(W : Set V)),
    S ⊆ W ∧ T ≤ G.induce (W : Set V) ∧ T.IsTree ∧
      Set.InjOn (fun e : Sym2 ↥(W : Set V) => c (Sym2.map Subtype.val e)) T.edgeSet

-- The k-rainbow index of G is at most l: some colouring with l colours gives,
-- for every k-subset S of vertices, a rainbow S-tree.
def rxIndexLe {V : Type*} (G : SimpleGraph V) (k l : ℕ) : Prop :=
  ∃ c : Sym2 V → Fin l, ∀ S : Finset V, S.card = k → rxSTree G c S

-- t(n,k,l): the minimum number of edges of a connected graph of order n
-- with k-rainbow index at most l; infinite when there is no such graph.
noncomputable def tMin (n k l : ℕ) : ℕ∞ :=
  ⨅ (G : SimpleGraph (Fin n)) (_ : G.Connected) (_ : rxIndexLe G k l),
    (by classical exact (G.edgeFinset.card : ℕ∞))

-- Theorem 2.15: t(n,n-1,n-2) is at most 2n - 4. The paper defines
-- t(n,k,l) only for 2 at most l at most n-1 and 2 at most k at most n,
-- which for k = n-1 and l = n-2 requires n at least 4; that restriction
-- is made explicit.
def claim_8 : Prop :=
  ∀ n : ℕ, 4 ≤ n → tMin n (n - 1) (n - 2) ≤ ((2 * n - 4 : ℕ) : ℕ∞)

end Audit.A8782

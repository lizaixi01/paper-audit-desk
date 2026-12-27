import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s10

noncomputable def paper_adjacency_matrix {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  fun u v => if G.Adj u v then (1 : ℝ) else 0

noncomputable def graph_edge_count {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset V).sum fun u =>
    (Finset.univ : Finset V).sum fun v =>
      if G.Adj u v then (1 : ℕ) else 0) / 2

noncomputable def induced_edge_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((Finset.univ : Finset V).sum fun u =>
    (Finset.univ : Finset V).sum fun v =>
      if u ∈ S ∧ v ∈ S ∧ G.Adj u v then (1 : ℕ) else 0) / 2

noncomputable def mu_n {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf {x : ℝ | Polynomial.eval x (Matrix.charpoly (paper_adjacency_matrix G)) = 0}

noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n m : ℕ),
    Fintype.card V = n →
    graph_edge_count G = m →
    ∀ V1 V2 : Finset V,
      V1.Nonempty →
      V2.Nonempty →
      V1 ∪ V2 = Finset.univ →
      V1 ∩ V2 = ∅ →
      mu_n G ≤
        (2 * (induced_edge_count G V1 : ℝ) / (V1.card : ℝ)) +
        (2 * (induced_edge_count G V2 : ℝ) / (V2.card : ℝ)) -
        (2 * (m : ℝ) / (n : ℝ))

end Audit.A2765s10

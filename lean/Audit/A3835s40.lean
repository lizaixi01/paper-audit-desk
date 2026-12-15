import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s40

def commonNeighbors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

def paperMatrix {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k l : ℕ) :
    Matrix V V ℝ :=
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let n : ℕ := Fintype.card V
  A ^ 2 - (((k : ℝ) + 1 - (l : ℝ))) • A -
    (((n : ℝ) - 1) * (l : ℝ)) • (1 : Matrix V V ℝ)

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k l : ℕ),
    k ≤ l →
    (∀ u v : V, G.Adj u v →
      (commonNeighbors G u v).card ≤ k) →
    (∀ u v : V, u ≠ v →
      (commonNeighbors G u v).card ≤ l) →
    ∀ i : V, ∑ j : V, paperMatrix G k l i j ≤ 0

end Audit.A3835s40

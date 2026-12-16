import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3381s4

noncomputable def graphColoringCount (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : ℕ :=
  Fintype.card (G.Coloring (Fin q))

noncomputable def graphChromaticPoly (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial ℚ :=
  ∑ A ∈ G.edgeFinset.powerset,
    (-1 : Polynomial ℚ) ^ A.card *
      Polynomial.X ^ Fintype.card (SimpleGraph.fromEdgeSet (↑A : Set (Sym2 V))).ConnectedComponent

noncomputable def graphComponentCount (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Fintype.card G.ConnectedComponent

noncomputable def graphChromaticCoeffSeq (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) : ℤ :=
  (-1 : ℤ) ^ i *
    ((graphChromaticPoly V G).coeff (Fintype.card V - i)).num

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let d := Fintype.card V - graphComponentCount V G
    let a := graphChromaticCoeffSeq V G
    (∀ i, i ≤ d → 0 ≤ a i) ∧
    (∀ i, 0 < i → i < d → a (i - 1) * a (i + 1) < (a i) ^ 2) ∧
    (∀ i j k, i < j → j < k → k ≤ d → a i ≠ 0 → a k ≠ 0 → a j ≠ 0)

end Audit.A3381s4

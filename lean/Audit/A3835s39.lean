import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s39

open SimpleGraph Matrix
open scoped BigOperators

noncomputable def shiftedSquare {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k l : ℕ) : Matrix V V ℝ :=
  let A := G.adjMatrix ℝ
  A ^ 2 - ((k : ℝ) + 1 - l) • A - (((Fintype.card V : ℝ) - 1) * l) • (1 : Matrix V V ℝ)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (k l : ℕ),
    (∑ v : V, shiftedSquare G k l u v) =
      (∑ v ∈ G.neighborFinset u, ((G.degree v : ℝ) - (k + 1 : ℝ))) -
        (Fintype.card V - (G.degree u : ℝ) - 1) * l

end Audit.A3835s39

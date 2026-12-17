import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s19

open Finset Matrix SimpleGraph

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    let n := Fintype.card V
    let m := G.edgeFinset.card
    4 ≤ n → (univ.filter (fun v => G.degree v = n - 1)).card = n - 2 →
    (univ.filter (fun v => G.degree v = n - 2)).card = 2 →
      ∃ j : V, 1 / (2 * (m : ℝ) + 2 * n) + 2 * (m : ℝ) / n <
        (G.isHermitian_adjMatrix ℝ).eigenvalues j

end Audit.A3835s19

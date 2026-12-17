import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3770s17

open Finset Matrix SimpleGraph

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    let N := Fintype.card V
    let n : ℝ := N
    let m : ℝ := G.edgeFinset.card
    let values := (G.isHermitian_adjMatrix ℝ).eigenvalues
    4 ≤ N →
    (univ.filter (fun v => G.degree v = N - 1)).card = N - 2 →
    (univ.filter (fun v => G.degree v = N - 2)).card = 2 →
      (∃! e, e ∈ Gᶜ.edgeFinset) ∧
      2 * m = n ^ 2 - n - 2 ∧
      IsGreatest (Set.range values) ((n - 3 + Real.sqrt (n ^ 2 + 2 * n - 7)) / 2)

end Audit.A3770s17

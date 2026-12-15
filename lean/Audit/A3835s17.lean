import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s17

open Matrix in
/-- The maximum eigenvalue of the adjacency matrix of a finite simple graph. -/
noncomputable def graphMu {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup {x : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧ (G.adjMatrix ℝ).mulVec v = x • v}

def claim_1 : Prop :=
  ∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (_ : DecidableRel G.Adj),
    let n : ℕ := Fintype.card V
    let m : ℕ := G.edgeFinset.card
    4 ≤ n →
    (Finset.univ.filter (fun v : V => G.degree v = n - 1)).card = n - 2 →
    (Finset.univ.filter (fun v : V => G.degree v = n - 2)).card = 2 →
    graphMu G - 2 * (m : ℝ) / (n : ℝ) > 1 / (2 * (m : ℝ) + 2 * (n : ℝ))

end Audit.A3835s17

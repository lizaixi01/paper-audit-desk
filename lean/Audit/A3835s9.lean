import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s9

noncomputable def adjMatR (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j => if G.Adj i j then (1 : ℝ) else 0
noncomputable def muOf (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup { lam : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ (adjMatR V G).mulVec x = lam • x }
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (muOf V G) ^ 2 ≥ (1 / (Fintype.card V : ℝ)) * ∑ u : V, ((G.degree u : ℝ) ^ 2)

end Audit.A3835s9

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s9

noncomputable def adjEntry (V : Type*) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℝ := if G.Adj i j then 1 else 0
noncomputable def spectralRadius (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := sSup {r : ℝ | ∃ x : V → ℝ, (∑ v : V, x v * x v) = 1 ∧ r = ∑ i : V, ∑ j : V, adjEntry V G i j * x i * x j}
noncomputable def degreeReal (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℝ := ((Finset.univ.filter (G.Adj u)).card : ℝ)
def claim_1 : Prop := ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 0 < Fintype.card V → (spectralRadius V G) ^ 2 ≥ (1 / (Fintype.card V : ℝ)) * ∑ u : V, (degreeReal V G u) ^ 2

end Audit.A3835s9

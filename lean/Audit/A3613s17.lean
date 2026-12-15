import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s17

noncomputable def indepSetCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  {S : Set V | ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b}.ncard

def claim_1 : Prop :=
  ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ (d N : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = N → G.IsRegularOfDegree d →
      (indepSetCount G : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 + ε d) * (N : ℝ))

end Audit.A3613s17

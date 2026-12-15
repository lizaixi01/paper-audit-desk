import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s18

def indepSetCount (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powerset.filter (fun s => ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b)).card

def claim_1 : Prop :=
  ∃ C : ℝ, ∀ (d N : ℕ), 1 ≤ d →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = N → (∀ v : V, G.degree v = d) →
      (indepSetCount V G : ℝ) ≤
        (2 : ℝ) ^ (((1 : ℝ) / 2 + C * (d : ℝ) ^ (-0.1 : ℝ)) * (N : ℝ))

end Audit.A3613s18

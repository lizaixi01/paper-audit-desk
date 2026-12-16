import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s19

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def indepSetCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (univ.powerset.filter (fun s => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b)).card

def claim_1 : Prop :=
  ∃ C : ℝ, ∀ (d : ℕ) (N : ℕ) (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    1 ≤ d → Fintype.card V = N → G.IsRegularOfDegree d →
    (indepSetCount G : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) / 2 * (1 + 1 / (d : ℝ) + C / (d : ℝ) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ))))

end Audit.A3613s19

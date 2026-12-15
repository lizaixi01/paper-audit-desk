import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s19

noncomputable def indepCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powerset.filter (fun s => ∀ v ∈ s, ∀ w ∈ s, ¬ G.Adj v w)).card

def claim_1 : Prop :=
  ∃ C : ℝ, ∀ (d N : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
    1 ≤ d → Fintype.card V = N → G.IsRegularOfDegree d →
    (indepCount G : ℝ) ≤
      Real.exp (Real.log 2 *
        ((N : ℝ) / 2 * (1 + 1 / (d : ℝ) +
          C / (d : ℝ) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)))))

end Audit.A3613s19

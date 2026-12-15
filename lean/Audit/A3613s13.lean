import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s13

open Classical in
noncomputable def indepSetCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  (Finset.univ.powerset.filter
    (fun s : Finset V => ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b)).card

noncomputable def completeBipartiteKdd (d : ℕ) : SimpleGraph (Bool × Fin d) :=
  SimpleGraph.fromRel (fun x y => x.1 ≠ y.1)

open Classical in
def claim_1 : Prop :=
  ∀ (N d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V = N → 0 < d → G.IsRegularOfDegree d →
    (indepSetCount G : ℝ) ≤
      (indepSetCount (completeBipartiteKdd d) : ℝ) ^ ((N : ℝ) / (2 * (d : ℝ))) ∧
    (indepSetCount (completeBipartiteKdd d) : ℝ) ^ ((N : ℝ) / (2 * (d : ℝ))) =
      ((2 : ℝ) ^ (d + 1) - 1) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s13

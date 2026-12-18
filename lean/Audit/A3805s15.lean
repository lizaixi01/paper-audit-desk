import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s15

open Finset

noncomputable def neighbors {V : Type} (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V := by
  classical
  exact U.filter (fun u => u ∈ G.neighborSet v)

noncomputable def away {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) : Finset V := by
  classical
  exact univ.filter (fun v => v ≠ w ∧ ¬ G.Adj w v)

noncomputable def twoAway {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) : Finset V := by
  classical
  exact (away G w).filter (fun v => ∃ u : V, G.Adj w u ∧ G.Adj u v)

noncomputable def valenceIn {V : Type} (G : SimpleGraph V) (U : Finset V) (v : V) : ℕ :=
  (neighbors G U v).card

noncomputable def factor (p d : ℝ) : ℝ := Real.rpow (1 + p * d) d⁻¹

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V), G.Connected → (∀ v, valenceIn G univ v ≤ valenceIn G univ w) →
    ∀ p : ℝ, 0 < p →
      let R := away G w
      let B := twoAway G w
      let neighborProduct := ∏ u ∈ neighbors G univ w, factor p (valenceIn G univ u)
      neighborProduct + p * (∏ u ∈ B,
          factor p (valenceIn G R u + 1) / factor p (valenceIn G univ u + 1)) ≥
        factor p (valenceIn G univ w + 1) * neighborProduct

end Audit.A3805s15

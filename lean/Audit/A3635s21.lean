import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s21

def eNeighborhood (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (G.induce (G.neighborSet v)).edgeFinset.card

def ChromLe (V : Type) (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∃ N : ℕ, (N : ℝ) ≤ t ∧ Nonempty (G.Coloring (Fin N))

def claim_1 : Prop :=
  ∃ K ζ0 : ℝ,
    0 < K ∧ 0 < ζ0 ∧ ζ0 < 1 ∧ 1 / K ≤ ζ0 ∧
    ∀ ζ : ℝ,
    ∀ D : ℕ,
    ∀ (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      0 < ζ → ζ ≤ ζ0 → G.maxDegree ≤ D →
      (∀ v : V, (eNeighborhood V G v : ℝ) ≤ ζ * (D : ℝ) ^ 2) →
      ChromLe V G (K * (D : ℝ) / Real.log (1 / ζ))

end Audit.A3635s21

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s17

noncomputable def granvilleIndepSets {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun s : Finset V => ∀ v ∈ s, ∀ w ∈ s, ¬ G.Adj v w)

noncomputable def granvilleI {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (granvilleIndepSets G).card

def claim_1 : Prop :=
  ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ (d N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      (∀ v : Fin N, G.degree v = d) →
      (granvilleI G : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 + ε d) * (N : ℝ))

end Audit.A3613s17

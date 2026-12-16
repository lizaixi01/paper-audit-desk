import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s7

noncomputable def adjacencyEigenvalues (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Set ℝ :=
  {x : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ (G.adjMatrix ℝ).mulVec v = x • v}

noncomputable def spectralMu (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  sSup (adjacencyEigenvalues n G)

def claim_1 : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree (r + 1) → spectralMu n G ≤ (1 - 1 / (r : ℝ)) * (n : ℝ)

end Audit.A3835s7

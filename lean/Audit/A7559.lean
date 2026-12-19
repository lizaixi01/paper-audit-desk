import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7559

open scoped BigOperators

noncomputable def LEL {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  let h := SimpleGraph.isHermitian_lapMatrix (R := ℝ) G
  ∑ i : Fin (n - 1), Real.sqrt (h.eigenvalues₀ (Fin.castLE (by simp) i))

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Real.sqrt (2 * (G.edgeFinset.card : ℝ)) ≤ LEL G ∧
      LEL G ≤ Real.sqrt (2 * (G.edgeFinset.card : ℝ))

def claim_2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    LEL G ≤ Real.sqrt (2 * (G.edgeFinset.card : ℝ)) ∧
      Real.sqrt (2 * (G.edgeFinset.card : ℝ)) < 2 * (G.edgeFinset.card : ℝ)

end Audit.A7559

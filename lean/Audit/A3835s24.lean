import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s24

def isSubregular {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∃ x d, (∀ v, v ≠ x → G.degree v = d) ∧ (G.degree x = d + 1 ∨ d = G.degree x + 1)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n →
    G.edgeFinset.card = m →
    (∃ u v, G.degree u ≠ G.degree v) →
    ∀ μ : ℝ,
      Module.End.HasEigenvalue (Matrix.mulVecLin (G.adjMatrix ℝ)) μ →
      (∀ t : ℝ, Module.End.HasEigenvalue (Matrix.mulVecLin (G.adjMatrix ℝ)) t → t ≤ μ) →
      ¬ isSubregular G →
      μ - 2 * (m : ℝ) / (n : ℝ) > 1 / (2 * (m : ℝ) + 2 * (n : ℝ))

end Audit.A3835s24

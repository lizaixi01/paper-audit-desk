import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.PosDef

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s5

noncomputable def blend {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  a • G.degMatrix ℝ + (1 - a) • G.adjMatrix ℝ

/-- Proposition 6, p. 7. The global range of the parameter is [0,1]. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ),
    1/2 < a → a ≤ 1 →
    (blend G a).PosSemidef ∧ ((∀ v, 0 < G.degree v) → (blend G a).PosDef)

end Audit.A4849s5

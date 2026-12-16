import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s6

noncomputable def blend {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  a • G.degMatrix ℝ + (1 - a) • G.adjMatrix ℝ

/-- Proposition 8, p. 7. The printed statement does not require r ≥ 2. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d r : ℕ) (a : ℝ),
    G.IsRegularOfDegree d → G.chromaticNumber = r →
    0 ≤ a → a < 1 / (r : ℝ) → ¬ (blend G a).PosSemidef

end Audit.A4849s6

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s26

noncomputable def muAdj (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  sSup (spectrum ℝ (G.adjMatrix ℝ))

noncomputable def quotientB1 (n k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), ((k : ℝ) + 1) / ((n : ℝ) - 1)],
    ![(k : ℝ) + 1, (k : ℝ) - ((k : ℝ) + 1) / ((n : ℝ) - 1)]]

noncomputable def charPolyB1 (n k : ℕ) : Polynomial ℝ :=
  (quotientB1 n k).charpoly

noncomputable def c1 (n k : ℕ) : ℝ :=
  ((n : ℝ) * (k : ℝ) + 1) / (n : ℝ) + 1 / ((n : ℝ) * ((k : ℝ) + 3))

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (k m : ℕ) (u : Fin n),
    4 ≤ n →
    (∃ a b : Fin n, G.degree a ≠ G.degree b) →
    (∀ v : Fin n, G.degree v = k ∨ G.degree v = k + 1) →
    (∃! v : Fin n, G.degree v = k + 1) →
    G.degree u = k + 1 →
    2 * m = n * k + 1 →
    k ≤ n - 2 →
    (charPolyB1 n k).eval (muAdj n G) ≥ 0 ∧
    0 > (charPolyB1 n k).eval (c1 n k) ∧
    muAdj n G > c1 n k

end Audit.A3835s26

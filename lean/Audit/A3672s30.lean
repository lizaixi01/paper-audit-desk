import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s30

open Classical in
noncomputable def adjMatC (n : ℕ) (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

open Classical in
noncomputable def energyM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ((A * A.conjTranspose).charpoly.roots.map fun x => (Complex.sqrt x).re).sum

open Classical in
noncomputable def claim_1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  (n : ℝ) / 2 ≤ (G.edgeFinset.card : ℝ) →
  energyM (adjMatC n G)
      ≤ 2 * (G.edgeFinset.card : ℝ) / (n : ℝ)
        + Real.sqrt (((n : ℝ) - 1) *
            (2 * (G.edgeFinset.card : ℝ)
              - (2 * (G.edgeFinset.card : ℝ) / (n : ℝ)) ^ 2))
    ∧ 2 * (G.edgeFinset.card : ℝ) / (n : ℝ)
        + Real.sqrt (((n : ℝ) - 1) *
            (2 * (G.edgeFinset.card : ℝ)
              - (2 * (G.edgeFinset.card : ℝ) / (n : ℝ)) ^ 2))
      ≤ ((n : ℝ) / 2) * (1 + Real.sqrt (n : ℝ))

end Audit.A3672s30

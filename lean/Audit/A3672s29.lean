import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s29

noncomputable def adjMat (n : ℕ) (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  letI : DecidableRel G.Adj := fun i j => Classical.propDecidable (G.Adj i j)
  Matrix.of fun i j => if G.Adj i j then 1 else 0

noncomputable def energyMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i)

noncomputable def energyGraph {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  energyMat (adjMat n G)

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ ∃ G : SimpleGraph (Fin n),
        (1 - ε) * ((n : ℝ) / 2) * (1 + Real.sqrt (n : ℝ)) ≤ energyGraph G

end Audit.A3672s29

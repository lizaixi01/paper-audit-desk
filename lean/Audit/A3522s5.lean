import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s5

noncomputable def spectralLam (α : ℝ) : ℝ := (1 - α) / (2 * α)

noncomputable def allOnesMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ => 1

noncomputable def adjMat {N : ℕ} (G : SimpleGraph (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => @ite ℝ (G.Adj i j) (Classical.propDecidable _) 1 0

def equiangularFamily (α : ℝ) (d N : ℕ) : Prop :=
  ∃ fam : Fin N → Submodule ℝ (EuclideanSpace ℝ (Fin d)),
    (∀ i, Module.finrank ℝ (fam i) = 1) ∧
    Function.Injective fam ∧
    ∀ i j, i ≠ j → ∀ x y : EuclideanSpace ℝ (Fin d),
      x ∈ fam i → y ∈ fam j → ‖x‖ = 1 → ‖y‖ = 1 →
      |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ x y| = α

noncomputable def spectralMatrix (α : ℝ) {N : ℕ} (G : SimpleGraph (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  (spectralLam α) • (1 : Matrix (Fin N) (Fin N) ℝ)
    - adjMat G
    + (1 / 2 : ℝ) • allOnesMatrix N

noncomputable def claim_1 : Prop :=
  ∀ α : ℝ, ∀ d N : ℕ, 0 < α → α < 1 →
    (equiangularFamily α d N ↔
      ∃ G : SimpleGraph (Fin N),
        Matrix.PosSemidef (spectralMatrix α G) ∧
        Matrix.rank (spectralMatrix α G) ≤ d)

end Audit.A3522s5

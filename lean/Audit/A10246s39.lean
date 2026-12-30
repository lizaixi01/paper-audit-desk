import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s39

noncomputable def dotProd (n : ℕ) (u v : Fin n → ℝ) : ℝ :=
  Finset.sum (Finset.univ : Finset (Fin n)) (fun i => u i * v i)

noncomputable def quadForm (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) : ℝ :=
  dotProd n u (A.mulVec v)

def isSymmMatrix (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  H.transpose = H

def isPosDef (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  isSymmMatrix n H ∧ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < quadForm n H x x

def claim_1 : Prop :=
  ∀ (n : ℕ) (g b : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
    isSymmMatrix n H → isPosDef n H →
      let q : ℝ := quadForm n H⁻¹ g g
      let r : ℝ := quadForm n H⁻¹ g b
      let s : ℝ := quadForm n H⁻¹ b b
      r ^ 2 / s - q ≤ 0 ∧ q * s ≥ r ^ 2

end Audit.A10246s39

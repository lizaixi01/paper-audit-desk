import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s32

def IsMoorePenrose {p : ℕ}
    (A G : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  A * G * A = A ∧ G * A * G = G ∧
    Matrix.transpose (A * G) = A * G ∧
    Matrix.transpose (G * A) = G * A

noncomputable def mpInverse {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  @dite (Matrix (Fin p) (Fin p) ℝ)
    (∃ G : Matrix (Fin p) (Fin p) ℝ, IsMoorePenrose A G)
    (Classical.propDecidable _)
    (fun h => Classical.choose h)
    (fun _ => (0 : Matrix (Fin p) (Fin p) ℝ))

noncomputable def hatBetaLS {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  Matrix.mulVec
    (mpInverse (Matrix.transpose X * X))
    (Matrix.mulVec (Matrix.transpose X) y)

noncomputable def omegaRidge {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ) : Fin p → ℝ :=
  Matrix.mulVec
    ((Matrix.transpose X * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹)
    (Matrix.mulVec (Matrix.transpose X) y)

def claim_1 : Prop :=
  ∀ (n p : ℕ), 0 < n → n < p →
    ∀ (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ),
      Filter.Tendsto
        (fun lam : ℝ => omegaRidge X y lam)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (hatBetaLS X y))

end Audit.A10236s32

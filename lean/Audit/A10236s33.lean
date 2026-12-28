import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s33

noncomputable def sisOmega (n p : ℕ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  Matrix.mulVec (Matrix.transpose X) y

noncomputable def ridgeOmega (n p : ℕ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ) : Fin p → ℝ :=
  Matrix.mulVec
    ((Matrix.transpose X * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹)
    (Matrix.mulVec (Matrix.transpose X) y)

def claim_1 : Prop :=
  ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ),
    Filter.Tendsto
      (fun lam : ℝ => lam • ridgeOmega n p X y lam)
      (Filter.atTop ⊓ Filter.principal {lam : ℝ | 0 < lam})
      (nhds (sisOmega n p X y))

end Audit.A10236s33

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s26

def claim_1 : Prop :=
  ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ),
    n < p →
      (Matrix.det (Matrix.transpose X * X) = 0 ∧
        ¬ Function.Injective
          (fun (β : Fin p → ℝ) => Matrix.mulVec X β))

end Audit.A10236s26

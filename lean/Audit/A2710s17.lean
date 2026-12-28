import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s17

def uotPlanSum {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, X i j

noncomputable def uotEntropy {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(∑ i : Fin n, ∑ j : Fin n, X i j * (Real.log (X i j) - 1))

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (X : Matrix (Fin n) (Fin n) ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ X i j) →
      (let x := uotPlanSum X;
       x - x * Real.log x ≤ uotEntropy X ∧
         uotEntropy X ≤ 2 * x * Real.log (n : ℝ) + x - x * Real.log x)

end Audit.A2710s17

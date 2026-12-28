import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s34

noncomputable def ridgeScore (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ) : Fin p → ℝ :=
  ((Matrix.transpose X * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹).mulVec ((Matrix.transpose X).mulVec y)

def SameAbsoluteRanking {p : ℕ} (v w : Fin p → ℝ) : Prop :=
  ∀ i j, |v i| ≤ |v j| ↔ |w i| ≤ |w j|

def claim_1 : Prop :=
  ∀ (n p : ℕ) (lam : ℝ), 0 < lam →
    ∀ (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ),
      SameAbsoluteRanking (ridgeScore n p X y lam)
        (fun i => lam * ridgeScore n p X y lam i)

end Audit.A10236s34

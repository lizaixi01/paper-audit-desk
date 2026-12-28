import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3521s10

def binaryVec (n : ℕ) : Type := Fin n → Fin 2

def T (n : ℕ) (x y z : binaryVec n) : ℝ :=
  ∏ i : Fin n, ((2 : ℝ) - (((x i).val : ℝ) + ((y i).val : ℝ) + ((z i).val : ℝ)))

def claim_1 : Prop :=
  ∀ (n : ℕ) (x y z : binaryVec n),
    (T n x y z ≠ 0) ↔
      ¬ ∃ i : Fin n, ((x i).val + (y i).val + (z i).val = 2)

end Audit.A3521s10

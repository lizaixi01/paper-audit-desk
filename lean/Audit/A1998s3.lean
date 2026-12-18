import Mathlib.Data.Int.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1998s3

def thirdBlockShift (w : ℕ × ℕ) : ℕ × ℕ := (w.1 % 3, (w.2 + 2) % 3)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  thirdBlockShift (0, 0) = (2, 0) ∧ thirdBlockShift (1, 0) = (0, 0)

end Audit.A1998s3

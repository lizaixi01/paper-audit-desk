import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2495s6

def example_3_1_e : ℕ := (3 ^ (5 - 1) - 1) / 2 + 3 ^ 4 + 1

def claim_1 : Prop :=
  example_3_1_e = 122 ∧
    Nat.card {x : GaloisField 3 5 | (x + 1) ^ example_3_1_e + x ^ example_3_1_e + (1 : GaloisField 3 5) = 0} = 122

end Audit.A2495s6

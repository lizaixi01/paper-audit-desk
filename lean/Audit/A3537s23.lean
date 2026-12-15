import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3537s23

def claim_1 : Prop :=
  (Nat.divisors (Nat.gcd 20 (2^4 - 1))).card = 3

end Audit.A3537s23

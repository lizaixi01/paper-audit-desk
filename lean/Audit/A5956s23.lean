import Mathlib.NumberTheory.Divisors

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5956s23

-- Theorem 3.2 counts n-isometry classes in the multiplicative group
-- of the field of size q by the positive divisors of gcd(n, q - 1).
def isometryClassCount (n q : ℕ) : ℕ :=
  (Nat.gcd n (q - 1)).divisors.card

-- The printed count refers to F_(2^4) despite the surrounding F_(5^2) example.
def claim_1 : Prop :=
  isometryClassCount 20 (2 ^ 4) = 3

end Audit.A5956s23

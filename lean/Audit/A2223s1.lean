import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2223s1

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  let p : Polynomial ℤ := Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 5 * Polynomial.X + 2
  p.IsRoot 2

end Audit.A2223s1

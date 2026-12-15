import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4159s1

/-- Example 4.5, affine rational points over a field of order 16.
    The parameter is allowed to be any root of the stated polynomial. -/
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = 16 →
    ∀ a : K, a ^ 4 + a + 1 = 0 →
      ({p : K × K |
        let u := p.1 ^ 2 + p.1
        let v := p.2 ^ 2 + p.2
        u ^ 2 + u * v + v ^ 2 + a = 0} : Set (K × K)).ncard = 36

end Audit.A4159s1

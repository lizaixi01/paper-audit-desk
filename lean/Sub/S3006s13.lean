import Mathlib
import Audit.A3006
import Audit.A3006s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3006s13

theorem solution : Audit.A3006.claim_13 ↔ Audit.A3006s13.claim_1 := by
  constructor
  · rintro h n k hk _ ⟨s, r, hs, hr, hn⟩ hsmall
    exact h k n s r (by omega) hs (by omega) (by omega) hr hn hsmall
  · intro h k n s r hk hs hr _ hrk hn hsmall
    have lower : 1 * (2*k-1) ≤ (s-1)*(2*k-1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [one_mul] at lower
    exact h n k (by omega) (by omega) ⟨s, r, hs, hrk, hn⟩ hsmall

end Sub.S3006s13

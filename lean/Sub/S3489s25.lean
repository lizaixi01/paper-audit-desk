import Mathlib
import Audit.A3489
import Audit.A3489s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3489s25

private theorem sameCount (n m : ℕ) :
    Audit.A3489s25.classCount n m = Audit.A3489.numBoundaryClasses n m := by
  have hs : Audit.A3489s25.borderSymmetries n m = Audit.A3489.bSymGroup n m := by
    unfold Audit.A3489s25.borderSymmetries Audit.A3489.bSymGroup
    have hr : (Equiv.prodComm (Fin m → Bool) (Fin m → Bool)) = Audit.A3489.bPermR m :=
      Equiv.ext (fun _ => rfl)
    have hc : Audit.A3489s25.invert m = Audit.A3489.bPermC m :=
      Equiv.ext (fun _ => rfl)
    have ha : Audit.A3489s25.twist n m = Audit.A3489.bPermA n m :=
      Equiv.ext (fun _ => rfl)
    rw [hr, hc, ha]
  unfold Audit.A3489s25.classCount Audit.A3489.numBoundaryClasses
  rw [hs]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3489.claim_25 ↔ Audit.A3489s25.claim_1 := by
  constructor
  · intro h n m hm hfit hn hodd
    rw [sameCount]
    exact h n m hn hodd hm hfit
  · intro h n m hn hodd hm hfit
    have h' := h n m hm hfit hn hodd
    rw [sameCount] at h'
    exact h'

end Sub.S3489s25

import Mathlib
import Audit.A3731
import Audit.A3731s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3731s32

open scoped BigOperators

theorem solution : Audit.A3731.claim_32 ↔ Audit.A3731s32.claim_1 := by
  unfold Audit.A3731.claim_32 Audit.A3731s32.claim_1
  constructor
  · intro h n m M A δ x v e eps T f hd hs ht hb hM hT hr
    exact h n m M A δ x v e eps T f hd hs ht ⟨rfl,hb⟩ hM hT ⟨hr.1,hr.2.1,hr.2.2⟩
  · intro h n m M A δ x v e eps T f hd hs ht hb hM hT hr
    exact h n m M A δ x v e eps T f hd hs ht hb.2 hM hT ⟨hr.bij,hr.ran,hr.sorted⟩

end Sub.S3731s32

import Mathlib
import Audit.A3816
import Audit.A3816s83

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s83

open scoped BigOperators

theorem solution : Audit.A3816.claim_83 ↔ Audit.A3816s83.claim_1 := by
  unfold Audit.A3816.claim_83 Audit.A3816s83.claim_1
  constructor
  · intro h n A
    constructor
    · rintro ⟨k,hk,he⟩
      exact (h n A).mp ⟨k,he⟩
    · intro hn
      obtain ⟨k,hk⟩ := (h n A).mpr hn
      exact ⟨k+1,Nat.succ_pos _,by rw [pow_succ,hk,zero_mul]⟩
  · intro h n A
    constructor
    · rintro ⟨k,hk⟩
      apply (h n A).mp
      exact ⟨k+1,Nat.succ_pos _,by rw [pow_succ,hk,zero_mul]⟩
    · intro hn
      obtain ⟨k,hk,he⟩ := (h n A).mpr hn
      exact ⟨k,he⟩

end Sub.S3816s83

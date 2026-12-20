import Mathlib
import Audit.A3523
import Audit.A3523s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3523s16

open scoped BigOperators

theorem solution : Audit.A3523.claim_16 ↔ Audit.A3523s16.claim_1 := by
  unfold Audit.A3523.claim_16 Audit.A3523s16.claim_1
  constructor
  · intro h K m
    obtain ⟨C,t,hct⟩ := h m K
    exact ⟨C,t,fun n hn => by simpa only [add_comm n K] using hct n hn⟩
  · intro h m K
    obtain ⟨C,t,hct⟩ := h K m
    exact ⟨C,t,fun n hn => by simpa only [add_comm K n] using hct n hn⟩

end Sub.S3523s16

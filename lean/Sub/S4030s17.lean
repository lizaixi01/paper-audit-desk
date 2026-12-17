import Mathlib
import Audit.A4030
import Audit.A4030s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4030s17

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4030.claim_17 ↔ Audit.A4030s17.claim_1 := by
  unfold Audit.A4030.claim_17 Audit.A4030s17.claim_1
  constructor
  · intro first F p q _ _ _ _ hq
    subst q
    exact ⟨fun hp => (first F p).1 hp.1,
      fun hp k b hk hq => (first F p).2 hp k hk hq b⟩
  · intro second F _ _ _ p _
    have h := second F p (Fintype.card F) rfl
    exact ⟨fun hp => h.1 ⟨hp,CharP.char_is_prime F p⟩,
      fun hp k hk hq b => h.2 hp k b hk hq⟩

end Sub.S4030s17

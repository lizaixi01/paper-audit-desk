import Mathlib
import Audit.A2823
import Audit.A2823s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2823s2

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2823.claim_2 ↔ Audit.A2823s2.claim_1 := by
  unfold Audit.A2823.claim_2 Audit.A2823s2.claim_1
  constructor
  · intro first q _ F _ _ _ k m hk hm M N
    exact first F k m hk hm M N
  · intro second F _ _ k m hk hm M N
    obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' F
    exact second (Fintype.card F) ⟨p, n, hp, n.prop, hcard⟩ F rfl k m hk hm M N

end Sub.S2823s2

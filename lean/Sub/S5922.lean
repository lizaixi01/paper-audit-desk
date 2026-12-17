import Mathlib
import Audit.A5820
import Audit.A5820s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5922

theorem solution : Audit.A5820.claim_5 ↔ Audit.A5820s5.claim_1 := by
  have hchoose : ∀ m : ℕ, Nat.choose (m + 1) 2 = m * (m + 1) / 2 := by
    intro m
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  constructor
  · intro h m n N hm hn hnm hN x hx
    exact h m n N hm hn hnm x hx (by rwa [← hchoose m])
  · intro h m n N hm hn hnm x hx hN
    exact h m n N hm hn hnm (by rwa [hchoose m]) x hx

end Sub.S5922

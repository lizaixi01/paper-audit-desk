import Mathlib
import Audit.A5891
import Audit.A5891s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5947

theorem solution : Audit.A5891.claim_15 ↔ Audit.A5891s15.claim_1 := by
  constructor
  · intro h k l s m n _ _ _
    exact h k l s m n
  · intro h k l s m n
    by_cases hn : n = 0
    · subst n
      by_cases hz : (k+l)*s = 0
      · simp [hz]
      · simpa using Nat.one_le_pow ((k+l)*s*m) ((k+l)*s) (Nat.pos_of_ne_zero hz)
    · simpa using h ((k+l)*s) 0 1 m n (Nat.zero_le _) (by decide) (Nat.pos_of_ne_zero hn)

end Sub.S5947

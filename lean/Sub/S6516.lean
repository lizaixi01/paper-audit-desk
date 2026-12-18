import Audit.A1811

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6516

-- Proof of Audit.A1811.claim_1 (finite decidable verification over [3,4,5,6,7,10])

theorem solution : Audit.A1811.claim_1 := by
  rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact (by decide : Audit.A1811.check 3 = true)
  | 1, _ => exact (by decide : Audit.A1811.check 4 = true)
  | 2, _ => exact (by decide : Audit.A1811.check 5 = true)
  | 3, _ => exact (by decide : Audit.A1811.check 6 = true)
  | 4, _ => exact (by decide : Audit.A1811.check 7 = true)
  | 5, _ => exact (by decide : Audit.A1811.check 10 = true)

end Sub.S6516

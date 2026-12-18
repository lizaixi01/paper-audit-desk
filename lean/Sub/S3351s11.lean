import Audit.A3351
import Audit.A3351s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3351s11

theorem floor_q (q m v : ℕ) :
    ⌊(q ^ m : ℚ) / (q ^ (m-v) : ℚ)⌋₊ = q^m / q^(m-v) := by
  rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.floor_div_eq_div]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3351.claim_11 ↔ Audit.A3351s11.claim_1 := by
  unfold Audit.A3351.claim_11 Audit.A3351s11.claim_1
  constructor
  · intro h q m v hq hm hv
    exact ⟨h q m v hq hm hv, congrArg (q * ·) (floor_q q m v).symm⟩
  · intro h q m v hq hm hv
    exact (h q m v hq hm hv).1

end Sub.S3351s11

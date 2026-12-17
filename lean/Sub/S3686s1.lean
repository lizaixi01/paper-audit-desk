import Mathlib
import Audit.A3686
import Audit.A3686s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3686s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3686.claim_1 ↔ Audit.A3686s1.claim_1 := by
  unfold Audit.A3686.claim_1 Audit.A3686s1.claim_1
  constructor
  · intro h d n v
    exact ⟨fun i j a ha => (h d n v).1 a ha i j, fun _ => (h d n v).2⟩
  · intro h d n v
    constructor
    · intro a ha i j
      exact (h d n v).1 i j a ha
    · cases n with
      | zero =>
        rw [Fin.sum_univ_zero, Fin.sum_univ_zero, norm_zero, Nat.cast_zero, zero_mul,
          zero_pow (by exact Nat.succ_ne_zero 1)]
      | succ n => exact (h d (n + 1) v).2 (Nat.succ_pos n)

end Sub.S3686s1

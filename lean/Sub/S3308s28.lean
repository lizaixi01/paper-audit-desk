import Mathlib
import Audit.A3308
import Audit.A3308s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3308s28

open Filter

private theorem add_finite_term (g : ℝ → ℝ) (c : ℝ) :
    Tendsto g atTop atTop ↔ Tendsto (fun t => g t + c) atTop atTop := by
  constructor
  · exact tendsto_atTop_add_const_right atTop c
  · intro h
    have h' := tendsto_atTop_add_const_right atTop (-c) h
    have he : (fun t => (g t + c) + (-c)) = g := funext fun t => by rw [add_assoc, add_neg_cancel, add_zero]
    rw [he] at h'
    exact h'

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3308.claim_28 ↔ Audit.A3308s28.claim_1 := by
  unfold Audit.A3308.claim_28 Audit.A3308s28.claim_1
  constructor
  · intro first m n hm hn a ha i r hr
    letI : NeZero m := ⟨hm.ne'⟩
    letI : NeZero n := ⟨hn.ne'⟩
    exact (add_finite_term (Audit.A3308.printedAsymOne a i r) _).mp (first m n a ha i r hr)
  · intro second m n _ _ a ha i r hr
    exact (add_finite_term (Audit.A3308.printedAsymOne a i r) _).mpr
      (second m n (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n)) a ha i r hr)

end Sub.S3308s28

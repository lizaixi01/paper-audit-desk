import Mathlib
import Audit.A3064
import Audit.A3064s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s13

private lemma y2_cast (n k : ℕ) :
    Audit.A3064.y2 n k 1 = ((Audit.A3064s13.y2 n k 1 : ℚ) : ℂ) := by
  rw [Audit.A3064.y2_eq_sum n k 1 one_ne_zero]
  unfold Audit.A3064s13.y2
  push_cast
  simp only [one_zpow, mul_one]

private lemma rat_eq_iff (a b : ℚ) : a = b ↔ (a : ℂ) = (b : ℂ) :=
  Rat.cast_inj.symm

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3064.claim_13 ↔ Audit.A3064s13.claim_1 := by
  unfold Audit.A3064.claim_13 Audit.A3064s13.claim_1
  simp only [forall_and]
  refine and_congr (forall₂_congr fun n k => ?_) (forall₂_congr fun n k => ?_)
  · rw [y2_cast, rat_eq_iff]
    push_cast
    rfl
  · rw [rat_eq_iff]
    push_cast
    rfl

end Sub.S3064s13

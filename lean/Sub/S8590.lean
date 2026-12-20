import Audit.A5510
import Audit.A5510s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8590

open Audit.A5510 Audit.A5510s23

private theorem peak23 (n : ℕ) : peak52 (eu52 n) = 0 := by
  have e : fp52_levelSet (ex52_u n) 1 = ({0} : Set ℝ) := by
    ext x
    change 1 ≤ ex52_u n x ↔ x = 0
    constructor
    · intro h
      by_cases hx : -(n : ℝ) ≤ x ∧ x ≤ 0
      · rw [ex52_u_of_mem hx.1 hx.2] at h
        exact le_antisymm hx.2 (Real.one_le_exp_iff.mp h)
      · rw [ex52_u_of_not_mem hx] at h
        exact absurd h (not_le.mpr zero_lt_one)
    · rintro rfl
      exact (ex52_u_zero n).symm.le
  change sInf (fp52_levelSet (ex52_u n) 1) = 0
  rw [e,csInf_singleton]

private theorem val23 (n : ℕ) (x : ℝ) : (val52 (eu52 n) x).val = uExp n x := by
  change ex52_u n x = uExp n x
  unfold uExp
  split
  · next h => exact ex52_u_of_mem h.1 h.2
  · next h => exact ex52_u_of_not_mem h

private theorem left23 (n : ℕ) (x : ℝ) :
    (fzbi_uLeft (val52 (eu52 n)) 0 x).val = leftExp n x := by
  unfold fzbi_uLeft leftExp
  split
  · exact val23 n x
  · rw [exr_unit_top_eq_one,exr_one_val]

private theorem right23 (n : ℕ) (x : ℝ) :
    (fzbi_uRight (val52 (eu52 n)) 0 x).val = rightExp n x := by
  unfold fzbi_uRight rightExp
  by_cases h : x < 0
  · rw [ite_eq_right (not_le.mpr h),ite_eq_left h,exr_unit_top_eq_one,exr_one_val]
  · rw [ite_eq_left (not_lt.mp h),ite_eq_right h,val23]

private theorem p23 (m k : ℕ) :
    (P52 lukRes52 (eu52 m) (eu52 k)).val = orderExp m k := by
  unfold P52
  rw [peak23,peak23,fzbi_P,coeInf52]
  unfold orderExp
  apply iInf_congr
  intro x
  rw [← left23,← left23,← right23,← right23]
  rfl

private theorem s23 (m k : ℕ) :
    (S52 lukRes52 (eu52 m) (eu52 k)).val = similarityExp m k := by
  unfold similarityExp
  rw [← p23,← p23]
  rfl

theorem solution : Audit.A5510.claim_23 ↔ Audit.A5510s23.claim_1 := by
  unfold Audit.A5510.claim_23 Audit.A5510s23.claim_1
  simp only [s23]

end Sub.S8590

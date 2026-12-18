import Mathlib
import Audit.A2883
import Audit.A2883s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2883s3

private theorem bin_agrees (n k : ℤ) : Audit.A2883.intBin n k = Audit.A2883s3.binomZ n k := by
  unfold Audit.A2883.intBin Audit.A2883s3.binomZ
  by_cases hk : k < 0
  · rw [ite_eq_left hk,ite_eq_left hk]
  · rw [ite_eq_right hk,ite_eq_right hk]
    have hpos : (k.toNat.factorial : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp := Ring.descPochhammer_eq_factorial_smul_choose n k.toNat
    rw [← Polynomial.eval_eq_smeval, descPochhammer_eval_eq_prod_range, nsmul_eq_mul] at hp
    rw [hp,Int.mul_ediv_cancel_left _ hpos]

private theorem alt_agrees (i : ℤ) (hi : 0 ≤ i) : Audit.A2883.alt i = (-1 : ℤ) ^ i.toNat := by
  unfold Audit.A2883.alt
  have he : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
  calc
    _ = ((i.toNat : ℤ).negOnePow : ℤ) := congrArg (fun x : ℤ => (x.negOnePow : ℤ)) he.symm
    _ = _ := Int.coe_negOnePow_natCast _

private theorem block_agrees (k : ℤ) (i j : ℕ) :
    Audit.A2883.blockF k i j = Audit.A2883s3.FkMat k i j := by
  unfold Audit.A2883.blockF Audit.A2883.toe Audit.A2883s3.FkMat
  by_cases hk : 0 < k
  · rw [ite_eq_left hk,ite_eq_left hk,bin_agrees]
  · rw [ite_eq_right hk,ite_eq_right hk]
    by_cases hj : i < j
    · have hgt : 0 < (j : ℤ) - i := sub_pos.mpr (Int.ofNat_lt.mpr hj)
      rw [ite_eq_left hgt,ite_eq_left hj,alt_agrees _ hgt.le,bin_agrees]
      have hNat : ((j : ℤ) - (i : ℤ)).toNat = j - i := by
        rw [← Int.ofNat_sub hj.le,Int.toNat_natCast]
      rw [hNat,add_sub_assoc]
    · have hngt : ¬ 0 < (j : ℤ) - i := fun hz => hj (Int.ofNat_lt.mp (sub_pos.mp hz))
      have hpos : 0 ≤ (i : ℤ) - j - k := sub_nonneg.mpr ((le_of_not_gt hk).trans
        (sub_nonneg.mpr (Int.ofNat_le.mpr (le_of_not_gt hj))))
      rw [ite_eq_right hngt,ite_eq_right hj,neg_sub,alt_agrees _ hpos,bin_agrees]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2883.claim_3 ↔ Audit.A2883s3.claim_1 := by
  constructor
  · intro h k i j
    have h' := h k i j
    rw [block_agrees,block_agrees,block_agrees] at h'
    exact h'
  · intro h k i j
    rw [block_agrees,block_agrees,block_agrees]
    exact h k i j

end Sub.S2883s3

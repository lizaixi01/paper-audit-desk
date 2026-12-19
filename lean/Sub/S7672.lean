import Mathlib
import Audit.A3323

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7672

open Audit.A3323

-- The exceptional initial index m=1 requires a sum evaluation.  The
-- coefficient (2j-1)! / ((j-1)!(j+1)!) is half a Catalan number.
noncomputable def seriesPart (k : ℕ) : ℝ := (catalan k:ℝ) * (3/16:ℝ)^k

theorem part_le (k : ℕ) : seriesPart k ≤ (3/4:ℝ)^k := by
  have c : catalan k ≤ 4^k := by
    have h := succ_mul_catalan_eq_centralBinom k
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < k+1)).trans (h.le.trans (Nat.centralBinom_le_four_pow k))
  unfold seriesPart
  calc
    _ ≤ (4:ℝ)^k * (3/16)^k := mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

theorem part_summable : Summable seriesPart :=
  Summable.of_nonneg_of_le (fun k => by unfold seriesPart; positivity) part_le
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem series_value : ∑' k, seriesPart k = 4/3 := by
  have conv (k : ℕ) :
      seriesPart (k+1) = (3/16:ℝ) * ∑ j ∈ Finset.range (k+1), seriesPart j * seriesPart (k-j) := by
    unfold seriesPart
    rw [catalan_succ, Nat.cast_sum, Fin.sum_univ_eq_sum_range
      (fun j => ((catalan j * catalan (k-j) : ℕ) : ℝ)), Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [Nat.cast_mul]
    have eq : (3/16:ℝ)^j * (3/16)^(k-j) = (3/16)^k := by
      rw [← pow_add,Nat.add_sub_of_le le]
    rw [pow_succ,← eq]
    ring
  have value : (∑' k, seriesPart k) = 1 + (3/16)*(∑' k, seriesPart k)*(∑' k, seriesPart k) := by
    conv_lhs => rw [part_summable.tsum_eq_zero_add]
    rw [mul_assoc,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm part_summable.norm part_summable.norm,
      ← tsum_mul_left]
    congr 1
    · simp [seriesPart]
    exact tsum_congr conv
  have strict : (∑' k, seriesPart k) < 4 := by
    have h := Summable.tsum_lt_tsum_of_nonneg
      (f:=seriesPart) (g:=fun k : ℕ => (3/4:ℝ)^k)
      (fun k => by unfold seriesPart; positivity) part_le
      (show seriesPart 1 < (3/4:ℝ)^1 by norm_num [seriesPart])
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    rwa [geom_tsum_four] at h
  have z : ((∑' k, seriesPart k)-4)*((∑' k, seriesPart k)-4/3)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr strict.ne))

theorem cat_ratio (m : ℕ) (hm : 1 ≤ m) :
    (Nat.factorial (2*m-1):ℝ) / ((Nat.factorial (m-1):ℝ)*(Nat.factorial (m+1):ℝ)) =
      (catalan m:ℝ)/2 := by
  have eq : (m+1)*catalan m * Nat.factorial m * Nat.factorial m = Nat.factorial (2*m) := by
    rw [succ_mul_catalan_eq_centralBinom]
    simpa [Nat.centralBinom,show 2*m-m=m by omega] using
      (Nat.choose_mul_factorial_mul_factorial (show m ≤ 2*m by omega))
  have f (k : ℕ) (hk : 1 ≤ k) : Nat.factorial k = k * Nat.factorial (k-1) := by
    simpa [Nat.sub_add_cancel hk] using Nat.factorial_succ (k-1)
  rw [f m hm, f (2*m) (by omega)] at eq
  have h : ((m:ℝ)+1)*(catalan m:ℝ)*(m*(Nat.factorial (m-1):ℝ))*(m*(Nat.factorial (m-1):ℝ)) =
      2*m*(Nat.factorial (2*m-1):ℝ) := by exact_mod_cast eq
  have pos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one, f m hm,Nat.cast_mul]
  field_simp
  apply mul_left_cancel₀ pos.ne'
  linarith

theorem shift_seriesPart (m k : ℕ) (hm : 1 ≤ m) :
    seriesPart (k+m) = (2 * (3/16:ℝ)^m) * bTerm m k := by
  rw [seriesPart, bTerm,cat_ratio (m+k) (by omega), Nat.add_comm k m,pow_add]
  ring

theorem bTerm_summable (m : ℕ) (hm : 1 ≤ m) : Summable (bTerm m) := by
  have h := ((summable_nat_add_iff m).mpr part_summable).mul_left ((2 * (3/16:ℝ)^m)⁻¹)
  refine h.congr ?_
  intro k
  rw [shift_seriesPart m k hm,inv_mul_cancel_left₀ (by positivity)]

theorem bTerm_first : (∑' k, bTerm 1 k) = 8/9 := by
  have e := part_summable.tsum_eq_zero_add
  rw [series_value, show seriesPart 0 = 1 by simp [seriesPart]] at e
  simp_rw [shift_seriesPart 1 _ le_rfl,tsum_mul_left] at e
  linarith

theorem bseq_positive_index (m : ℕ) (hm : 1 ≤ m) :
    bseq m = (3 * (-1:ℝ)^m / 2^(2*m+1)) * ∑' k, bTerm m k := by
  rw [bseq, if_neg (show m ≠ 0 by omega)]
  split_ifs with h
  · subst m
    rw [bTerm_first]
    norm_num
  rfl

theorem bTerm_split (m : ℕ) (hm : 1 ≤ m) :
    (∑' k, bTerm m k) = bTerm m 0 + (3/16:ℝ) * ∑' k, bTerm (m+1) k := by
  rw [(bTerm_summable m hm).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  rw [bTerm,bTerm,show m+(k+1)=m+1+k by omega,pow_succ]
  ring

theorem prove_claim_9 : Audit.A3323.claim_9 := by
  intro m hm
  rw [bseq_positive_index _ (by omega), bseq_positive_index m hm,bTerm_split m hm]
  rw [show 2*(m+1)+1=2*m+1+2 by omega,pow_add (2:ℝ),pow_succ (-1:ℝ)]
  unfold recurB
  rw [bTerm]
  simp only [Nat.add_zero,pow_zero,mul_one]
  rw [show 2*m+1=2*m-1+2 by omega,pow_add (2:ℝ)]
  ring

end Sub.S7672

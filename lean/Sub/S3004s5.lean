import Mathlib
import Audit.A3004
import Audit.A3004s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3004s5

open Audit.A3004 Audit.A3004s5 Finset

private theorem invScale (n : ℕ) :
    ((((1 - (RatFunc.X : RatFunc ℚ)) ^ n : RatFunc ℚ) : LaurentSeries ℚ))⁻¹ =
      ((PowerSeries.invOneSubPow ℚ n).val : LaurentSeries ℚ) := by
  apply inv_eq_of_mul_eq_one_left
  have h : (((1 - (RatFunc.X : RatFunc ℚ)) ^ n : RatFunc ℚ) : LaurentSeries ℚ) =
      ((PowerSeries.invOneSubPow ℚ n).inv : LaurentSeries ℚ) := by
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    simp [RatFunc.coe_X,PowerSeries.coe_X]
  rw [h,← PowerSeries.coe_mul,Units.val_inv,PowerSeries.coe_one]

private theorem shift (n : ℕ) (z : RatFunc ℚ) : ctUni (z / RatFunc.X ^ n) =
    (z : LaurentSeries ℚ).coeff n := by
  unfold ctUni
  rw [div_eq_mul_inv,mul_comm,map_mul,map_inv₀,map_pow,RatFunc.coe_X,HahnSeries.single_pow,
    HahnSeries.inv_single,HahnSeries.coeff_single_mul]
  simp

private theorem pm (a : ℕ) : (-1 : ℚ)^a * (-1 : ℚ)^a = 1 := by
  rw [← mul_pow]
  norm_num

private theorem xz (b : ℤ) : (((RatFunc.X : RatFunc ℚ)^b : RatFunc ℚ) : LaurentSeries ℚ) =
    HahnSeries.single b (1 : ℚ) := by
  rw [map_zpow₀,RatFunc.coe_X]
  cases b with
  | ofNat m => simp [HahnSeries.single_pow]
  | negSucc m => simp [zpow_negSucc,HahnSeries.single_pow,HahnSeries.inv_single,show (-1 : ℤ) + -(m:ℤ) = Int.negSucc m by omega]

private theorem coNeg (a : ℕ) (j : ℤ) :
    (((PowerSeries.invOneSubPow ℚ (a+1)).val : LaurentSeries ℚ)).coeff j =
      gbinom (-(a:ℤ)-1) j * (-1)^j.toNat := by
  by_cases hj : j < 0
  · rw [HahnSeries.ofPowerSeries_apply]
    have z : j ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℤ) := by
      rintro ⟨k,h⟩
      simp only [Nat.castOrderEmbedding_apply] at h
      omega
    rw [HahnSeries.embDomain_of_notMem_range z]
    simp [gbinom,hj]
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = (n:ℤ) := ⟨j.toNat,(Int.toNat_of_nonneg (by omega)).symm⟩
    rw [LaurentSeries.coeff_coe_powerSeries,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mk]
    have hz : ¬ (0 : ℤ) ≤ -(a:ℤ)-1 := by omega
    rw [gbinom, if_neg hj, if_neg hz, Int.toNat_natCast,
      show (-(-(a:ℤ)-1)+n-1).toNat = a+n by omega, Nat.choose_symm_of_eq_add (n:=a+n) (a:=a) (b:=n) rfl]
    calc
      _ = 1 * (((a+n).choose n : ℕ) : ℚ) := by rw [one_mul]
      _ = _ := by rw [mul_right_comm,pm n]

private theorem leftPow (a : ℕ) (b : ℤ) :
    ctUni ((RatFunc.X : RatFunc ℚ)^b / ((1-RatFunc.X)^(a+1)*RatFunc.X^a)) =
      gbinom (-(a:ℤ)-1) (a-b) * (-1)^((a:ℤ)-b).toNat := by
  rw [div_mul_eq_div_div,shift,div_eq_mul_inv,map_mul,xz,map_inv₀,invScale,
    HahnSeries.coeff_single_mul,one_mul,coNeg]

private theorem rightPow (a : ℕ) (b : ℤ) (hb : b ≤ 2*(a:ℤ)) :
    ctUni ((1 - (RatFunc.X : RatFunc ℚ))^b / ((1-RatFunc.X)^(a+1)*RatFunc.X^a)) =
      (-1)^a * gbinom (b-a-1) a := by
  let y : RatFunc ℚ := 1 - RatFunc.X
  have hy : y ≠ 0 := by
    intro e
    have he := congrArg (fun z : RatFunc ℚ => (z : LaurentSeries ℚ).coeff 0) e
    simp [y,RatFunc.coe_X,HahnSeries.coeff_single] at he
  rw [div_mul_eq_div_div,shift]
  change ((↑(y^b / y^(a+1)) : LaurentSeries ℚ)).coeff _ = _
  rw [← zpow_natCast y (a+1),← zpow_sub₀ hy,Nat.cast_add,Nat.cast_one,← sub_sub]
  by_cases h : 0 ≤ b-(a:ℤ)-1
  · obtain ⟨m,hm⟩ : ∃ m : ℕ, b-a-1 = (m:ℤ) := ⟨_,(Int.toNat_of_nonneg h).symm⟩
    have small : m < a := by omega
    have hp : ((y ^ m : RatFunc ℚ) : LaurentSeries ℚ) =
        ((((1 - Polynomial.X : Polynomial ℚ)^m : Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) := by
      simp [y,RatFunc.coe_X,PowerSeries.coe_X]
    rw [hm,zpow_natCast,hp,LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt]
    · simp [gbinom,Nat.choose_eq_zero_of_lt small]
    · have deg : (1 - Polynomial.X : Polynomial ℚ).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le 1 _).trans (by simp)
      exact lt_of_le_of_lt (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left m deg))
        (by simpa using small)
  · obtain ⟨m,hm⟩ : ∃ m : ℕ, b-a-1 = - (m:ℤ)-1 := ⟨((a:ℤ)-b).toNat,by omega⟩
    rw [hm,show -(m:ℤ)-1 = -((m+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,
      map_inv₀,invScale,coNeg,Int.toNat_natCast,mul_comm]
    simp [sub_eq_add_neg,add_comm]

private theorem combine (a : ℕ) (p : LaurentPolynomial ℚ) (t : RatFunc ℚ) :
    ctUni (laurentEvalRatFunc p t / ((1-RatFunc.X)^(a+1)*RatFunc.X^a)) =
      ∑ b ∈ p.coeff.support, p.coeff b * ctUni (t^b / ((1-RatFunc.X)^(a+1)*RatFunc.X^a)) := by
  have push (c : ℚ) : ((RatFunc.C c : RatFunc ℚ) : LaurentSeries ℚ) = HahnSeries.C c := by
    rw [← RatFunc.algebraMap_C]
    change (((Polynomial.C c : Polynomial ℚ) : RatFunc ℚ) : LaurentSeries ℚ) = _
    rw [← RatFunc.coe_coe,Polynomial.coe_C,PowerSeries.coe_C]
  unfold ctUni laurentEvalRatFunc
  rw [Finsupp.sum,sum_div,map_sum,HahnSeries.coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_div_assoc,map_mul,push,HahnSeries.C_mul_eq_smul,HahnSeries.coeff_smul,smul_eq_mul]

private theorem bridge (a : ℕ) (p : LaurentPolynomial ℚ) (hp : ∀ b ∈ p.coeff.support, b ≤ 2*(a:ℤ)) :
    (ctUni (laurentEvalRatFunc p RatFunc.X / ((1-RatFunc.X)^(a+1)*RatFunc.X^a)) =
      ctUni (laurentEvalRatFunc p (1-RatFunc.X) / ((1-RatFunc.X)^(a+1)*RatFunc.X^a))) ↔
    ctLeft a p.coeff = ctRight a p.coeff := by
  have r : ctUni (laurentEvalRatFunc p (1-RatFunc.X) / ((1-RatFunc.X)^(a+1)*RatFunc.X^a)) =
      ctRight a p.coeff := by
    rw [combine,ctRight,Int.toNat_natCast,mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    rw [rightPow a i (hp i hi)]
    ring
  rw [r,combine]
  simp only [leftPow,ctLeft]

theorem solution : Audit.A3004.claim_5 ↔ Audit.A3004s5.claim_1 := by
  constructor
  · intro h a p hp
    let f : LaurentPolynomial ℚ := AddMonoidAlgebra.ofCoeff p
    exact (bridge a f hp).mp (h a f hp)
  · intro h a p hp
    exact (bridge a p hp).mpr (h a p.coeff hp)

end Sub.S3004s5

import Mathlib
import Audit.A3345
import Audit.A3345s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3345s2

open Audit.A3345 Audit.A3345s2 Finset

private noncomputable def rmap := (IsFractionRing.lift (K := RatFunc ℚ) (g := algebraMap (Polynomial ℚ) (LaurentSeries ℚ))
    (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (LaurentSeries ℚ)))
private noncomputable def pmap := algebraMap (PowerSeries ℚ) (LaurentSeries ℚ)

private theorem Xeq : pmap q_series = rmap jacQ := by
  unfold jacQ rmap
  rw [← RatFunc.algebraMap_X,IsFractionRing.lift_algebraMap]
  exact congrArg pmap (Polynomial.coe_X (R := ℚ)).symm

private theorem pinj : Function.Injective pmap :=
  IsFractionRing.injective (PowerSeries ℚ) (LaurentSeries ℚ)

private theorem invOK (a : PowerSeries ℚ) (u : IsUnit a) :
    pmap (Ring.inverse a) = (pmap a)⁻¹ := by
  have h := congrArg pmap (Ring.inverse_mul_cancel a u)
  rw [map_mul,map_one] at h
  exact eq_inv_of_mul_eq_one_left h

private theorem unitPlus (k : ℕ) : IsUnit (1 + q_series ^ k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [map_add,map_one,map_pow]
  cases k <;> norm_num [q_series,isUnit_iff_ne_zero]

private theorem unitMinus (k : ℕ) : IsUnit (1 - q_series ^ (k+1)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [q_series]

private theorem Hrange (n : ℕ) :
    H_series n = ∏ j ∈ range n,
      (1 + q_series ^ (j+1)) * Ring.inverse (1 - q_series ^ (j+1)) := by
  have v : Icc 1 n = Ico 1 (n+1) := by ext; simp
  unfold H_series
  rw [v,prod_Ico_eq_prod_range]
  simp [Nat.add_comm 1]

private theorem unitH (n : ℕ) : IsUnit (H_series n) := by
  rw [Hrange]
  induction n with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ]
    exact ih.mul ((unitPlus _).mul ⟨⟨_,_,Ring.inverse_mul_cancel _ (unitMinus j),
      Ring.mul_inverse_cancel _ (unitMinus j)⟩,rfl⟩)

private theorem sameH (n : ℕ) : pmap (H_series n) = rmap (jacH n) := by
  rw [Hrange,jacH,map_prod,map_prod]
  apply prod_congr rfl
  intro i _
  rw [map_mul,invOK _ (unitMinus i),map_add,map_sub,map_one,map_pow,Xeq,
      map_div₀,map_add,map_sub,map_one,map_pow,div_eq_mul_inv]

private theorem sameTerm (n k : ℕ) :
    pmap (2 * (-(q_series ^ (n+1))) ^ k * Ring.inverse (1+q_series ^ k) *
      H_series k * Ring.inverse (H_series n)) = rmap (jacF₂ n k) := by
  simp only [jacF₂,map_mul,map_div₀,map_inv₀,map_neg,map_pow,map_add,map_one,map_ofNat,
    invOK _ (unitPlus k),invOK _ (unitH n),sameH,Xeq,div_eq_mul_inv]
  ring

private theorem theta (n : ℕ) :
    (∑ k ∈ Icc (-(n : ℤ)) n, (-q_series) ^ (k.natAbs ^ 2)) =
      1 + ∑ k ∈ range n, 2 * (-q_series) ^ ((k+1)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have v : Icc (-((n+1 : ℕ) : ℤ)) ((n+1 : ℕ) : ℤ) =
        insert (-((n+1 : ℕ) : ℤ)) (insert ((n+1 : ℕ) : ℤ) (Icc (-(n : ℤ)) n)) := by
      ext; simp <;> omega
    rw [v,sum_insert (by simp <;> omega),sum_insert (by simp <;> omega),ih,sum_range_succ]
    rw [Int.natAbs_neg,Int.natAbs_natCast]
    ring

theorem solution : Audit.A3345.claim_2 ↔ Audit.A3345s2.claim_1 := by
  unfold Audit.A3345.claim_2 Audit.A3345s2.claim_1
  apply forall_congr'
  intro n
  have v : Icc 0 n = range (n+1) := by ext; simp
  rw [v,theta,← rmap.injective.eq_iff,← pinj.eq_iff,map_sum,map_sum]
  simp only [sameTerm]
  simp only [jacTheta,map_add,map_one,map_sum,map_mul,map_ofNat,map_pow,map_neg,Xeq]

end Sub.S3345s2

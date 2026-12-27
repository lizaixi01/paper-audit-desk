import Mathlib
import Audit.A8019

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10303

open Audit.A8019
open Finset Filter PowerSeries
variable {q n i j d k : ℕ}
theorem gfibSmall (h : n+1 ≤ k) (hk : 1 ≤ k) : gfib k n = if n+1=k then 1 else 0 := by
  rw [gfib]
  split_ifs <;> omega

theorem gfibStep (hk : 1 ≤ k) (h : k ≤ n) :
    gfib k n = ∑ i ∈ range k, gfib k (n-(i+1)) := by
  rw [gfib,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem gfibInit (hk : 1 ≤ k) : gfib k k = 1 := by
  rw [gfibStep hk le_rfl,sum_eq_single_of_mem 0 (mem_range.mpr hk)]
  · rw [gfibSmall (by omega) hk,ite_eq_left (by omega)]
  intro i hi ne
  have := mem_range.mp hi
  rw [gfibSmall (by omega) hk,ite_eq_right (by omega)]

theorem gfibShift (hk : 1 ≤ k) (m : ℕ) :
    gfib k (m+k+1)+gfib k m = 2*gfib k (m+k) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have prev := gfibStep hk (show r+1 ≤ m+(r+1) by omega)
  rw [sum_range_succ] at prev
  rw [gfibStep hk (by omega),sum_range_succ']
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.add_sub_add_right] at prev ⊢
  omega

theorem gfibGrow (hk : 1 ≤ k) (m : ℕ) :
    gfib k (m+k) ≤ gfib k (m+1+k) := by
  rw [add_right_comm,gfibStep hk (by omega : k ≤ m+k+1)]
  simpa using single_le_sum (f:=fun i => gfib k (m+k+1-(i+1))) (s:=range k)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (show 0 < k from hk))

theorem gfibTwice (hk : 2 ≤ k) (m : ℕ) :
    2*gfib k (m+k) ≤ gfib k (m+k+k) := by
  have mono : Monotone (fun j => gfib k (j+k)) :=
    monotone_nat_of_le_succ (gfibGrow (by omega))
  apply le_trans _ (mono (show m+2 ≤ m+k by omega))
  change _ ≤ gfib k (m+2+k)
  rw [add_right_comm,gfibStep (by omega) (by omega : k ≤ m+k+2)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => Nat.zero_le _))
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_sub_cancel]
  have h := gfibGrow (show 1 ≤ k by omega) m
  rw [add_right_comm m 1] at h
  rw [show m+k+2-1=m+k+1 by omega]
  omega

theorem denUnit (k : ℕ) : IsUnit (1-2*X+X^(k+1) : ZSeries) := by
  rw [isUnit_iff_constantCoeff]
  simp

theorem countFib (hq : 1 ≤ q) :
    countSeries (decreasing q) = PowerSeries.mk (fun n => (gfib (q+1) (n+(q+1)):ℤ)) := by
  apply (denUnit (q+1)).mul_left_cancel
  change (1-2*X+X^(q+2))*countSeries (decreasing q) = _
  rw [show (1-2*X+X^(q+2))*countSeries (decreasing q) = 1-X^(q+1) from prove_claim_8 q hq]
  let k := q+1
  have hk : 1 ≤ k := by omega
  let F : ZSeries := PowerSeries.mk fun n => (gfib k (n+k):ℤ)
  change 1-X^k = (1-2*X+X^(k+1))*F
  rw [add_mul,sub_mul,one_mul,mul_assoc,two_mul]
  have eq (i : ℕ) : coeff i F = (gfib k (i+k):ℤ) := coeff_mk _ _
  ext m
  simp only [map_add,map_sub,coeff_one,coeff_X_pow,coeff_X_pow_mul',eq,
    show X*F = X^1*F by rw [pow_one]]
  cases m with
  | zero => simp [show 0≠k by omega,gfibInit hk]
  | succ n =>
    have shift := gfibShift hk n
    rw [show n.succ+k=n+k+1 by omega]
    by_cases fit : k ≤ n
    · simp only [Nat.succ_ne_zero,ite_false,ite_eq_right (show n.succ ≠ k by omega),
        ite_eq_left (show 1 ≤ n.succ by omega),Nat.succ_sub_one,
        ite_eq_left (show k+1 ≤ n.succ by omega),show n.succ-(k+1)+k=n by omega]
      omega
    have small := gfibSmall (show n+1 ≤ k by omega) hk
    rw [ite_eq_right (show ¬ k+1 ≤ n.succ by omega),ite_eq_left (show 1 ≤ n.succ by omega),
      Nat.succ_sub_one]
    rw [ite_eq_right (show n.succ ≠ 0 by omega)]
    by_cases e : n+1=k <;> simp [e] at small ⊢ <;> omega

theorem fibCard (hq : 1 ≤ q) (n : ℕ) :
    number (decreasing q) n = gfib (q+1) (n+q+1) := by
  have e := congrArg (coeff n) (countFib hq)
  rw [countSeries,coeff_mk,coeff_mk] at e
  rw [add_assoc]
  exact_mod_cast e

-- The marked numerators differ by precisely X^(q+1) after differentiating.
noncomputable def excess (q : ℕ) := popGen (decreasing q) true - popGen (avoid q) true

theorem gapSeries (hq : 1 ≤ q) :
    (1-2*X+X^(q+2))*excess q = X^(q+1) := by
  have eq := congrArg jet (binaryF (marked true false) (marked true true) q)
  simp only [map_sub,map_add,map_mul,map_pow,map_one,jetSeries,jetX,jetC] at eq
  have s := congrArg TrivSqZeroExt.snd eq
  simp [marked,fp,sp,TrivSqZeroExt.snd_pow,TrivSqZeroExt.fst_pow,smul_eq_mul,nsmul_eq_mul] at s
  have num : countSeries (decreasing q) = countSeries (avoid q) := by
    ext i
    simp [countSeries,sameSize hq]
  have d := popEq hq true
  rw [num] at d
  simp only [ite_true] at d
  unfold excess
  linear_combination d - s

theorem gapRecurrence (hq : 1 ≤ q) (n : ℕ) :
    coeff n (excess q) =
      if q+1 ≤ n then coeff (n-(q+1)) (excess q) + (gfib (q+1) (n-(q+1)+(q+1)):ℤ)
                 else 0 := by
  have eq : excess q = X^(q+1)*(excess q+countSeries (decreasing q)) := by
    apply (denUnit (q+1)).mul_left_cancel
    have cnt : (1-2*X+X^(q+2))*countSeries (decreasing q) = 1-X^(q+1) := prove_claim_8 q hq
    linear_combination (1-X^(q+1))*gapSeries hq - X^(q+1)*cnt
  have t := congrArg (coeff n) eq
  rwa [coeff_X_pow_mul',map_add,countFib hq,coeff_mk] at t

theorem gapBound (hq : 1 ≤ q) (n) :
    0 ≤ coeff n (excess q) ∧ coeff n (excess q) ≤ (gfib (q+1) (n+q+1):ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [gapRecurrence hq]
    split_ifs with h
    · have k := n-(q+1)
      obtain ⟨lo,up⟩ := ih (n-(q+1)) (by omega)
      rw [add_assoc] at up
      have twice := gfibTwice (show 2 ≤ q+1 by omega) (n-(q+1))
      rw [show n-(q+1)+(q+1)+(q+1)=n+q+1 by omega] at twice
      omega
    omega

theorem excessCo (q n : ℕ) : coeff n (excess q) =
    (popularity (decreasing q) true n : ℤ) - popularity (avoid q) true n := by
  simp [excess,popGen]

theorem fibPositive (hq : 1 ≤ q) (n : ℕ) : 0 < gfib (q+1) (n+q+1) := by
  rw [← fibCard hq, number]
  exact card_pos.mpr ⟨ones n,(memberIff _ _ _).mpr
    ⟨onesLen n,by unfold decreasing;rw [show (ones n).reverse = ones n by simp [ones]];exact okOnes _ _⟩⟩

theorem prove_claim_11 : Audit.A8019.claim_11 := by
  intro q hq
  apply squeeze_zero' _ _ tendsto_one_div_atTop_nhds_zero_nat
  · filter_upwards with n
    have lo := (gapBound hq n).1
    rw [excessCo] at lo
    exact div_nonneg (by exact_mod_cast lo) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have up := (gapBound hq n).2
  rw [excessCo] at up
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have r : 0 < (gfib (q+1) (n+q+1):ℝ) := by exact_mod_cast fibPositive hq n
  have l : (popularity (decreasing q) true n:ℝ) - popularity (avoid q) true n ≤
      (gfib (q+1) (n+q+1):ℝ) := by exact_mod_cast up
  rw [div_le_div_iff₀ (by positivity) p,one_mul,mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_right l p.le

end Sub.S10303

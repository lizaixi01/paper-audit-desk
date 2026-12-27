import Mathlib
import Audit.A2567
import Audit.A2567s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2567s8

open Audit.A2567s8
open Audit.A2567

theorem seq_succ (a d k : ℕ) :
    arithSeq a d (k + 1) = a :: arithSeq (a+d) d k := by
  unfold arithSeq
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [zero_mul, add_zero, Function.comp_def, Nat.succ_mul]
  congr 1
  apply List.map_congr_left
  intro i hi
  omega

theorem reps (a d k n : ℕ) (ha : 0 < a) :
    repCount2204 (arithSeq a d k) n ≠ 0 ↔
      ∃ c : Fin k → ℕ, ∑ j : Fin k, c j * (a + j.val * d) = n := by
  induction k generalizing a n with
  | zero =>
    simp only [arithSeq, List.range_zero, List.map_nil, repCount2204, Finset.univ_eq_empty,
      Finset.sum_empty]
    by_cases h : n = 0
    · exact iff_of_true (by simp [h]) ⟨fun _ => 0,h.symm⟩
    · simp [h,Ne.symm h]
  | succ k ih =>
    rw [seq_succ, repCount2204, if_neg (Nat.ne_of_gt ha)]
    rw [Ne, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    push Not
    have rel (j : Fin k) : a + j.succ.val * d = a + d + j.val * d := by
      rw [Fin.val_succ, Nat.succ_mul]
      omega
    constructor
    · rintro ⟨x,hx,h⟩
      have hx' := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
      have le := (Nat.le_div_iff_mul_le ha).mp hx'
      obtain ⟨c,hc⟩ := (ih (a+d) (n-a*x) (by omega)).mp h
      refine ⟨Fin.cons x c,?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, zero_mul, add_zero, rel, hc]
      rw [Nat.mul_comm a x]
      omega
    · rintro ⟨c,hc⟩
      rw [Fin.sum_univ_succ] at hc
      simp only [Fin.val_zero,zero_mul,add_zero,rel] at hc
      refine ⟨c 0,Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha).mpr ?_)),?_⟩
      · omega
      · apply (ih (a+d) _ (by omega)).mpr
        refine ⟨fun j => c j.succ,?_⟩
        rw [Nat.mul_comm a (c 0), ← hc, Nat.add_sub_cancel_left]

theorem euler_cast (n m : ℕ) :
    (eulerian n m : ℂ) =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (Nat.choose (n + 1) j : ℂ) *
        ((m - j + 1 : ℕ) : ℂ) ^ n := by
  unfold eulerian
  push_cast
  rfl


theorem weight_eq (a d k μ : ℕ) (z : ℂ) (ha : 0 < a) :
    sylvWeightedPowerSum (arithSeq a d k) z μ = sWeighted z μ a d k := by
  have hh : Audit.A2567.nrSet (arithSeq a d k) = Audit.A2567s8.nrSet a d k := by
    ext n
    simp only [Audit.A2567.nrSet,Audit.A2567s8.nrSet,Set.mem_setOf_eq,← reps a d k n ha,not_not]
  unfold sylvWeightedPowerSum sWeighted
  rw [hh]

noncomputable def finiteDiff (n k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k+1), (-1:ℂ)^i * (k.choose i:ℂ) * ((k-i:ℕ):ℂ)^n

theorem diff_succ (n k : ℕ) :
    finiteDiff (n+1) (k+1) =
      ((k:ℂ)+1) * finiteDiff n (k+1) + ((k:ℂ)+1) * finiteDiff n k := by
  rw [← sub_eq_iff_eq_add']
  unfold finiteDiff
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,Nat.cast_add]
  have h0 : (1:ℂ) * 1 * ((k:ℂ)+1) ^ (n+1) - ((k:ℂ)+1) * (1 * 1 * ((k:ℂ)+1)^n) = 0 := by ring
  rw [h0,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h : ((k:ℂ)+1) * (k.choose i:ℂ) = ((k+1).choose (i+1):ℂ) * ((i:ℂ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k i
  rw [Nat.add_sub_add_right, Nat.cast_sub hi',pow_succ (-1:ℂ) i,
      pow_succ ((k:ℂ) - (i:ℂ)) n]
  linear_combination -((-1:ℂ)^i * ((k:ℂ)-(i:ℂ))^n) * h

theorem diff_stirling (n k : ℕ) :
    finiteDiff n k = (Nat.stirlingSecond n k:ℂ) * (k.factorial:ℂ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [finiteDiff]
    | succ k =>
      have hi := congrArg (Int.cast (R := ℂ)) (Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero k))
      push_cast at hi
      simpa only [finiteDiff, pow_zero, mul_one, Nat.stirlingSecond_zero_succ, Nat.cast_zero, zero_mul] using hi
  | succ n ih =>
    cases k with
    | zero => simp [finiteDiff]
    | succ k =>
      rw [diff_succ,ih,ih,Nat.stirlingSecond_succ_succ,Nat.factorial_succ]
      push_cast
      ring

theorem sts_stirling (n k : ℕ) : stsFun n k = (Nat.stirlingSecond n k:ℂ) := by
  change finiteDiff n k / (k.factorial:ℂ) = _
  rw [diff_stirling]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero k)

theorem dj_proof (lam : ℂ) (d j ell : ℕ) : djFun lam d j ell = djDeriv lam d j ell := by
  have h : (j:ℂ)^ell =
      ∑ i ∈ Finset.range (ell + 1), (Nat.stirlingSecond ell i:ℂ) * (j.descFactorial i:ℂ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial j ell
  unfold djFun djDeriv
  rw [h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sts_stirling, Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hij : j < i
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hij]
  · have he : lam^(j*d) = (lam^d)^i * (lam^d)^(j-i) := by
      rw [← pow_add,Nat.add_sub_of_le (le_of_not_gt hij),← pow_mul,Nat.mul_comm j]
    rw [he]
    ring

theorem solution : Audit.A2567.claim_8 ↔ Audit.A2567s8.claim_1 := by
  constructor
  · intro h a d k q r μ z ha hd hk hc h2 hka hr hr' hμ hz he he'
    refine ⟨?_,dj_proof z d⟩
    have t := h a d k q r μ z ha hd hc h2 hka hr hr' hz he he' hμ
    simpa only [weight_eq a d k μ z ha, euler_cast, eulFun, djFun, Nat.cast_mul] using t
  · intro h a d k q r μ z ha hd hc h2 hka hr hr' hz he he' hμ
    have t := h a d k q r μ z ha hd (by omega) hc h2 hka hr hr' hμ hz he he'
    simpa only [weight_eq a d k μ z ha, euler_cast, eulFun, djFun, Nat.cast_mul] using t.1

end Sub.S2567s8

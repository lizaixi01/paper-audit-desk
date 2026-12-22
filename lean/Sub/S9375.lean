import Mathlib
import Audit.A2532

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9375

open Audit.A2532
open PowerSeries Finset

noncomputable def descR (a : ℝ) (j : ℕ) : ℝ := ∏ i ∈ range j, (a - i)

theorem descR_succ (a : ℝ) (j : ℕ) : descR a (j + 1) = descR a j * (a - j) := by
  rw [descR, prod_range_succ]
  rfl

theorem desc_smeval (a : ℝ) (j : ℕ) :
    (descPochhammer ℤ j).smeval a = descR a j := by
  induction j with
  | zero => simp [descR]
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, descR_succ]
    congr 1
    simp [Polynomial.smeval_sub, Polynomial.smeval_natCast]

theorem eg_binP (a : ℝ) (j : ℕ) : eg (binP a) j = descR a j := by
  rw [eg, binP, binomialSeries_coeff, Ring.choose_eq_smul, desc_smeval]
  simp only [smul_eq_mul]
  field_simp

theorem eg_derivative (f : ℝ⟦X⟧) (m : ℕ) : eg (derivative f) m = eg f (m + 1) := by
  rw [eg, eg, coeff_derivative, Nat.factorial_succ]
  push_cast
  ring

theorem conn_exp_sub_one (m l : ℕ) :
    conn (exp ℝ - 1) m l = (m.stirlingSecond l : ℝ) := by
  induction m generalizing l with
  | zero =>
    cases l with
    | zero => simp [conn, eg]
    | succ l =>
      have h : coeff 0 ((exp ℝ - 1) ^ (l + 1)) = 0 := by
        rw [coeff_zero_eq_constantCoeff_apply, map_pow]
        simp [ez]
      simp [conn, eg, h]
  | succ m ih =>
    cases l with
    | zero => simp [conn, eg]
    | succ l =>
      have hder : derivative ((exp ℝ - 1) ^ (l + 1)) =
          ((l + 1 : ℕ) : ℝ⟦X⟧) * ((exp ℝ - 1) ^ (l + 1) + (exp ℝ - 1) ^ l) := by
        rw [derivative_pow]
        simp [derivative_exp]
        ring
      have heg : eg ((exp ℝ - 1) ^ (l + 1)) (m + 1) =
          ((l : ℝ) + 1) * eg ((exp ℝ - 1) ^ (l + 1)) m +
            ((l : ℝ) + 1) * eg ((exp ℝ - 1) ^ l) m := by
        have eg_add : ∀ f g : ℝ⟦X⟧, eg (f + g) m = eg f m + eg g m := by
          intro f g
          simp [eg, map_add, mul_add]
        have eg_natCast_mul : ∀ (c : ℕ) (f : ℝ⟦X⟧),
            eg ((c : ℝ⟦X⟧) * f) m = (c : ℝ) * eg f m := by
          intro c f
          simp [eg, coeff_natCast_mul]
          ring
        rw [← eg_derivative, hder, eg_natCast_mul, eg_add]
        push_cast
        ring
      have ih1 : eg ((exp ℝ - 1) ^ (l + 1)) m / (l + 1).factorial =
          (m.stirlingSecond (l + 1) : ℝ) := ih (l + 1)
      have ih0 : eg ((exp ℝ - 1) ^ l) m / l.factorial =
          (m.stirlingSecond l : ℝ) := ih l
      unfold conn
      calc eg ((exp ℝ - 1) ^ (l + 1)) (m + 1) / (l + 1).factorial
          = ((l : ℝ) + 1) * (eg ((exp ℝ - 1) ^ (l + 1)) m / (l + 1).factorial) +
              eg ((exp ℝ - 1) ^ l) m / l.factorial := by
            rw [heg, Nat.factorial_succ]
            have hf : (l.factorial : ℝ) ≠ 0 := by
              exact_mod_cast Nat.factorial_ne_zero _
            push_cast
            field_simp
        _ = ((m + 1).stirlingSecond (l + 1) : ℝ) := by
            rw [ih1, ih0, Nat.stirlingSecond_succ_succ]
            push_cast
            ring

theorem pow_eq_sum_desc (a : ℝ) (m : ℕ) :
    a ^ m = ∑ j ∈ range (m + 1), (m.stirlingSecond j : ℝ) * descR a j := by
  induction m with
  | zero => simp [descR]
  | succ m ih =>
    have hdesc : ∀ j : ℕ, a * descR a j = descR a (j + 1) + j * descR a j := by
      intro j
      rw [descR_succ]
      ring
    have step1 : a ^ (m + 1) =
        (∑ j ∈ range (m + 1), (m.stirlingSecond j : ℝ) * descR a (j + 1)) +
          ∑ j ∈ range (m + 1), (j : ℝ) * (m.stirlingSecond j : ℝ) * descR a j := by
      rw [pow_succ', ih, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      have h := hdesc j
      calc a * ((m.stirlingSecond j : ℝ) * descR a j)
          = (m.stirlingSecond j : ℝ) * (a * descR a j) := by ring
        _ = (m.stirlingSecond j : ℝ) * descR a (j + 1) +
              (j : ℝ) * (m.stirlingSecond j : ℝ) * descR a j := by rw [h]; ring
    have step2 : (∑ j ∈ range (m + 1), (j : ℝ) * (m.stirlingSecond j : ℝ) * descR a j) =
        ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * (m.stirlingSecond (j + 1) : ℝ) * descR a (j + 1) := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_add]
      rw [sum_range_succ]
      have hz : (m.stirlingSecond (m + 1) : ℝ) = 0 := by
        rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
        simp
      simp [hz]
    rw [step1, step2, ← sum_add_distrib]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, zero_add, add_zero]
    exact Finset.sum_congr rfl (fun j _ => by
      rw [Nat.stirlingSecond_succ_succ]
      push_cast
      ring)

theorem eg_binP_subst (a : ℝ) (m : ℕ) :
    eg ((binP a).subst (exp ℝ - 1)) m = a ^ m := by
  rw [compEG _ _ ez, pow_eq_sum_desc]
  apply Finset.sum_congr rfl
  intro j _
  rw [eg_binP, conn_exp_sub_one]
  ring

theorem logD_subst_deltaE0 (a : ℝ) :
    (logD a).subst (deltaE 0) = X * kernelK a 1 := by
  by_cases ha : a = 0
  · subst ha
    rw [leInv]
    have hk : kernelK 0 1 = 1 := by
      ext m
      cases m with
      | zero => simp [kernelK]
      | succ m => simp [kernelK]
    rw [hk, mul_one]
  · have hsubst : (logD a).subst (deltaE 0) =
        C a⁻¹ * ((binP a).subst (exp ℝ - 1) - 1) := by
      have hg : HasSubst (exp ℝ - 1) := HasSubst.of_constantCoeff_zero' ez
      rw [del0, logD, if_neg ha, splitLog, subst_mul hg, subst_sub hg]
      congr 1
      · exact subst_C a⁻¹
      · congr 1
        show (1 : ℝ⟦X⟧).subst (exp ℝ - 1) = 1
        rw [show (1 : ℝ⟦X⟧) = C 1 by simp]
        exact subst_C 1
    rw [hsubst]
    ext m
    cases m with
    | zero =>
      have h0 : constantCoeff ((binP a).subst (exp ℝ - 1)) = 1 := by
        have h := eg_binP_subst a 0
        simpa [eg, coeff_zero_eq_constantCoeff_apply] using h
      simp only [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_C,
        map_sub, constantCoeff_one, h0, constantCoeff_X, zero_mul, sub_self, mul_zero]
    | succ m =>
      have hcoeff : coeff (m + 1) ((binP a).subst (exp ℝ - 1)) =
          a ^ (m + 1) / (m + 1).factorial := by
        have h := eg_binP_subst a (m + 1)
        rw [eg] at h
        have hf : ((m + 1).factorial : ℝ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero _
        field_simp
        linarith [h]
      rw [coeff_succ_X_mul, kernelK, coeff_mk]
      simp only [coeff_C_mul, map_sub, coeff_one]
      rw [if_neg (by omega : ¬ m + 1 = 0), sub_zero, hcoeff]
      have hf : (m.factorial : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero _
      have hf1 : ((m + 1).factorial : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero _
      rw [Nat.factorial_succ] at hf1 ⊢
      push_cast
      field_simp
      ring

theorem multiD_eq (a : ℝ) : multiD a 1 = degenerateDaehee a 0 1 := by
  have hbin : binP 0 = 1 := by simp [binP, binomialSeries_zero]
  rw [multiD, degenerateDaehee, hbin, mul_one, pow_one]
  congr 1
  have key : PowerSeries.subst (deltaE 0) (((X * kernelK a 1 : ℝ⟦X⟧).subst (logD 0)) : ℝ⟦X⟧) =
      (logD a).subst (deltaE 0) := by
    rw [subst_comp_subst_apply (hsL 0) (hsE 0), leInv, X_subst, logD_subst_deltaE0]
  have h := congrArg (fun f : ℝ⟦X⟧ => f.subst (logD 0)) key
  rw [subst_comp_subst_apply (hsE 0) (hsL 0), subst_comp_subst_apply (hsE 0) (hsL 0),
    elInv, X_subst, X_subst] at h
  exact h

theorem prove_claim_2 : Audit.A2532.claim_2 := by
  intro a n
  rw [← multiD_eq]
  have h := prove_claim_6 a 1 n
  simpa using h

end Sub.S9375

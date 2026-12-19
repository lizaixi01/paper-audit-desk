import Mathlib
import Audit.A2527

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7728

open Audit.A2527

open PowerSeries Finset

theorem derivBinOne (a : ℝ) :
    PowerSeries.derivative (binP a) * binP 1 = C a * binP a := by
  have hd : PowerSeries.derivative (binP a) = C a * binP (a - 1) := by
    ext n
    rw [coeff_derivative, coeff_C_mul]
    have h := Ring.choose_smul_choose a (Nat.le_add_left 1 n)
    simpa [binP, binomialSeries_coeff, nsmul_eq_mul, mul_comm] using h
  rw [hd, mul_assoc, binAdd, sub_add_cancel]

theorem substOne {g : ℝ⟦X⟧} (hg : HasSubst g) :
    PowerSeries.subst g (1 : ℝ⟦X⟧) = 1 := by
  rw [← coe_substAlgHom hg (R := ℝ), map_one]

theorem binTwoZero : constantCoeff (binP 2 - 1) = 0 := by
  rw [map_sub, binZ, map_one, sub_self]

-- Composing with (1+X)^2 - 1 doubles the exponent. The differential equation
-- determines the series together with its constant coefficient.
theorem doubleBin (a : ℝ) : (binP (a/2)).subst (binP 2 - 1) = binP a := by
  let g := binP 2 - 1
  let f := (binP (a/2)).subst g
  have hg : HasSubst g := HasSubst.of_constantCoeff_zero' binTwoZero
  have h1 : (binP 1).subst g = binP 2 := by
    have ho : binP 1 = 1 + X := by
      simpa [binP] using (binomialSeries_nat (A := ℝ) (R := ℝ) 1)
    rw [ho, subst_add hg, substOne hg, subst_X hg]
    unfold g
    ring
  have h := congrArg (PowerSeries.subst g) (derivBinOne (a/2))
  rw [subst_mul hg, h1, subst_mul hg, subst_C] at h
  have dh : PowerSeries.derivative f * binP 1 = C a * f := by
    have h2 : PowerSeries.derivative g * binP 1 = C 2 * binP 2 := by
      rw [show g = binP 2 - 1 by rfl, map_sub, derivative_one, sub_zero, derivBinOne]
    change (PowerSeries.derivative (binP (a/2))).subst g * binP 2 = C (a/2) * f at h
    calc
      _ = (PowerSeries.derivative (binP (a/2))).subst g * (C 2 * binP 2) := by
        rw [← h2, ← mul_assoc, ← derivative_subst hg]
      _ = C 2 * (C (a/2) * f) := by rw [← h]; ring
      _ = _ := by rw [← mul_assoc, ← map_mul, show (2 : ℝ) * (a/2) = a by ring]
  have h0 : constantCoeff f = 1 := by
    rw [show f = (binP (a/2)).subst (binP 2 - 1) by rfl,
      constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero binTwoZero, binZ, map_one]
  have hu : f * binP (-a) = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · have hn : binP 1 ≠ 0 := by
        intro he
        have hh := binZ 1
        rw [he, map_zero] at hh
        exact zero_ne_one hh
      apply mul_right_cancel₀ hn
      simp only [Derivation.leibniz, smul_eq_mul, derivative_one]
      have hh := derivBinOne (-a)
      rw [map_neg] at hh
      linear_combination binP (-a) * dh + f * hh
    · rw [map_mul, h0, binZ, one_mul, map_one]
  change f = binP a
  calc
    f = f * (binP (-a) * binP a) := by
      rw [binAdd, neg_add_cancel, show binP 0 = 1 by simp [binP, binomialSeries_zero], mul_one]
    _ = _ := by rw [← mul_assoc, hu, one_mul]

theorem delZero (a : ℝ) (ha : a ≠ 0) : constantCoeff (deltaE a) = 0 := by
  rw [deltaE, dite_eq_left ha, constantCoeff_substInvOfIsUnit]

noncomputable def twiceDelta (a : ℝ) : ℝ⟦X⟧ := rescale 2 (deltaE (a/2))

theorem twiceZero (a : ℝ) (ha : a ≠ 0) : constantCoeff (twiceDelta a) = 0 := by
  rw [twiceDelta, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
    coeff_zero_eq_constantCoeff_apply, delZero _ (div_ne_zero ha (by norm_num)), mul_zero]

theorem doubleLog (a : ℝ) (ha : a ≠ 0) :
    (twiceDelta a).subst (logD a) = binP 2 - 1 := by
  have hlog := HasSubst.of_constantCoeff_zero' (logZ a)
  have ht := HasSubst.of_constantCoeff_zero' binTwoZero
  have hh : (logD (a/2)).subst (binP 2 - 1) = (2:ℝ) • logD a := by
    rw [logD, subst_mul ht, subst_C, subst_sub ht, doubleBin, substOne ht,
      PowerSeries.smul_eq_C_mul, logD, ← mul_assoc, ← map_mul,
      show (2:ℝ)*a⁻¹ = (a/2)⁻¹ by rw [inv_div, div_eq_mul_inv]]
    rfl
  have hd : (deltaE (a/2)).subst (logD (a/2)) = X := by
    rw [deltaE, dite_eq_left (div_ne_zero ha (by norm_num)), subst_substInvOfIsUnit_left _ (logZ _)]
  rw [twiceDelta, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X' (2:ℝ)) hlog,
    subst_smul hlog, subst_X hlog, ← hh,
    ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (logZ (a/2))) ht,
    hd, subst_X ht]

theorem starSubst (a : ℝ) (ha : a ≠ 0) (x : ℝ) (k : ℕ) :
    (starB a x k).subst (deltaE a) = dropX (twiceDelta a) ^ k * degE a (x-k) := by
  have hlog := HasSubst.of_constantCoeff_zero' (logZ a)
  have hdel := HasSubst.of_constantCoeff_zero' (delZero a ha)
  have hn : logD a ≠ 0 := by
    intro h
    have hh := logO a ha
    rw [h, map_zero] at hh
    exact zero_ne_one hh
  have hb : constantCoeff (binP 1 - binP (-1)) = 0 := by
    rw [map_sub, binZ, binZ, sub_self]
  have hx : (dropX (twiceDelta a)).subst (logD a) =
      dropX (binP 1 - binP (-1)) * uD a * binP 1 := by
    apply mul_left_cancel₀ hn
    calc
      _ = binP 2 - 1 := by
        have h := congrArg (PowerSeries.subst (logD a)) (dropId (twiceZero a ha))
        rw [subst_mul hlog, subst_X hlog, doubleLog a ha] at h
        exact h
      _ = (binP 1 - binP (-1)) * binP 1 := by
        rw [sub_mul, binAdd, binAdd, neg_add_cancel, show (1:ℝ)+1 = 2 by norm_num,
          show binP 0 = 1 by simp [binP, binomialSeries_zero]]
      _ = _ := by
        conv_lhs => rw [← dropId hb, ← logCancel a ha]
        ring
  have hcomp : (dropX (twiceDelta a) ^ k * degE a (x-k)).subst (logD a) = starB a x k := by
    rw [subst_mul hlog, subst_pow hlog, hx, expLog a _ ha, mul_pow, binPow, mul_one,
      mul_assoc, binAdd, add_sub_cancel, starB]
  have hr : (logD a).subst (deltaE a) = X := by
    rw [deltaE, dite_eq_left ha, subst_substInvOfIsUnit_right _ (logZ _)]
  rw [← hcomp, subst_comp_subst_apply hlog hdel, hr, X_subst]

theorem twiceCoeff (a : ℝ) (ha : a ≠ 0) (n k : ℕ) :
    eg (dropX (twiceDelta a)^k) n =
      2^(n+k) / ((n+k).choose k : ℝ) * conn (deltaE (a/2)) (n+k) k := by
  have he : coeff n (dropX (twiceDelta a)^k) =
      2^(n+k) * coeff (n+k) (deltaE (a/2)^k) := by
    rw [← coeff_mul_X_pow _ k n, ← mul_pow, mul_comm (dropX _), dropId (twiceZero a ha),
      twiceDelta, ← map_pow, coeff_rescale]
  have hm : ((n+k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left k n)).ne'
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
  rw [Nat.add_sub_cancel] at hc
  rw [eg, he, conn, eg, ← hc]
  push_cast
  field_simp

theorem prove_claim_2 : Audit.A2527.claim_2 := by
  intro a ha k n x
  have hd := delZero a ha
  constructor
  · rw [← compEG _ _ hd, starSubst a ha, mulEG]
    apply sum_congr rfl
    intro i _
    rw [twiceCoeff a ha]
    ring
  · have hz : degE a 0 = 1 := by
      rw [degE, show binP 0 = 1 by simp [binP, binomialSeries_zero],
        substOne (HasSubst.of_constantCoeff_zero' hd)]
    rw [← compEG _ _ hd, starSubst a ha, sub_self, hz, mul_one, twiceCoeff a ha]
    have hm : ((n+k).choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_left k n)).ne'
    field_simp

end Sub.S7728

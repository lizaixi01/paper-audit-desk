import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9833

open Filter MeasureTheory Set Complex
open scoped Topology Real

def good (l : ℝ) : Prop := 0 < l ∧ l < 1

noncomputable def param (l : ℝ) : ℂ := (l : ℂ)⁻¹

def regG (s : ℂ) : Prop := ∀ k : ℕ, s ≠ -(k:ℂ)

def regD (l : ℝ) (s : ℂ) : Prop := regG s ∧ regG (param l - s)

noncomputable def dgamma (l : ℝ) (s : ℂ) : ℂ :=
  (l:ℂ)^(-s) * (Gamma s * Gamma (param l - s)) / Gamma (param l)

theorem p_re (l : ℝ) : (param l).re = l⁻¹ := by
  rw [param, ← ofReal_inv, ofReal_re]

theorem par_pos {l : ℝ} (hl : 0 < l) : 0 < (param l).re := by rw [p_re]; positivity

theorem par_gamma_ne {l : ℝ} (hl : 0 < l) : Gamma (param l) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (par_pos hl)

theorem re_reg {z : ℂ} (hz : 0 < z.re) : regG z := by
  intro n he
  rw [he, neg_re, natCast_re] at hz
  exact (neg_nonpos.mpr (Nat.cast_nonneg n)).not_gt hz

theorem reg_ne {z : ℂ} (hz : regG z) : z ≠ 0 := by simpa using hz 0

theorem reg_gamma {z : ℂ} (hz : regG z) : Gamma z ≠ 0 := Gamma_ne_zero hz

theorem regD_iff (l : ℝ) (z : ℂ) :
    regD l z ↔ (∀ k : ℕ, z ≠ -(k:ℂ)) ∧ ∀ k : ℕ, z ≠ param l + k := by
  unfold regD regG
  exact and_congr_right fun _ => forall_congr' fun k => not_congr (by constructor <;> intro h <;> linear_combination -h)

def diffDomain (l : ℝ) (s : ℂ) : Prop := regD l s ∧ s ≠ param l - 1

theorem subsucc_ne {l : ℝ} {s : ℂ} (hs : s ≠ param l - 1) :
    param l - s - 1 ≠ 0 := by
  intro h
  apply hs
  linear_combination -h

theorem d_shift_reg {l : ℝ} {s : ℂ} (h : diffDomain l s) : regD l (s+1) := by
  rw [regD_iff]
  constructor
  · intro k e
    apply h.1.1 (k+1)
    push_cast
    linear_combination e
  · rintro (_|k) e
    · apply h.2
      push_cast at e
      linear_combination e
    apply ((regD_iff l s).mp h.1).2 k
    push_cast at e
    linear_combination e

theorem diff_denom {l : ℝ} (hl : 0 < l) (s : ℂ) :
    1 - (l:ℂ)*(s+1) = (l:ℂ)*(param l - s - 1) := by
  have h := ofReal_ne_zero.mpr hl.ne'
  unfold param
  field_simp
  ring

theorem d_diff {l : ℝ} (hl : 0 < l) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ param l - 1) :
    dgamma l (s+1) = s / (1-(l:ℂ)*(s+1)) * dgamma l s := by
  have hne := ofReal_ne_zero.mpr hl.ne'
  have h := subsucc_ne h1
  have hp : Gamma (param l - s) = (param l - s - 1) * Gamma (param l - s - 1) := by
    simpa using Gamma_add_one (param l-s-1) h
  rw [dgamma, dgamma, diff_denom hl, Gamma_add_one s h0, hp, ← sub_sub, neg_add,
    show -s + -(1:ℂ) = -s-1 by ring, cpow_sub _ _ hne, cpow_one]
  field_simp

noncomputable def oneFall (l : ℝ) (n : ℕ) : ℂ :=
  ∏ i ∈ Finset.range n, (1 - (i:ℂ)*l)

theorem d_one {l : ℝ} (hl : good l) : dgamma l 1 = 1/(1-(l:ℂ)) := by
  have hp : 0 < (param l - 1).re := by
    rw [sub_re, p_re, one_re]
    exact sub_pos.mpr (one_lt_inv₀ hl.1 |>.mpr hl.2)
  have h1 := reg_ne (re_reg hp)
  have h2 := Gamma_ne_zero_of_re_pos hp
  have h3 : Gamma (param l) = (param l-1)*Gamma (param l-1) := by
    simpa using Gamma_add_one (param l-1) h1
  have hn := ofReal_ne_zero.mpr hl.1.ne'
  have hden : 1-(l:ℂ) = (l:ℂ)*(param l-1) := by
    rw [mul_sub, param, mul_inv_cancel₀ hn, mul_one]
  rw [dgamma, Gamma_one, cpow_neg, cpow_one, h3, hden]
  field_simp

theorem fall_ne_iff {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 0 < k) :
    oneFall l (k+1) ≠ 0 ↔ regD l k := by
  have hp := ofReal_ne_zero.mpr hl.ne'
  have ha := par_pos hl
  have h0 : regG k := re_reg (by rw [natCast_re]; exact_mod_cast hk)
  unfold regG at h0
  rw [oneFall, Finset.prod_ne_zero_iff, regD_iff, and_iff_right h0]
  constructor
  · intro h i hi
    have hi' := congrArg re hi
    rw [add_re, natCast_re, natCast_re] at hi'
    have hik : i ≤ k := by exact_mod_cast (show (i:ℝ) ≤ k by linarith)
    apply h (k-i) (Finset.mem_range.mpr (by omega))
    rw [Nat.cast_sub hik, hi, add_sub_cancel_right, param, inv_mul_cancel₀ hp, sub_self]
  intro h i hi he
  have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hx : (i:ℂ) = param l := by
    rw [param, ← one_div, eq_div_iff hp]
    exact (sub_eq_zero.mp he).symm
  apply h (k-i)
  rw [Nat.cast_sub hik, hx]
  ring

theorem d_nat {l : ℝ} (hl : good l) {k : ℕ} (hk : 0 < k) (hr : regD l k) :
    dgamma l k = Gamma k / oneFall l (k+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      simp [d_one hl, oneFall, Gamma_one, Finset.prod_range_succ]
    have hkp := Nat.pos_of_ne_zero hk0
    have hprev : regD l k := by
      refine ⟨re_reg (by rw [natCast_re]; exact_mod_cast hkp), fun i hi => ?_⟩
      apply hr.2 (i+1)
      push_cast
      linear_combination hi
    have hh : (k:ℂ) ≠ param l - 1 := by
      intro h
      apply hr.2 0
      push_cast
      linear_combination -h
    have h0 : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    rw [Nat.cast_succ, d_diff hl.1 h0 hh, ih hkp hprev, Gamma_add_one _ h0,
      oneFall, oneFall, Finset.prod_range_succ _ (k+1), Nat.cast_succ]
    rw [mul_comm ((k:ℂ)+1)]
    simp only [div_eq_mul_inv, mul_inv]
    ring

noncomputable def descent (s : ℂ) (j : ℕ) := ∏ i ∈ Finset.range j, (s - (i:ℂ))

theorem gamma_descent {s : ℂ} {j : ℕ} (hs : (j:ℝ) < s.re + 1) :
    Gamma (s+1) = descent s j * Gamma (s-j+1) := by
  induction j with
  | zero => simp [descent]
  | succ j ih =>
    have hp : 0 < (s-j).re := by
      rw [sub_re, natCast_re]
      push_cast at hs
      linarith
    have hne := reg_ne (re_reg hp)
    rw [ih (by rw [sub_re, natCast_re] at hp; linarith), Gamma_add_one _ hne,
      descent, descent, Finset.prod_range_succ, Nat.cast_succ, show s-((j:ℂ)+1)+1 = s-j by ring,
      mul_assoc]

theorem pos_int_diff {l : ℝ} (hl : good l) {k : ℕ} (hr : regD l ((k:ℂ)+1))
    (j : ℕ) (hj : j ≤ k) :
    regD l (((k-j:ℕ):ℂ)+1) ∧
    (∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l)) ≠ 0 ∧
    dgamma l ((k:ℂ)+1) = descent k j /
      (∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l)) * dgamma l (((k-j:ℕ):ℂ)+1) := by
  have he : oneFall l (k+1+1) = oneFall l (k-j+1+1) *
      ∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l) := by
    rw [oneFall,oneFall,show k+1+1 = (k-j+1+1)+j by omega, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    push_cast
    ring
  have hn := (fall_ne_iff hl.1 (k := k+1) (by omega)).mpr (by simpa using hr)
  rw [he] at hn
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn
  have hprev := (fall_ne_iff hl.1 (k := k-j+1) (by omega)).mp h1
  refine ⟨by simpa using hprev,h2,?_⟩
  have hΓ := gamma_descent (s := (k:ℂ)) (j := j) (by rw [natCast_re]; linarith [(Nat.cast_le (α := ℝ)).mpr hj])
  rw [← Nat.cast_succ, ← Nat.cast_succ (k-j), d_nat hl (Nat.succ_pos _) (by simpa using hr),
    d_nat hl (Nat.succ_pos _) hprev, he, Nat.cast_succ, hΓ, Nat.cast_succ, Nat.cast_sub hj]
  simp only [div_eq_mul_inv, mul_inv]
  ring

def regularIteration : Prop :=
  ∀ l : ℝ, good l → ∀ k : ℕ, 0 < k → regD l ((k:ℂ)+1) →
    (∀ j : ℕ, j ≤ k →
      regD l (((k-j:ℕ):ℂ)+1) ∧
      (∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l)) ≠ 0 ∧
      dgamma l ((k:ℂ)+1) = descent k j /
        (∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l)) * dgamma l (((k-j:ℕ):ℂ)+1)) ∧
    dgamma l ((k:ℂ)+1) = (k.factorial:ℂ) /
      (∏ i ∈ Finset.range k, (1-((i:ℂ)+2)*l)) * dgamma l 1

theorem prove_regularIteration : regularIteration := by
  intro l hl k hk hr
  refine ⟨pos_int_diff hl hr,?_⟩
  have hΓ := gamma_descent (s := (k:ℂ)) (j := k) (by simp)
  simp only [sub_self, zero_add, Gamma_one, mul_one, Gamma_nat_eq_factorial] at hΓ
  simpa only [Nat.sub_self, Nat.cast_zero, zero_add, add_comm (2:ℂ), ← hΓ] using
    (pos_int_diff hl hr k le_rfl).2.2

noncomputable def prodOne (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∏ i ∈ Finset.range m, f (i+1)

noncomputable def linG (z : ℂ) (n : ℕ) : ℂ := 1+z/n

noncomputable def euTerm (z : ℂ) (n : ℕ) : ℂ :=
  (1+1/(n:ℂ))^z * (linG z n)⁻¹

noncomputable def facSeq (z : ℂ) (n : ℕ) : ℂ :=
  (n:ℂ)^z * ((n-1).factorial:ℂ) / ∏ j ∈ Finset.range n, (z+(j:ℂ))

theorem gamma_fac_limit {z : ℂ} (hz : regG z) :
    Tendsto (facSeq z) atTop (𝓝 (Gamma z)) := by
  have ht : Tendsto (fun n : ℕ => 1+z/n) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul z |>.const_add 1
  apply Tendsto.congr' _ (show Tendsto (fun n => GammaSeq z n * (1+z/n)) atTop
    (𝓝 (Gamma z)) by simpa using (GammaSeq_tendsto_Gamma z).mul ht)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hv : z+↑n ≠ 0 := fun h => hz n (eq_neg_of_add_eq_zero_left h)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [GammaSeq, facSeq, Finset.prod_range_succ, Nat.factorial_succ, Nat.succ_sub_one,
    Nat.cast_mul, ← div_self (show (↑(k+1:ℕ):ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), ← add_div,
    add_comm (↑(k+1:ℕ):ℂ) z]
  generalize (∏ j ∈ Finset.range (k+1), (z+(j:ℂ))) = C
  field_simp

theorem telescope_cpow (z : ℂ) (m : ℕ) :
    prodOne (fun n => (1+1/(n:ℂ))^z) m = (↑(m+1:ℕ):ℂ)^z := by
  induction m with
  | zero => simp [prodOne]
  | succ m ih =>
    unfold prodOne at ih ⊢
    rw [Finset.prod_range_succ, ih]
    have hx : (↑(m+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hh := div_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) (m+1+1))
      (Nat.cast_nonneg (m+1)) z
    simp only [ofReal_natCast] at hh
    dsimp only
    rw [show (1:ℂ)+1/↑(m+1:ℕ) = (↑(m+1+1:ℕ):ℂ)/↑(m+1:ℕ) by
      rw [Nat.cast_succ (m+1), add_div, div_self hx],
      hh, mul_div_cancel₀ _ (cpow_ne_zero_iff.mpr (.inl hx))]

theorem prod_linG (z : ℂ) (m : ℕ) :
    prodOne (linG z) m = prodOne (fun n => z+(n:ℂ)) m / (m.factorial:ℂ) := by
  rw [prodOne,prodOne,← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [linG, add_div, div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), add_comm]

theorem prod_euTerm {z : ℂ} (hz : regG z) (m : ℕ) :
    prodOne (euTerm z) m = z * facSeq z (m+1) := by
  have h : prodOne (euTerm z) m =
      prodOne (fun n => (1+1/(n:ℂ))^z) m * (prodOne (linG z) m)⁻¹ := by
    simp only [prodOne, euTerm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [h,telescope_cpow,prod_linG,facSeq, Finset.prod_range_succ', Nat.cast_zero, add_zero,
    Nat.add_sub_cancel, prodOne]
  generalize (∏ j ∈ Finset.range m, (z+↑(j+1:ℕ))) = A
  have hn := reg_ne hz
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

theorem eu_limit {z : ℂ} (hz : regG z) :
    Tendsto (prodOne (euTerm z)) atTop (𝓝 (z * Gamma z)) := by
  simp_rw [funext (prod_euTerm hz)]
  exact ((tendsto_add_atTop_iff_nat 1).mpr (gamma_fac_limit hz)).const_mul z

noncomputable def γC : ℂ := (Real.eulerMascheroniConstant:ℂ)

noncomputable def euInv (z : ℂ) (n : ℕ) : ℂ := (1+1/(n:ℂ))^(-z) * linG z n

noncomputable def wTerm (z : ℂ) (n : ℕ) : ℂ := linG z n * cexp (-z/n)

theorem euInv_zero {z : ℂ} (hz : ¬ regG z) (hn : z ≠ 0) :
    (prodOne (euInv z)) =ᶠ[atTop] (fun _ => 0) ∧ Gamma (z+1) = 0 := by
  unfold regG at hz
  push Not at hz
  obtain ⟨k,rfl⟩ := hz
  cases k with
  | zero => simp at hn
  | succ k =>
    constructor
    · filter_upwards [eventually_gt_atTop k] with m hm
      unfold prodOne
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hm)
      rw [euInv,linG,neg_div,div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),
        add_neg_cancel, mul_zero]
    · rw [Nat.cast_succ, show -((k:ℂ)+1)+1 = -(k:ℂ) by ring, Gamma_neg_nat_eq_zero]

theorem euInv_limit (z : ℂ) :
    Tendsto (prodOne (euInv z)) atTop (𝓝 (Gamma (z+1))⁻¹) := by
  by_cases hz : regG z
  · rw [Gamma_add_one z (reg_ne hz)]
    have hi := (eu_limit hz).inv₀ (mul_ne_zero (reg_ne hz) (reg_gamma hz))
    apply hi.congr'
    filter_upwards with n
    simp only [prodOne, euTerm, euInv, cpow_neg, ← Finset.prod_inv_distrib, mul_inv, inv_inv]
  by_cases h : z = 0
  · subst z
    have he : prodOne (euInv 0) = fun _ => 1 := by funext m; simp [prodOne,euInv,linG]
    simp only [he,zero_add,Gamma_one, inv_one]
    exact tendsto_const_nhds
  obtain ⟨he,he'⟩ := euInv_zero hz h
  rw [he', inv_zero]
  exact tendsto_const_nhds.congr' he.symm

theorem prod_euInv (z : ℂ) (m : ℕ) :
    prodOne (euInv z) m =
      (↑(m+1:ℕ):ℂ)^(-z) * prodOne (linG z) m := by
  rw [← telescope_cpow]
  simp only [prodOne, euInv, Finset.prod_mul_distrib]

theorem w_harmonic (z : ℂ) (m : ℕ) :
    prodOne (wTerm z) m = prodOne (linG z) m * cexp (-z*(harmonic m:ℂ)) := by
  simp only [prodOne,wTerm,Finset.prod_mul_distrib,← Complex.exp_sum]
  congr 2
  rw [harmonic, Rat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [div_eq_mul_inv]

theorem w_euInv (z : ℂ) (m : ℕ) :
    prodOne (wTerm z) m =
      cexp (-z*((↑(harmonic m):ℂ) - (Real.log ((m:ℝ)+1):ℂ))) * prodOne (euInv z) m := by
  rw [w_harmonic,prod_euInv,cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),
    ofReal_log (by positivity),ofReal_add,ofReal_natCast, ofReal_one, Nat.cast_succ,
    ← mul_assoc, ← Complex.exp_add, mul_comm (prodOne _ _)]
  congr 2
  ring

theorem w_limit (z : ℂ) :
    Tendsto (prodOne (wTerm z)) atTop (𝓝 (cexp (-z*γC) * (Gamma (z+1))⁻¹)) := by
  have ht := ((Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one)
  apply Tendsto.congr' _ (((ht.const_mul (-z)).cexp).mul (euInv_limit z))
  filter_upwards with m
  simp only [Function.comp_apply, ofReal_sub, ofReal_ratCast, w_euInv]

theorem invG_succ (z : ℂ) : z * (Gamma (z+1))⁻¹ = (Gamma z)⁻¹ := by
  by_cases h : z = 0
  · simp [h]
  rw [Gamma_add_one z h, mul_inv, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem weierstrass (z : ℂ) :
    Tendsto (fun m => z * cexp (γC*z) * prodOne (wTerm z) m) atTop (𝓝 (Gamma z)⁻¹) := by
  have h := (w_limit z).const_mul (z * cexp (γC*z))
  rwa [← mul_assoc, mul_assoc z, ← Complex.exp_add, show γC*z+-z*γC = 0 by ring,
    Complex.exp_zero, mul_one, invG_succ] at h

noncomputable def dInv (l : ℝ) (z : ℂ) :=
  (l:ℂ)^z * Gamma (param l) * (Gamma z)⁻¹ * (Gamma (param l-z))⁻¹

theorem dInv_eq (l : ℝ) (z : ℂ) : dInv l z = (dgamma l z)⁻¹ := by
  simp only [dInv,dgamma,div_eq_mul_inv,cpow_neg,mul_inv,inv_inv]
  ring

noncomputable def dCoef (l : ℝ) (z : ℂ) :=
  (l:ℂ)^z * Gamma (param l) * z * (param l-z)

noncomputable def twoLin (l : ℝ) (z : ℂ) (n : ℕ) :=
  linG z n * linG (param l-z) n

noncomputable def dW (l : ℝ) (z : ℂ) (n : ℕ) :=
  cexp (-param l/n) * twoLin l z n

theorem dw_split (l : ℝ) (z : ℂ) (m : ℕ) :
    prodOne (dW l z) m = prodOne (wTerm z) m * prodOne (wTerm (param l-z)) m := by
  simp only [prodOne, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [dW, wTerm, wTerm, mul_mul_mul_comm (linG z _), ← Complex.exp_add, ← add_div,
    show -z + -(param l-z) = -param l by ring, twoLin, mul_comm]

theorem dw_limit (l : ℝ) (z : ℂ) :
    Tendsto (fun m => dCoef l z * cexp (γC*param l) * prodOne (dW l z) m)
      atTop (𝓝 (dInv l z)) := by
  have h := ((weierstrass z).mul (weierstrass (param l-z))).const_mul
    ((l:ℂ)^z * Gamma (param l))
  rw [← mul_assoc _ (Gamma z)⁻¹, ← dInv] at h
  apply h.congr'
  filter_upwards with m
  rw [dCoef,dw_split,show γC*param l = γC*z + γC*(param l-z) by ring, Complex.exp_add]
  ring

theorem dw_harmonic (l : ℝ) (z : ℂ) (m : ℕ) :
    prodOne (dW l z) m = cexp (-param l * (harmonic m:ℂ)) * prodOne (twoLin l z) m := by
  rw [dw_split, w_harmonic, w_harmonic, mul_mul_mul_comm, ← Complex.exp_add,
    ← add_mul, show -z+-(param l-z) = -param l by ring, mul_comm]
  simp only [twoLin, prodOne, Finset.prod_mul_distrib]

theorem dh_limit (l : ℝ) :
    Tendsto (fun m : ℕ => cexp (param l * ((harmonic m:ℂ)-(Real.log m:ℂ))))
      atTop (𝓝 (cexp (γC*param l))) := by
  rw [mul_comm γC]
  have h := (continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log
  apply ((h.const_mul (param l)).cexp).congr'
  filter_upwards with m
  simp only [Function.comp_apply, ofReal_sub, ofReal_ratCast]

theorem dh_change (l : ℝ) (z : ℂ) :
    Tendsto (fun m : ℕ => dCoef l z * cexp (param l*((harmonic m:ℂ)-(Real.log m:ℂ))) *
      prodOne (dW l z) m) atTop (𝓝 (dInv l z)) := by
  have hi := (dh_limit l).mul_const (cexp (γC*param l))⁻¹
  rw [mul_inv_cancel₀ (Complex.exp_ne_zero _)] at hi
  have h := hi.mul (dw_limit l z)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards with m
  generalize prodOne (dW l z) m = A
  have hc := Complex.exp_ne_zero (γC*param l)
  field_simp

theorem de_shift (l : ℝ) (z : ℂ) :
    Tendsto (fun m : ℕ => dCoef l z * ((m:ℂ)^(-param l) * prodOne (twoLin l z) m))
      atTop (𝓝 (dInv l z)) := by
  apply (dh_change l z).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [dw_harmonic, mul_assoc (dCoef l z), ← mul_assoc (cexp _) (cexp _) _,
    ← Complex.exp_add, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm.ne'),
    ofReal_log (Nat.cast_nonneg _), ofReal_natCast]
  congr 3
  ring

theorem dCoef_ne {l : ℝ} {z : ℂ} (hl : 0 < l) (hz : regD l z) : dCoef l z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero
    (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hl.ne'))) (par_gamma_ne hl))
    (reg_ne hz.1)) (reg_ne hz.2)

-- [REPAIR] Equation (2.9), second line. Use the single factor m^(-1/λ)
-- outside the n-product, as follows from (2.8) and the next telescoping
-- line. Keep the prefactor independent of m outside the limit.
-- regD is the nonpole domain of the reciprocal as a finite quotient
-- from (2.1) and Lemma 2.1. The prefactored limit in de_shift also holds
-- on the entire plane in the inverse-gamma convention.
def claim_1 : Prop :=
  ∀ l : ℝ, good l → ∀ z : ℂ, regD l z →
    ∃ w : ℂ, Tendsto (fun m : ℕ => (m:ℂ)^(-param l) * prodOne (twoLin l z) m)
      atTop (𝓝 w) ∧ 1 / dgamma l z = dCoef l z * w

theorem prove_claim_1 : claim_1 := by
  intro l hl z hz
  have hn := dCoef_ne hl.1 hz
  refine ⟨(dCoef l z)⁻¹ * dInv l z, ?_, ?_⟩
  · apply ((de_shift l z).const_mul (dCoef l z)⁻¹).congr'
    filter_upwards with m
    exact inv_mul_cancel_left₀ hn _
  rw [mul_inv_cancel_left₀ hn, dInv_eq, one_div]

theorem positiveStepDomain {l : ℝ} {k : ℕ} (hk : 0 < k) :
    diffDomain l (k:ℂ) ↔ regD l ((k:ℂ)+1) := by
  refine ⟨d_shift_reg, ?_⟩
  intro h
  constructor
  · refine ⟨re_reg (by rw [natCast_re]; exact_mod_cast hk), ?_⟩
    intro i hi
    apply h.2 (i+1)
    push_cast
    linear_combination hi
  intro he
  apply h.2 0
  push_cast
  linear_combination -he

-- [REPAIR] Equation (2.5) invokes Theorem 2.2. Test every positive k
-- against precisely that theorem's domain at s=k. Prove both directions:
-- this is necessary and sufficient for a finite, well-defined iteration
-- all the way to Γλ(1). Each j-step identity is included, for 0 through k.
-- Regularity and nonzero intermediate denominators are conclusions on that
-- domain, not unconditional assertions at poles. The necessity direction
-- is added to make the full positive-integer domain explicit.
def claim_2 : Prop :=
  ∀ l : ℝ, good l → ∀ k : ℕ, 0 < k →
    (diffDomain l k ↔
     (∀ j : ℕ, j ≤ k →
      regD l (((k-j:ℕ):ℂ)+1) ∧
      (∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l)) ≠ 0 ∧
      dgamma l ((k:ℂ)+1) = descent k j /
        (∏ i ∈ Finset.range j, (1-(((k-j:ℕ):ℂ)+2+i)*l)) * dgamma l (((k-j:ℕ):ℂ)+1)) ∧
      dgamma l ((k:ℂ)+1) = (k.factorial:ℂ) /
        (∏ i ∈ Finset.range k, (1-((i:ℂ)+2)*l)) * dgamma l 1)

theorem prove_claim_2 : claim_2 := by
  intro l hl k hk
  rw [positiveStepDomain hk]
  exact ⟨prove_regularIteration l hl k hk, fun h => by
    simpa only [Nat.sub_zero] using (h.1 0 (Nat.zero_le _)).1⟩

end Audit.A9833

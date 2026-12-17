import Audit.A4021
import Audit.A4021s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6215

private lemma dgamma_eq_degGamma (l : ℝ) (s : ℂ) :
    Audit.A4021.dgamma l s = Audit.A4021s19.degGamma l s := by
  unfold Audit.A4021.dgamma Audit.A4021s19.degGamma Audit.A4021.param
  rw [one_div, mul_div_assoc]

private lemma regD_iff_notPole (l : ℝ) (z : ℂ) :
    Audit.A4021.regD l z ↔ Audit.A4021s19.notPole l z := by
  unfold Audit.A4021.regD Audit.A4021.regG Audit.A4021.param Audit.A4021s19.notPole
  rw [one_div]
  refine and_congr_right fun _ => forall_congr' fun k => not_congr ?_
  constructor <;> intro h <;> linear_combination -h

private lemma dCoef_eq (l : ℝ) (z : ℂ) :
    Audit.A4021.dCoef l z =
      (l : ℂ) ^ z * z * (1 / (l : ℂ) - z) * Complex.Gamma (1 / (l : ℂ)) := by
  unfold Audit.A4021.dCoef Audit.A4021.param
  rw [one_div]
  ring

private lemma dCoef_ne_zero {l : ℝ} (hl : 0 < l) {z : ℂ} (hz : Audit.A4021.regD l z) :
    Audit.A4021.dCoef l z ≠ 0 := by
  unfold Audit.A4021.dCoef Audit.A4021.param
  have h1 : (l : ℂ) ^ z ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hl.ne'))
  have h2 : Complex.Gamma (l : ℂ)⁻¹ ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_pos.mpr hl
  have h3 : z ≠ 0 := by simpa using hz.1 0
  have h4 : (l : ℂ)⁻¹ - z ≠ 0 := by simpa [Audit.A4021.param] using hz.2 0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4

private lemma prodOne_eq_prod_Icc (f : ℕ → ℂ) (m : ℕ) :
    Audit.A4021.prodOne f m = ∏ n ∈ Finset.Icc 1 m, f n := by
  unfold Audit.A4021.prodOne
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.prod_insert hnot, mul_comm]

private lemma prod_eq (l : ℝ) (z : ℂ) (m : ℕ) :
    Audit.A4021.prodOne (fun n => (m : ℂ) ^ (-Audit.A4021.param l) * Audit.A4021.twoLin l z n) m =
      ∏ n ∈ Finset.Icc 1 m,
        ((m : ℂ) ^ (-(1 / (l : ℂ))) *
          (1 + z / (n : ℂ)) *
          (1 + (1 / (l : ℂ) - z) / (n : ℂ))) := by
  rw [prodOne_eq_prod_Icc]
  apply Finset.prod_congr rfl
  intro n _
  unfold Audit.A4021.twoLin Audit.A4021.linG Audit.A4021.param
  rw [one_div, mul_assoc]

theorem solution : Audit.A4021.claim_19 ↔ Audit.A4021s19.claim_1 := by
  constructor
  · intro h lam hpos hlt z hz
    have hreg : Audit.A4021.regD lam z := (regD_iff_notPole lam z).mpr hz
    have ht := h lam ⟨hpos, hlt⟩ z hreg
    have hc : Audit.A4021.dCoef lam z ≠ 0 := dCoef_ne_zero hpos hreg
    refine ⟨(Audit.A4021.dCoef lam z)⁻¹ * (Audit.A4021.dgamma lam z)⁻¹, ?_, ?_⟩
    · have hmul := ht.const_mul (Audit.A4021.dCoef lam z)⁻¹
      refine hmul.congr fun m => ?_
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul, prod_eq]
    · rw [← dgamma_eq_degGamma, ← dCoef_eq, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · intro h l hl z hz
    obtain ⟨L, hL, heq⟩ := h l hl.1 hl.2 z ((regD_iff_notPole l z).mp hz)
    have hmul := hL.const_mul (Audit.A4021.dCoef l z)
    rw [dCoef_eq, ← heq, ← dgamma_eq_degGamma] at hmul
    refine hmul.congr fun m => ?_
    rw [← prod_eq, ← dCoef_eq]

end Sub.S6215

import Audit.A4021
import Audit.A4021s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6214

private lemma dgamma_eq_degGamma (l : ℝ) (s : ℂ) :
    Audit.A4021.dgamma l s = Audit.A4021s9.degGamma l s := by
  unfold Audit.A4021.dgamma Audit.A4021s9.degGamma Audit.A4021.param
  rw [one_div, mul_div_assoc]

private lemma oneFall_eq_degFallFac (l : ℝ) (n : ℕ) :
    Audit.A4021.oneFall l n = Audit.A4021s9.degFallFac 1 n (l : ℂ) := rfl

private lemma oneFall_ne_zero_imp_regD {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 0 < k)
    (hne : Audit.A4021.oneFall l (k + 1) ≠ 0) : Audit.A4021.regD l (k : ℂ) := by
  constructor
  · intro n heq
    have hre := congrArg Complex.re heq
    simp at hre
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro n heq
    unfold Audit.A4021.param at heq
    have hre := congrArg Complex.re heq
    rw [Complex.sub_re, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.natCast_re,
      Complex.neg_re, Complex.natCast_re] at hre
    have hlinv : (0 : ℝ) < l⁻¹ := inv_pos.mpr hl
    have hnk : (n : ℝ) < (k : ℝ) := by linarith
    have hnkNat : n < k := Nat.cast_lt.mp hnk
    let m : ℕ := k - n
    have hm_lt : m < k + 1 := by omega
    have hm_real : (m : ℝ) = l⁻¹ := by
      have hcast : (m : ℝ) = (k : ℝ) - (n : ℝ) := Nat.cast_sub (le_of_lt hnkNat)
      linarith
    have hfactor : (1 : ℂ) - (m : ℂ) * (l : ℂ) = 0 := by
      have hreal : (1 : ℝ) - (m : ℝ) * l = 0 := by
        rw [hm_real, inv_mul_cancel₀ hl.ne', sub_self]
      exact_mod_cast hreal
    apply hne
    unfold Audit.A4021.oneFall
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hm_lt) hfactor

theorem solution : Audit.A4021.claim_9 ↔ Audit.A4021s9.claim_1 := by
  constructor
  · intro h lam hpos hlt k hk
    have hres := h lam ⟨hpos, hlt⟩ k hk
    rw [← oneFall_eq_degFallFac, ← dgamma_eq_degGamma]
    exact ⟨hres.1, hres.2.2⟩
  · intro h l hl k hk
    have hres := h l hl.1 hl.2 k hk
    rw [oneFall_eq_degFallFac, dgamma_eq_degGamma]
    exact ⟨hres.1, oneFall_ne_zero_imp_regD hl.1 hk hres.1, hres.2⟩

end Sub.S6214

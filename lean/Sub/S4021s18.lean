import Mathlib
import Audit.A4021
import Audit.A4021s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4021s18

private theorem reciprocal (l : ℝ) :
    Audit.A4021.param l = ((1 / l : ℝ) : ℂ) := by
  rw [Audit.A4021.param, one_div, Complex.ofReal_inv]

set_option maxHeartbeats 100000 in
private theorem regular_domain (l : ℝ) (z : ℂ) :
    Audit.A4021.regD l z ↔
      ∀ n : ℕ, z ≠ -(n : ℂ) ∧ z ≠ ((1 / l : ℝ) : ℂ) + (n : ℂ) := by
  unfold Audit.A4021.regD Audit.A4021.regG
  have translate (n : ℕ) :
      Audit.A4021.param l - z = -(n : ℂ) ↔ z = ((1 / l : ℝ) : ℂ) + (n : ℂ) := by
    rw [reciprocal]
    constructor
    · intro h
      have hd := congrArg (fun w => ((1 / l : ℝ) : ℂ) - w) h
      change ((1 / l : ℝ) : ℂ) - (((1 / l : ℝ) : ℂ) - z) =
        ((1 / l : ℝ) : ℂ) - (-(n : ℂ)) at hd
      rw [sub_sub_cancel, sub_neg_eq_add] at hd
      exact hd
    · intro h
      rw [h, sub_add_eq_sub_sub, sub_self, zero_sub]
  exact ⟨fun h n => ⟨h.1 n, fun he => h.2 n ((translate n).mpr he)⟩,
    fun h => ⟨fun n => (h n).1, fun n he => (h n).2 ((translate n).mp he)⟩⟩

private theorem gamma_agrees (l : ℝ) (z : ℂ) :
    Audit.A4021.dgamma l z = Audit.A4021s18.gammaLambda l z := by
  unfold Audit.A4021.dgamma Audit.A4021s18.gammaLambda
  rw [reciprocal, mul_assoc, Complex.cpow_eq_pow]

private theorem products_agree : Audit.A4021.prodOne = Audit.A4021s18.prodOne := rfl

private theorem weights_agree : Audit.A4021.wTerm = Audit.A4021s18.wTerm := by
  funext z n
  unfold Audit.A4021.wTerm Audit.A4021.linG Audit.A4021s18.wTerm
  rw [neg_div]

private noncomputable def jointWeight (l : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  let p := ((1 / l : ℝ) : ℂ)
  Complex.exp (-(p / (n : ℂ))) * (1 + z / (n : ℂ)) * (1 + (p - z) / (n : ℂ))

set_option maxHeartbeats 100000 in
private theorem joint_product (l : ℝ) (z : ℂ) :
    (fun m => Audit.A4021.dCoef l z * Complex.exp (Audit.A4021.γC * Audit.A4021.param l) *
      Audit.A4021.prodOne (Audit.A4021.dW l z) m) =
    (fun m => Complex.cpow (l : ℂ) z * Complex.Gamma (((1 / l : ℝ) : ℂ)) *
      z * (((1 / l : ℝ) : ℂ) - z) * Complex.exp (Audit.A4021s18.eulerC / (l : ℂ)) *
      Audit.A4021s18.prodOne (jointWeight l z) m) := by
  have hw : Audit.A4021.dW l z = jointWeight l z := by
    funext n
    unfold Audit.A4021.dW Audit.A4021.twoLin Audit.A4021.linG jointWeight
    rw [reciprocal, neg_div, ← mul_assoc]
  have he : Complex.exp (Audit.A4021.γC * Audit.A4021.param l) =
      Complex.exp (Audit.A4021s18.eulerC / (l : ℂ)) := by
    change Complex.exp (Audit.A4021s18.eulerC * (l : ℂ)⁻¹) =
      Complex.exp (Audit.A4021s18.eulerC / (l : ℂ))
    rw [div_eq_mul_inv]
  unfold Audit.A4021.dCoef
  rw [hw, he, products_agree, reciprocal, Complex.cpow_eq_pow]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4021.claim_18 ↔ Audit.A4021s18.claim_1 := by
  unfold Audit.A4021.claim_18 Audit.A4021s18.claim_1
  constructor
  · intro first l hl hu z hreg
    have h := first l ⟨hl,hu⟩ z ((regular_domain l z).mpr hreg)
    rw [joint_product l z, gamma_agrees l z, weights_agree, products_agree, reciprocal] at h
    exact h
  · intro second l hl z hreg
    rw [joint_product l z, gamma_agrees l z, weights_agree, products_agree, reciprocal]
    exact second l hl.1 hl.2 z ((regular_domain l z).mp hreg)

end Sub.S4021s18

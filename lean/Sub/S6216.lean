import Audit.A4021
import Audit.A4021s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6216

private lemma dgamma_eq_degGamma (l : ℝ) (s : ℂ) :
    Audit.A4021.dgamma l s = Audit.A4021s33.degGamma l s := by
  unfold Audit.A4021.dgamma Audit.A4021s33.degGamma Audit.A4021.param
  rw [one_div, mul_div_assoc]

private lemma regD_iff_notPole (l : ℝ) (z : ℂ) :
    Audit.A4021.regD l z ↔ Audit.A4021s33.notPole l z := by
  unfold Audit.A4021.regD Audit.A4021.regG Audit.A4021.param Audit.A4021s33.notPole
  rw [one_div]
  refine and_congr_right fun _ => forall_congr' fun k => not_congr ?_
  constructor <;> intro h <;> linear_combination -h

theorem solution : Audit.A4021.claim_33 ↔ Audit.A4021s33.claim_1 := by
  constructor
  · intro h lam hpos hlt s hs
    have hres := h lam ⟨hpos, hlt⟩ s ((regD_iff_notPole lam s).mpr hs)
    rw [← dgamma_eq_degGamma, ← dgamma_eq_degGamma]
    simpa only [Audit.A4021.param, one_div] using hres
  · intro h l hl s hs
    have hres := h l hl.1 hl.2 s ((regD_iff_notPole l s).mp hs)
    rw [dgamma_eq_degGamma, dgamma_eq_degGamma]
    simpa only [Audit.A4021.param, one_div] using hres

end Sub.S6216

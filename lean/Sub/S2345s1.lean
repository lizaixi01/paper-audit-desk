import Mathlib
import Audit.A2345
import Audit.A2345s1

set_option autoImplicit false

namespace Sub.S2345s1

open MeasureTheory intervalIntegral

theorem solution : Audit.A2345.claim_1 ↔ Audit.A2345s1.claim_1 := by
  constructor
  · intro h
    exact False.elim (Audit.A2345.refute_claim_1 h)
  · intro h
    exfalso
    have hd : DifferentiableOn ℝ (fun x : ℝ => x) (interior Set.univ) :=
      differentiable_id.differentiableOn
    have hi : MeasureTheory.IntegrableOn (fun x : ℝ => x) (Set.Icc (0:ℝ) 1) MeasureTheory.volume := by
      first
        | exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc
        | exact ContinuousOn.integrableOn_compact isCompact_Icc continuous_id.continuousOn
        | exact ContinuousOn.integrableOn_compact continuous_id.continuousOn isCompact_Icc
        | exact continuous_id.continuousOn.integrableOn_Icc (by norm_num)
        | exact continuous_id.continuousOn.integrableOn_Icc
        | exact continuous_id.integrableOn_Icc
        | exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp (continuous_id.intervalIntegrable _ _)
        | exact (continuous_id.intervalIntegrable (0:ℝ) 1).integrableOn_Icc_of_le (by norm_num)
        | exact (continuous_id.intervalIntegrable (0:ℝ) 1).integrableOn_Icc
        | exact integrableOn_Icc_iff_integrableOn_Ioc.mpr (continuous_id.intervalIntegrable (0:ℝ) 1).1
    have he := h Set.univ (fun x => x) 0 1 2 hd (by simp) (by simp) (by norm_num) (by norm_num) hi
    change (0 + 1) / 2 - 1 / (1 - 0) * (∫ x in (0:ℝ)..1, x) = (1 - 0) / 2 * (∫ t in (0:ℝ)..1, (1 - 2 * t) * (t * 0 + (1 - t) * 1)) at he
    have oneInt : (∫ _ : ℝ in (0:ℝ)..1, (1:ℝ)) = 1 := by norm_num
    have linInt : (∫ x : ℝ in (0:ℝ)..1, x) = 1/2 := by
      simpa only [pow_one] using (integral_pow (a := (0:ℝ)) (b := 1) (n := 1)).trans (by norm_num)
    have sqInt : (∫ x : ℝ in (0:ℝ)..1, x^2) = 1/3 := by
      exact (integral_pow (a := (0:ℝ)) (b := 1) (n := 2)).trans (by norm_num)
    have expanded : (∫ t : ℝ in (0:ℝ)..1, (1-2*t)*(t*0+(1-t)*1)) =
        (∫ t : ℝ in (0:ℝ)..1, (1-3*t)+2*t^2) := by
      congr 1
      funext t
      ring
    have hc : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hlin : IntervalIntegrable (fun t : ℝ => 3*t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hsq : IntervalIntegrable (fun t : ℝ => 2*t^2) volume 0 1 :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
    rw [expanded, intervalIntegral.integral_add (hc.sub hlin) hsq,
      intervalIntegral.integral_sub hc hlin, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, oneInt, linInt, sqInt] at he
    norm_num at he

end Sub.S2345s1

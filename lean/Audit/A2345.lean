import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A2345

open MeasureTheory intervalIntegral

noncomputable def printedIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b-a)/2 * (∫ t in (0:ℝ)..1, (1-2*t)*f (t*a+(1-t)*b))

noncomputable def integralDifference (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (f a+f b)/2-(1/(b-a))*(∫ x in a..b, f x)

def claim_1 : Prop :=
  ∀ (I : Set ℝ) (f : ℝ → ℝ) (a b q : ℝ),
    Set.OrdConnected I → DifferentiableOn ℝ f (interior I) →
    a ∈ interior I → b ∈ interior I → a < b → 1 < q →
    IntervalIntegrable f volume a b → integralDifference f a b = printedIntegral f a b

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hd : Differentiable ℝ (fun x : ℝ => x) := differentiable_id
  have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have he := h Set.univ (fun x => x) 0 1 2 (by infer_instance) hd.differentiableOn
    (by simp) (by simp) (by norm_num) (by norm_num) hi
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
  simp only [integralDifference,printedIntegral] at he
  rw [expanded, intervalIntegral.integral_add (hc.sub hlin) hsq,
    intervalIntegral.integral_sub hc hlin, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, oneInt, linInt, sqInt] at he
  norm_num at he

end Audit.A2345

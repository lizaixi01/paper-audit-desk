import Mathlib
import Audit.A10234
import Audit.A10234s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s10

open Audit.A10234 Audit.A10234s10 MeasureTheory Real Filter
open scoped Topology

private theorem expDiffB {a b c t : ℝ} (ha : a ≤ c) (hb : b ≤ c) (ht : |a-b| ≤ t) :
    |exp a - exp b| ≤ t * exp c := by
  have h (x y : ℝ) (hx : x ≤ c) (hxy : x-y ≤ t) : exp x - exp y ≤ t * exp c := by
    calc
      exp x - exp y ≤ (x-y)*exp x := by
        have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (exp_pos x).le
        rw [exp_sub,div_mul_cancel₀ _ (exp_pos x).ne'] at e
        linarith
      _ ≤ t * exp x := mul_le_mul_of_nonneg_right hxy (exp_pos x).le
      _ ≤ t * exp c := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) ((abs_nonneg _).trans ht)
  rw [abs_sub_le_iff]
  exact ⟨h a b ha ((le_abs_self _).trans ht),h b a hb (by linarith [(abs_le.mp ht).1])⟩

private theorem scalarBound {D x y : ℝ} (h : |D| ≤ 1)
    (g : |D| ≤ |x| * |y| * exp (-((|x|-|y|)^2)/2)) :
    D^2/(x^2*y^2) ≤ 4 * ((1+x^2)⁻¹ * (1+y^2)⁻¹) := by
  by_cases hz : x^2*y^2 = 0
  · rw [hz,div_zero]
    positivity
  have pp : 0 < x^2*y^2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
  let F := D^2/(x^2*y^2)
  let u := (|x|-|y|)^2
  have a : F * (x^2*y^2) ≤ 1 := by
    unfold F
    rw [div_mul_cancel₀ _ hz]
    simpa using pow_le_pow_left₀ (abs_nonneg D) h 2
  have b : F ≤ (exp u)⁻¹ := by
    have q := pow_le_pow_left₀ (abs_nonneg D) g 2
    rw [sq_abs,mul_pow,mul_pow,sq_abs,sq_abs,← exp_nat_mul] at q
    have e : (↑(2:ℕ):ℝ) * (-((|x|-|y|)^2)/2) = -u := by unfold u;norm_num;ring
    rw [e,exp_neg] at q
    exact (div_le_iff₀ pp).mpr (by rw [mul_comm];exact q)
  have f0 : 0 ≤ F := by unfold F;positivity
  have e : F*(1+u) ≤ 1 := by
    calc
      _ ≤ F*exp u := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) f0
      _ ≤ 1 := by simpa [Real.exp_ne_zero] using mul_le_mul_of_nonneg_right b (exp_pos u).le
  have pq : (1+x^2)*(1+y^2) ≤ 2*(1+u)+2*(x^2*y^2) := by
    have q := sq_nonneg (|x| * |y| - 1)
    unfold u
    rw [sub_sq,sq_abs,sq_abs]
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at q
    nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  rw [← mul_inv,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < (1+x^2)*(1+y^2))).mpr
  change F * _ ≤ _
  linarith [mul_le_mul_of_nonneg_left pq f0]

private theorem integrableB {r : ℝ} (hr : |r| ≤ 1) : Integrable (bivarF r) := by
  have major : Integrable (fun z : ℝ × ℝ => (4:ℝ) * ((1+z.1^2)⁻¹ * (1+z.2^2)⁻¹)) :=
    (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul 4
  refine major.mono' (show Measurable (bivarF r) from by unfold bivarF;fun_prop).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  rintro ⟨x,y⟩
  simp only [bivarF,Real.norm_eq_abs,← Real.exp_add]
  rw [abs_of_nonneg (by positivity)]
  let a := -(x^2+y^2)/2 - r*x*y
  let b := -x^2/2 + -y^2/2
  let c := -((|x|-|y|)^2)/2
  have t : |a-b| ≤ |x| * |y| := by
    rw [show a-b = -(r*x*y) by unfold a b;ring,abs_neg,abs_mul,abs_mul,mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hr
  have hc : c ≤ 0 := by unfold c;linarith [sq_nonneg (|x|-|y|)]
  have h0 : b + |x| * |y| = c := by unfold b c;rw [sub_sq,sq_abs,sq_abs];ring
  have ha : a ≤ c := by linarith [(abs_le.mp t).2]
  have hb : b ≤ c := by linarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  apply scalarBound _ (expDiffB ha hb t)
  exact abs_sub_le_iff.mpr ⟨by linarith [exp_le_one_iff.mpr (ha.trans hc),exp_pos b],
    by linarith [exp_le_one_iff.mpr (hb.trans hc),exp_pos a]⟩

private theorem bPos : 0 < ∫ z, bivarF 1 z := by
  have h : ContinuousAt (bivarF 1) (1,1) := by unfold bivarF;fun_prop (disch := norm_num)
  have e : bivarF 1 (1,1) ≠ 0 := by
    simp only [bivarF,← Real.exp_add]
    apply div_ne_zero _ (by norm_num)
    exact pow_ne_zero 2 (sub_ne_zero.mpr (by rw [Ne,Real.exp_eq_exp];norm_num))
  have a : 0 ≤ bivarF 1 := by intro z;unfold bivarF;positivity
  refine (integral_pos_iff_support_of_nonneg a (integrableB (by simp))).mpr ?_
  exact Measure.measure_pos_of_nonempty_interior volume ⟨(1,1),mem_interior_iff_mem_nhds.mpr (h.eventually_ne e)⟩

private theorem covB {r : ℝ} (hr : |r| ≤ 1) :
    stdDistanceCovSq r = 1 / (cOne * cOne) * ∫ z, bivarF r z := by
  have h : Integrable (bivarF r) (volume.prod volume) := integrableB hr
  unfold stdDistanceCovSq
  rw [show (∫ z, bivarF r z) = (∫ t, ∫ s, bivarF r (t,s)) from integral_prod _ h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => integral_congr_ae (Eventually.of_forall fun s => ?_))
  have a : stdJointChar r t s = ↑(exp (-(t^2+s^2)/2 - r*t*s)) := by
    rw [stdJointChar,Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  have b (u : ℝ) : stdMarginalChar u = ↑(exp (-u^2/2)) := by
    rw [stdMarginalChar,Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  simp only [a,b,← Complex.ofReal_mul,← Complex.ofReal_sub,complexNormSq,
    Complex.ofReal_re,Complex.ofReal_im,sq_abs,bivarF]
  ring

private theorem corrB {r : ℝ} (hr : |r| ≤ 1) :
    stdDistanceCorr r = √(corrGauss2 r) := by
  have hp : 0 < 1/(cOne*cOne) := by unfold cOne;positivity
  have hv : 0 < stdDistanceVarSq := by
    rw [stdDistanceVarSq,covB (by simp : |(1:ℝ)| ≤ 1)]
    exact mul_pos hp bPos
  rw [stdDistanceCorr,stdDistanceCorrSq,if_pos (mul_pos hv hv),Real.sqrt_mul_self hv.le]
  rw [stdDistanceVarSq,covB hr,covB (by simp : |(1:ℝ)| ≤ 1),mul_div_mul_left _ _ hp.ne']
  rfl

private theorem corrSqB {r : ℝ} (hr : |r| ≤ 1) : stdDistanceCorr r ^ 2 = corrGauss2 r := by
  rw [corrB hr]
  exact Real.sq_sqrt (div_nonneg (integral_nonneg (by intro x;unfold bivarF;positivity)) bPos.le)

theorem solution : Audit.A10234.claim_10 ↔ Audit.A10234s10.claim_1 := by
  let f (r : ℝ) := √(corrGauss2 r) / |r|
  let g (r : ℝ) := stdDistanceCorr r / |r|
  let S := {y : ℝ | ∃ r : ℝ, |r| ≤ 1 ∧ r ≠ 0 ∧ y = f r}
  let T := {y : ℝ | ∃ r : ℝ, -1 ≤ r ∧ r ≤ 1 ∧ r ≠ 0 ∧ y = g r}
  have ne : S.Nonempty := ⟨f 1,1,by simp⟩
  have low : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨r,_,_,rfl⟩
    exact div_nonneg (Real.sqrt_nonneg _) (abs_nonneg r)
  have e (r : ℝ) (hr : |r| ≤ 1) : f r = g r := by simp only [f,g,corrB hr]
  have eq : S = T := by
    ext y
    constructor
    · rintro ⟨r,hr,hn,rfl⟩
      exact ⟨r,(abs_le.mp hr).1,(abs_le.mp hr).2,hn,e r hr⟩
    · rintro ⟨r,h1,h2,hn,rfl⟩
      have hr := abs_le.mpr ⟨h1,h2⟩
      exact ⟨r,hr,hn,(e r hr).symm⟩
  have eg : f =ᶠ[𝓝[≠] 0] g := by
    have u : ∀ᶠ r : ℝ in 𝓝[≠] 0, r ∈ Metric.ball 0 1 :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos)
    exact u.mono fun r hr => e r (by simpa [Metric.mem_ball,Real.dist_eq] using (Metric.mem_ball.mp hr).le)
  constructor
  · rintro ⟨h,hl,ht⟩
    refine ⟨?_,?_,?_⟩
    · intro r h1 h2
      have hr := abs_le.mpr ⟨h1,h2⟩
      rw [corrSqB hr,corrB hr]
      exact (h r hr).2.2
    · change sInf T = _
      rw [← eq]
      exact hl.csInf_eq ne
    · exact Tendsto.congr' eg ht
  · rintro ⟨h,hl,ht⟩
    refine ⟨?_,?_,?_⟩
    · intro r hr
      obtain ⟨a,b⟩ := h r (abs_le.mp hr).1 (abs_le.mp hr).2
      rw [corrSqB hr] at b
      rw [corrB hr] at a
      exact ⟨integrableB hr,bPos,a,b⟩
    · change sInf T = stdLimitConstant at hl
      rw [← eq] at hl
      change IsGLB S stdLimitConstant
      rw [← hl]
      exact isGLB_csInf ne low
    · exact Tendsto.congr' eg.symm ht

end Sub.S10234s10

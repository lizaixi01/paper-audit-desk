import Mathlib
import Audit.A3066
import Audit.A3066s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3066s8

open MeasureTheory Audit.A3066 Audit.A3066s8

private theorem rates (h : Law) (hg : h.gap = 0) :
    PerfectCalibration h.u (fp h) (fnr h) := by
  have := h.prob
  have ha := (zeroGap h hg).1
  have hp := sub_pos.mpr h.lt
  have hm := h.pos
  have hv : Integrable valS h.m :=
    Integrable.of_bound scoreTest.1.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact scoreTest.2 p)
  have hi : hit h ≤ avg h := integral_mono_measure h.sub
    (Filter.Eventually.of_forall fun p => p.property.1) hv
  have eq : fnr h = (1-h.u)/h.u * fp h := by
    rw [fnr,fp,ha]
    field_simp
  have nonneg : 0 ≤ fp h := div_nonneg (sub_nonneg.mpr hi) hp.le
  exact ⟨nonneg,eq.symm ▸ mul_nonneg (div_nonneg hp.le hm.le) nonneg,eq⟩

private theorem twoScores (u x y : ℝ) (hu : 0 < u) (hv : u < 1)
    (he : y = (1-u)/u * x) (hx : 0 ≤ x) (hl : x ≤ u) :
    ∃ h : Law, h.u = u ∧ h.gap = 0 ∧ fp h = x ∧ fnr h = y := by
  have h1 := sub_pos.mpr hv
  have hy : 0 ≤ y := he.symm ▸ mul_nonneg (div_nonneg h1.le hu.le) hx
  have hyl : y ≤ 1-u := by
    rw [he,div_mul_eq_mul_div,div_le_iff₀ hu]
    exact mul_le_mul_of_nonneg_left hl h1.le
  let z := 1-y
  have hzu : u ≤ z := by dsimp [z]; linarith
  have hz := lt_of_lt_of_le hu hzu
  have hz1 : z ≤ 1 := by dsimp [z]; linarith
  let p : Score := ⟨z,hz.le,hz1⟩
  let o : Score := ⟨0,le_rfl,zero_le_one⟩
  let w := u/z
  have hw : 0 ≤ w := div_nonneg hu.le hz.le
  have hw1 : w ≤ 1 := (div_le_one hz).mpr hzu
  have huw : u ≤ w := (le_div_iff₀ hz).mpr (mul_le_of_le_one_right hu.le hz1)
  have hwz : w*z = u := div_mul_cancel₀ u hz.ne'
  let M := ENNReal.ofReal w • Measure.dirac p + ENNReal.ofReal (1-w) • Measure.dirac o
  let Y := ENNReal.ofReal u • Measure.dirac p
  have sub : Y ≤ M := by
    intro S
    simp only [M,Y,add_apply,smul_apply,smul_eq_mul]
    exact le_add_right (mul_le_mul_left (ENNReal.ofReal_mono huw) _)
  have prob : IsProbabilityMeasure M := by
    constructor
    simp [M, ← ENNReal.ofReal_add hw (sub_nonneg.mpr hw1)]
  have iY (f : Score → ℝ) : (∫ s, f s ∂Y) = u * f p := by
    simp [Y,ENNReal.toReal_ofReal hu.le]
  have iM (f : Score → ℝ) : (∫ s, valS s * f s ∂M) = u * f p := by
    unfold M
    rw [integral_add_measure]
    · simp [integral_smul_measure, ENNReal.toReal_ofReal hw, p,o,valS,← mul_assoc,hwz]
    · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have base : (∫ _ : Score, (1:ℝ) ∂Y) = u := by rw [iY,mul_one]
  let h : Law := {
    m := M, y := Y, sub := sub, prob := prob, u := u, pos := hu, lt := hv, base := base
    gap := 0
    upper := fun f _ => by rw [iY,iM,sub_self]
    attain := ⟨fun _ => 1,⟨measurable_const,fun _ => by norm_num⟩,by rw [iY,iM,sub_self]⟩ }
  have ha : avg h = u := (zeroGap h rfl).1
  have hh : hit h = u * (1-y) := iY valS
  refine ⟨h,rfl,rfl,?_,?_⟩
  · rw [fp,ha,hh,he]
    change (u - u * (1-(1-u)/u*x))/(1-u) = x
    field_simp
    <;> ring
  · rw [fnr,hh]
    change (u-u*(1-y))/u = y
    field_simp
    <;> ring

private theorem twoRates (u x y x' y' : ℝ) (lb : BaseRate u)
    (p : PerfectCalibration u x y) (q : PerfectCalibration u x' y') :
    ∃ (t : ℝ) (h k : Law), 0 < t ∧ h.u = u ∧ k.u = u ∧ h.gap = 0 ∧ k.gap = 0 ∧
      fp h = t*x ∧ fnr h = t*y ∧ fp k = t*x' ∧ fnr k = t*y' := by
  let r := 1 + x + x'
  have hr : 0 < r := by unfold r; linarith [p.1,q.1]
  let t := u / r
  have ht : 0 < t := div_pos lb.1 hr
  have fit (z : ℝ) (hz : z ≤ r) : t*z ≤ u :=
    (mul_le_mul_of_nonneg_left hz ht.le).trans_eq (div_mul_cancel₀ u hr.ne')
  obtain ⟨h,hu,hg,hx,hy⟩ := twoScores u (t*x) (t*y) lb.1 lb.2
    (by rw [p.2.2]; ring) (mul_nonneg ht.le p.1)
    (fit _ (by dsimp [r]; linarith [q.1]))
  obtain ⟨k,ku,kg,kx,ky⟩ := twoScores u (t*x') (t*y') lb.1 lb.2
    (by rw [q.2.2]; ring) (mul_nonneg ht.le q.1)
    (fit _ (by dsimp [r]; linarith [p.1]))
  exact ⟨t,h,k,ht,hu,ku,hg,kg,hx,hy,kx,ky⟩

theorem solution : Audit.A3066.claim_8 ↔ Audit.A3066s8.claim_1 := by
  constructor
  · intro main u a b x y z w hu price p q le
    obtain ⟨t,h,k,pos,hu',ku,hg,kg,hx,hy,kz,kw⟩ := twoRates u x y z w hu p q
    let c : Price := ⟨a,b,price.1,price.2.1,
      price.2.2.imp (lt_of_le_of_ne' price.1) (lt_of_le_of_ne' price.2.1)⟩
    have ch : cost c h = t * CostValue a b x y := by rw [cost,hx,hy]; dsimp [c,CostValue];ring
    have ck : cost c k = t * CostValue a b z w := by rw [cost,kz,kw]; dsimp [c,CostValue];ring
    obtain ⟨⟨one,two⟩,eq⟩ := main h k c (hu'.trans ku.symm) hg kg
      (by rw [ch,ck]; exact mul_le_mul_of_nonneg_left le pos.le)
    rw [hx,kz] at one
    rw [hy,kw] at two
    refine ⟨le_of_mul_le_mul_left one pos, le_of_mul_le_mul_left two pos,?_⟩
    rintro ⟨xz,_⟩
    have same := eq (.inl (by rw [hx,kz,xz]))
    rw [ch,ck] at same
    exact mul_left_cancel₀ pos.ne' same
  · intro main h k c e hg kg le
    have p := rates h hg
    rw [e] at p
    have q := rates k kg
    have co : CostCoeffs c.a c.b := ⟨c.ha,c.hb,c.nz.imp (fun i => i.ne') (fun i => i.ne')⟩
    obtain ⟨one,two,eq⟩ := main k.u c.a c.b (fp h) (fnr h) (fp k) (fnr k)
      ⟨k.pos,k.lt⟩ co p q le
    refine ⟨⟨one,two⟩,fun d => eq ?_⟩
    have slope := div_pos (sub_pos.mpr k.lt) k.pos
    rcases d with x|y
    · exact ⟨x,by rw [p.2.2,q.2.2,x]⟩
    · refine ⟨?_,y⟩
      rw [p.2.2,q.2.2] at y
      exact mul_left_cancel₀ slope.ne' y

end Sub.S3066s8

import Mathlib
import Audit.A3066
import Audit.A3066s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3066s5

open Audit.A3066 Audit.A3066s5 MeasureTheory

theorem ratePair (h : Law) (hg : h.gap = 0) :
    PerfectlyCalibrated h.u (fp h) (fnr h) ∧ 0 ≤ fp h ∧ fp h ≤ h.u := by
  haveI := h.prob
  obtain ⟨ha,he⟩ := zeroGap h hg
  have hp := sub_pos.mpr h.lt
  have hm := h.pos
  refine ⟨?_,?_,?_⟩
  · rw [PerfectlyCalibrated,fnr,fp,ha]
    field_simp
  · have hv : Integrable valS h.m :=
      Integrable.of_bound scoreTest.1.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact scoreTest.2 p)
    have hi : hit h ≤ avg h := integral_mono_measure h.sub
      (Filter.Eventually.of_forall fun p => p.property.1) hv
    exact div_nonneg (sub_nonneg.mpr hi) hp.le
  · have hv := varianceS h
    rw [ha] at hv
    rw [fp,ha,he,div_le_iff₀ hp]
    nlinarith

theorem twoScores (u x y : ℝ) (hu : 0 < u) (hv : u < 1)
    (he : PerfectlyCalibrated u x y) (hx : 0 ≤ x) (hl : x ≤ u) :
    ∃ h : Law, h.u = u ∧ h.gap = 0 ∧ fp h = x ∧ fnr h = y := by
  have h1 := sub_pos.mpr hv
  unfold PerfectlyCalibrated at he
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
    simp only [M,Y,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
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

theorem solution : Audit.A3066.claim_5 ↔ Audit.A3066s5.claim_1 := by
  constructor
  · intro H u x y a b hu hv ha hb hab e hx hl
    obtain ⟨h,hbase,hzero,hx',hy'⟩ := twoScores u x y hu hv e hx hl
    let c : Price := ⟨a,b,ha,hb,hab.imp (lt_of_le_of_ne ha ∘ Ne.symm)
      (lt_of_le_of_ne hb ∘ Ne.symm)⟩
    have bound := (H h c).2 hzero
    unfold cost at bound
    rw [hx',hy',(trivialRates h).1,(trivialRates h).2,hbase] at bound
    exact bound
  · intro H h c
    refine ⟨trivialGap h, fun hg => ?_⟩
    obtain ⟨he,hx,hl⟩ := ratePair h hg
    have hn : c.a ≠ 0 ∨ c.b ≠ 0 := c.nz.imp (fun h => h.ne') (fun h => h.ne')
    unfold cost
    rw [(trivialRates h).1,(trivialRates h).2]
    exact H h.u (fp h) (fnr h) c.a c.b h.pos h.lt c.ha c.hb hn he hx hl

end Sub.S3066s5

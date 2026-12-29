import Mathlib
import Audit.A3066
import Audit.A3066s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3066s6

open Audit.A3066 Audit.A3066s6 MeasureTheory

theorem lawRates (h k : Law) (t : ℝ) (hm : mixS h k t) :
    fp k = (1-t)*fp h + t*h.u ∧ fnr k = (1-t)*fnr h + t*(1-h.u) := by
  obtain ⟨ha,hb⟩ := hm.2.2.2 valS scoreTest
  change avg k = (1-t)*avg h + t*h.u at ha
  change hit k = (1-t)*hit h + t*h.u*h.u at hb
  rw [fp,fnr,ha,hb,hm.2.2.1,fp,fnr]
  have hp := h.pos
  have hu := sub_pos.mpr h.lt
  constructor <;> field_simp <;> ring

theorem groupRates {m : ℕ} (g : Group m) (h : Classifier m) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    falsePositiveRate g (interpolatedClassifier t h (trivialClassifier g) ht ht') =
      (1-t)*falsePositiveRate g h + t*baseRate g ∧
    falseNegativeRate g (interpolatedClassifier t h (trivialClassifier g) ht ht') =
      (1-t)*falseNegativeRate g h + t*(1-baseRate g) := by
  constructor
  · simp only [falsePositiveRate,interpolatedClassifier,trivialClassifier,
      g.negativeExpectation_linear,g.negativeExpectation_constant]
  · have he : (fun x => 1 - ((1-t)*h.val x + t*baseRate g)) =
        fun x => (1-t)*(1-h.val x) + t*(1-baseRate g) := by
      funext x; ring
    simp only [falseNegativeRate,interpolatedClassifier,trivialClassifier,he,
      g.positiveExpectation_linear,g.positiveExpectation_constant]

noncomputable def rateGroup (h : Law) : Group 1 where
  support := Set.univ
  negativeProbability := 1-h.u
  positiveProbability := h.u
  negativeExpectation := fun f => fp h * f (fun _ => 1) + (1-fp h) * f (fun _ => 0)
  positiveExpectation := fun f => fnr h * f (fun _ => 0) + (1-fnr h) * f (fun _ => 1)
  negativeProbability_nonnegative := (sub_pos.mpr h.lt).le
  positiveProbability_nonnegative := h.pos.le
  probabilities_sum := sub_add_cancel _ _
  negativeExpectation_linear := by intros; ring
  positiveExpectation_linear := by intros; ring
  negativeExpectation_constant := by intros; ring
  positiveExpectation_constant := by intros; ring

noncomputable def observe : Classifier 1 := ⟨fun f => if f 0 = 0 then 0 else 1,
  by intro f; by_cases he : f 0 = 0 <;> simp [he]⟩

theorem realized (h : Law) : falsePositiveRate (rateGroup h) observe = fp h ∧
    falseNegativeRate (rateGroup h) observe = fnr h := by
  simp [falsePositiveRate,falseNegativeRate,rateGroup,observe]

theorem makeMix (p : Score) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ k, mixS (fixedS (1/2) (by norm_num) (by norm_num) p) k t := by
  let q : Score := ⟨1/2,by norm_num,by norm_num⟩
  let h := fixedS (1/2) (by norm_num) (by norm_num) p
  let M := ENNReal.ofReal (1-t) • Measure.dirac p + ENNReal.ofReal t • Measure.dirac q
  let Y := ENNReal.ofReal (1/2) • M
  have h1 := sub_nonneg.mpr ht'
  have prob : IsProbabilityMeasure M := by
    constructor
    simp [M,← ENNReal.ofReal_add h1 ht]
  have sub : Y ≤ M := by
    intro S
    unfold Y
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (by norm_num))
  have em (f : Score → ℝ) : (∫ s, f s ∂M) = (1-t)*f p + t*f q := by
    unfold M
    rw [integral_add_measure]
    · simp [ENNReal.toReal_ofReal h1,ENNReal.toReal_ofReal ht]
    · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have ey (f : Score → ℝ) : (∫ s, f s ∂Y) = (1-t)*((1/2)*f p) + t*(1/2)*f q := by
    unfold Y
    rw [integral_smul_measure,em,smul_eq_mul,ENNReal.toReal_ofReal (by norm_num)]
    ring
  have err (f : Score → ℝ) :
      (∫ s, f s ∂Y) - (∫ s, valS s * f s ∂M) =
      (1-t)*((∫ s, f s ∂h.y) - (∫ s, valS s * f s ∂h.m)) := by
    rw [ey,em]
    simp only [h,fixedS,integral_smul_measure,integral_dirac,smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),show valS q = 1/2 from rfl]
    ring
  let k : Law := {
    m := M, y := Y, sub := sub, prob := prob, u := h.u, pos := h.pos, lt := h.lt
    base := by rw [ey]; change _ = 1/2; ring
    gap := (1-t)*h.gap
    upper := fun f hf => by rw [err]; exact mul_le_mul_of_nonneg_left (h.upper f hf) h1
    attain := by
      obtain ⟨f,hf,he⟩ := h.attain
      exact ⟨f,hf,by rw [err,he]⟩ }
  refine ⟨k,ht,ht',rfl,fun f _ => ?_⟩
  change (∫ s, f s ∂M) = _ ∧ (∫ s, f s ∂Y) = _
  rw [em,ey]
  simp only [fixedS,integral_dirac,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)]
  exact ⟨rfl,rfl⟩

theorem lawComponent (H : Audit.A3066.claim_6) (t w : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hw : 0 ≤ w) (p : Score) :
    w * ((1-t)*p.val + t*(1/2)) = (1-t)*(w*p.val) + t*(w*(1/2)) := by
  rcases hw.eq_or_lt with e|hp
  · subst w; simp
  let h := fixedS (1/2) (by norm_num) (by norm_num) p
  let c : Price := ⟨w,0,hw,le_rfl,Or.inl hp⟩
  obtain ⟨k,hm⟩ := makeMix p t ht ht'
  have HH := H h k t c hm
  have hr := (lawRates h k t hm).1
  have he : fp h = p.val := (fixedRates _ _ _ _).1
  unfold Audit.A3066.cost at HH
  rw [hr,(trivialRates h).1,he] at HH
  simpa only [c,show h.u = 1/2 from rfl,zero_mul,add_zero] using HH

theorem transferComponent (H : Audit.A3066.claim_6) (t w : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hw : 0 ≤ w) (x u : ℝ) :
    w * ((1-t)*x + t*u) = (1-t)*(w*x) + t*(w*u) := by
  let D := 2*(|x-u|+1)
  have hpos : 0 < D := by unfold D; positivity
  let r := (x-u)/D + 1/2
  have hr : r ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · have a : -(1/2:ℝ) ≤ (x-u)/D := by
        rw [le_div_iff₀ hpos]; dsimp [D]; linarith [neg_le_abs (x-u)]
      dsimp [r]; linarith
    · have b : (x-u)/D ≤ (1/2:ℝ) := by
        rw [div_le_iff₀ hpos]; dsimp [D]; linarith [le_abs_self (x-u)]
      dsimp [r]; linarith
  have hnorm : w * ((1-t)*r + t*(1/2)) = (1-t)*(w*r) + t*(w*(1/2)) :=
    lawComponent H t w ht ht' hw ⟨r,hr⟩
  have hx : D*r + (u-D/2) = x := by
    dsimp [r]; rw [mul_add,mul_div_cancel₀ _ hpos.ne']; ring
  have interpolateInput (v : ℝ) (ev : D*r+(u-D/2) = v) :
      w*((1-t)*v + t*u) = D * (w * ((1-t)*r + t*(1/2))) + w*(u-D/2) := by
    rw [← ev]; ring
  have interpolatePrice (v : ℝ) (ev : D*r+(u-D/2) = v) :
      (1-t)*(w*v)+t*(w*u) = D * ((1-t)*(w*r) + t*(w*(1/2))) + w*(u-D/2) := by
    rw [← ev]; ring
  rw [interpolateInput x hx, interpolatePrice x hx, hnorm]

theorem solution : Audit.A3066.claim_6 ↔ Audit.A3066s6.claim_1 := by
  constructor
  · intro H m g c h t ht ht'
    obtain ⟨hp,hn⟩ := groupRates g h t ht ht'
    have ep : falsePositiveRate g (trivialClassifier g) = baseRate g :=
      g.negativeExpectation_constant _
    have en : falseNegativeRate g (trivialClassifier g) = 1 - baseRate g :=
      g.positiveExpectation_constant _
    unfold Audit.A3066s6.cost
    rw [hp,hn,ep,en, transferComponent H t c.a ht ht' c.a_nonnegative,
      transferComponent H t c.b ht ht' c.b_nonnegative]
    ring
  · intro H h k t c hm
    let g := rateGroup h
    let d : CostFunction := ⟨c.a,c.b,c.ha,c.hb,c.nz.imp (fun h => h.ne') (fun h => h.ne')⟩
    have ht := hm.1
    have ht' := hm.2.1
    have hh := H 1 g d observe t ht ht'
    obtain ⟨hp,hn⟩ := groupRates g observe t ht ht'
    have ep : falsePositiveRate g (trivialClassifier g) = baseRate g :=
      g.negativeExpectation_constant _
    have en : falseNegativeRate g (trivialClassifier g) = 1-baseRate g :=
      g.positiveExpectation_constant _
    have hr : baseRate g = h.u := rfl
    obtain ⟨hfp,hfn⟩ := lawRates h k t hm
    unfold Audit.A3066s6.cost at hh
    rw [hp,hn,ep,en,hr,(realized h).1,(realized h).2] at hh
    unfold Audit.A3066.cost
    rw [hfp,hfn,(trivialRates h).1,(trivialRates h).2]
    exact hh

end Sub.S3066s6

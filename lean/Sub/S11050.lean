import Audit.A10907
import Audit.A10907s7
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11050

open Audit.A10907 Audit.A10907s7 MeasureTheory ProbabilityTheory Filter
open scoped Real Topology ENNReal NNReal

private noncomputable def riced (a r : ℝ) : ℝ :=
  r * Real.exp (-(r^2+a^2)/2) * besselI0 (a*r)

private theorem angleMass (x : ℝ) :
    (∫ θ in (-π)..π, Real.exp (x * Real.cos θ)) = 2 * π * besselI0 x := by
  let f := fun θ => Real.exp (x * Real.cos θ)
  have hm : Continuous f := by unfold f; fun_prop
  have he : (∫ θ in (-π)..0, f θ) = ∫ θ in (0:ℝ)..π, f θ := by
    simpa only [f,Real.cos_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=π) f).symm
  change (∫ θ in (-π)..π, f θ) = 2 * π * ((∫ θ in (0:ℝ)..π, f θ) / π)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hm.intervalIntegrable (-π) 0) (hm.intervalIntegrable _ π),he]
  have := Real.pi_pos
  field_simp
  ring

private noncomputable def radial (p : ℝ × ℝ) := Real.sqrt (p.1^2 + p.2^2)
private noncomputable abbrev Zpair := (gaussianReal 0 (1/2)).prod (gaussianReal 0 (1/2))

private theorem chooseAngle (x y : ℝ) :
    ∃ t, x = radial (x,y) * Real.cos t ∧ y = radial (x,y) * Real.sin t ∧
      x^2 + y^2 = radial (x,y)^2 := by
  let z := Complex.mk x y
  have he : radial (x,y) = ‖z‖ := by
    rw [Complex.norm_def,Complex.normSq_apply]
    simp [radial,z,pow_two]
  refine ⟨z.arg,?_,?_,(Real.sq_sqrt (by positivity : 0 ≤ x^2+y^2)).symm⟩
  · rw [he, Complex.norm_mul_cos_arg]
  · rw [he, Complex.norm_mul_sin_arg]

private theorem rotateMass (x t : ℝ) :
    (∫ θ in (-π)..π, Real.exp (x * Real.cos (θ-t))) = 2 * π * besselI0 x := by
  let f := fun θ => Real.exp (x * Real.cos θ)
  have hf : Function.Periodic f (2 * π) := Real.cos_periodic.comp (fun a => Real.exp (x*a))
  change (∫ θ in (-π)..π, f (θ-t)) = _
  rw [intervalIntegral.integral_comp_sub_right]
  have ht := hf.intervalIntegral_add_eq (-π-t) (-π)
  rw [show -π-t+2*π = π-t by ring, show -π+2*π = π by ring] at ht
  exact ht.trans (angleMass _)

private theorem rotateDensity (x y a t r θ : ℝ) (hr : 0 < r)
    (hx : x = a * Real.cos t) (hy : y = a * Real.sin t) (hxy : x^2+y^2=a^2) :
    ENNReal.ofReal r * (gaussianPDF x 1 (r*Real.cos θ) * gaussianPDF y 1 (r*Real.sin θ)) =
    ENNReal.ofReal ((r * Real.exp (-(r^2+a^2)/2) / (2*π)) * Real.exp (a*r*Real.cos (θ-t))) := by
  have hs : (r * Real.cos θ-x)^2 + (r * Real.sin θ-y)^2 = (r^2+a^2)-2*a*r*Real.cos (θ-t) := by
    rw [Real.cos_sub]
    linear_combination r^2 * Real.cos_sq_add_sin_sq θ + hxy -
      2*r*Real.cos θ*hx - 2*r*Real.sin θ*hy
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul hr.le]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, Real.mul_self_sqrt (by positivity),
    ← add_div, ← neg_add, hs,
    show -((r^2+a^2)-2*a*r*Real.cos (θ-t))/2 = -(r^2+a^2)/2 + a*r*Real.cos (θ-t) by ring,Real.exp_add]
  ring

private theorem rotatedRice (x y r : ℝ) (hr : 0 < r) :
    (∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal r * (gaussianPDF x 1 (r*Real.cos θ) *
      gaussianPDF y 1 (r*Real.sin θ))) = ENNReal.ofReal (riced (radial (x,y)) r) := by
  let a := radial (x,y)
  obtain ⟨t,hx,hy,hxy⟩ := chooseAngle x y
  let f := fun θ => r * Real.exp (-(r^2+a^2)/2) / (2*π) * Real.exp (a*r*Real.cos (θ-t))
  have hc : Continuous f := by unfold f; fun_prop
  have hi : IntegrableOn f (Set.Ioo (-π) π) := hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hp : 0 ≤ᵐ[volume.restrict (Set.Ioo (-π) π)] f := by
    apply ae_of_all
    intro t
    simp only [Pi.zero_apply, f]
    positivity
  simp_rw [fun θ => rotateDensity x y a t r θ hr hx hy hxy]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
  congr 1
  dsimp only [f,riced]
  rw [intervalIntegral.integral_const_mul,rotateMass]
  have := Real.pi_pos
  unfold a
  field_simp


private theorem smallBall (x y R : ℝ) (hr : 0 ≤ R) :
    ((gaussianReal x 1).prod (gaussianReal y 1)) {z | radial z < R} =
    ENNReal.ofReal (1 - marcum (radial (x,y)) R) := by
  let a := radial (x,y)
  let F := (Set.Iio R).indicator (fun _ => (1:ℝ≥0∞))
  have hm : Measurable F := measurable_const.indicator measurableSet_Iio
  have mr : Measurable radial := by unfold radial; fun_prop
  have eq : 1 - marcum (radial (x,y)) R = ∫ r in (0:ℝ)..R, riced a r := by
    unfold marcum
    rw [sub_sub_cancel]
    rfl
  have hi : Continuous besselI0 := by unfold besselI0; fun_prop
  have hc : Continuous (riced a) := by unfold riced; fun_prop
  have hpos : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 R)] riced a := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr'
    change 0 ≤ riced a r
    have : 0 < r := hr'.1
    unfold riced
    refine mul_nonneg (by positivity) (div_nonneg ?_ Real.pi_pos.le)
    exact intervalIntegral.integral_nonneg Real.pi_pos.le (fun _ _ => (Real.exp_pos _).le)
  have mg := measurable_gaussianPDF x 1
  have mh := measurable_gaussianPDF y 1
  have mS : MeasurableSet {z | radial z < R} := measurableSet_lt mr measurable_const
  rw [eq,intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) hpos]
  have hp : ((gaussianReal x 1).prod (gaussianReal y 1)) {z | radial z < R} =
      ∫⁻ z, F (radial z) ∂(gaussianReal x 1).prod (gaussianReal y 1) := by
    rw [← setLIntegral_one,← lintegral_indicator mS]
    apply lintegral_congr
    intro z
    simp [F,Set.indicator]
  have hI := setLIntegral_indicator (μ := volume) (t:=Set.Ioi (0:ℝ))
      (measurableSet_Iio (a:=R)) (fun r => ENNReal.ofReal (riced a r))
  rw [Set.inter_comm,Set.Ioi_inter_Iio] at hI
  rw [← hI,hp,gaussianReal_of_var_ne_zero x one_ne_zero,
      gaussianReal_of_var_ne_zero y one_ne_zero,prod_withDensity mg mh,
      ← Measure.volume_eq_prod, lintegral_withDensity_eq_lintegral_mul _
        (f := fun z : ℝ × ℝ => gaussianPDF x 1 z.1 * gaussianPDF y 1 z.2)
        (g := fun z => F (radial z)) (by fun_prop) (by fun_prop),
      ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr'
    have hrp : 0 < r := hr'
    have hre (θ : ℝ) : radial (r*Real.cos θ,r*Real.sin θ) = r := by
      simp only [radial, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq,mul_one,Real.sqrt_sq hrp.le]
    simp only [Pi.mul_apply,polarCoord_symm_apply,smul_eq_mul,hre,← mul_assoc]
    by_cases h : r ∈ Set.Iio R
    · simp only [F, Set.indicator_of_mem h, mul_one]
      simpa only [a,mul_assoc] using rotatedRice x y r hrp
    · simp [F,h]
  · apply Measurable.aemeasurable
    simp only [Pi.mul_apply,polarCoord_symm_apply,smul_eq_mul]
    fun_prop

private theorem unitShift (a : ℝ) :
    MeasurePreserving (fun u : ℝ => Real.sqrt 2 * u + a)
      (gaussianReal 0 (1/2)) (gaussianReal a 1) := by
  refine ⟨by fun_prop,?_⟩
  have hs : (NNReal.mk ((Real.sqrt 2)^2) (sq_nonneg _)) * (1/2) = 1 := by
    ext
    simp
  rw [show (fun u : ℝ => Real.sqrt 2 * u + a) =
      (fun u : ℝ => u + a) ∘ (fun u => Real.sqrt 2 * u) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,mul_zero,
    gaussianReal_map_add_const,zero_add]
  rw [hs]


private noncomputable def raw (m : ℝ) (p z : ℝ × ℝ) : ℝ :=
  let c := Real.sqrt (1-m^2)
  radial (c*z.1 + m*p.1,c*z.2 + m*p.2)

private noncomputable def rateScale (m : ℝ) := Real.sqrt (2/(1-m^2))

private theorem radScale (d x y : ℝ) :
    radial (d*x,d*y) = |d| * radial (x,y) := by
  simp only [radial, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

private theorem portMass (m x : ℝ) (p : ℝ × ℝ) (hm : m^2 < 1) :
    Zpair {z | raw m p z < Real.sqrt x} =
      ENNReal.ofReal (1 - marcum (Real.sqrt (2*m^2/(1-m^2))*radial p)
        (rateScale m * Real.sqrt x)) := by
  let d := rateScale m
  have hc := sub_pos.mpr hm
  have hd : 0 < d := by unfold d rateScale; positivity
  have hds : d * Real.sqrt (1-m^2) = Real.sqrt 2 := by
    unfold d rateScale
    rw [Real.sqrt_div (by norm_num),div_mul_cancel₀ _ (by positivity)]
  let a := d*m*p.1
  let b := d*m*p.2
  let E := {z | radial z < d*Real.sqrt x}
  have mE : MeasurableSet E := measurableSet_lt (by unfold radial;fun_prop) measurable_const
  have mp := (unitShift a).prod (unitShift b)
  have he : {z | raw m p z < Real.sqrt x} =
      Prod.map (fun u : ℝ => Real.sqrt 2*u+a) (fun u : ℝ => Real.sqrt 2*u+b) ⁻¹' E := by
    ext z
    have h (x y : ℝ) : Real.sqrt 2*x + d*m*y = d*(Real.sqrt (1-m^2)*x + m*y) := by
      rw [← hds]
      ring
    rcases z with ⟨u,v⟩
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,E,Prod.map,a,b,h,
      radScale,abs_of_pos hd,mul_lt_mul_iff_right₀ hd,raw]
  have hs : radial (a,b) = Real.sqrt (2*m^2/(1-m^2)) * radial p := by
    unfold a b
    rw [radScale]
    have h : 2*m^2/(1-m^2) = (d*m)^2 := by
      rw [mul_pow, show d^2 = 2/(1-m^2) from Real.sq_sqrt (by positivity)]
      ring
    rw [h,Real.sqrt_sq_eq_abs]
  rw [he]
  refine (mp.measure_preimage mE.nullMeasurableSet).trans ?_
  rw [show E = {z | radial z < d * Real.sqrt x} from rfl, smallBall a b _ (by positivity),hs]

private def splitSamples {N : ℕ} (z : Fin N → ℝ × ℝ) : Samples N :=
  fun k => if k.2 then (z k.1).2 else (z k.1).1

private noncomputable abbrev noisePairs (N : ℕ) : Measure (Fin N → ℝ × ℝ) :=
  Measure.pi (fun _ => (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))

private theorem splitLaw (N : ℕ) :
    MeasurePreserving (@splitSamples N) (noisePairs N) (sourceLaw N) := by
  have hm : Measurable (@splitSamples N) := by
    apply Measurable.of_eval
    rintro ⟨i,b⟩
    cases b
    · exact (measurable_pi_apply i).fst
    · exact (measurable_pi_apply i).snd
  refine ⟨hm, Eq.symm ?_⟩
  unfold sourceLaw
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (@splitSamples N) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => (s (i,false)) ×ˢ (s (i,true)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h i
      exact ⟨h (i,false),h (i,true)⟩
    · rintro h ⟨i,b⟩
      cases b
      · exact (h i).1
      · exact (h i).2
  rw [he, noisePairs, Measure.pi_pi, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  simp [Measure.prod_prod, mul_comm]

private theorem ampMeas {n : ℕ} (σ : ℝ) (μ : Fin n → ℝ) :
    Measurable (channelAmp σ μ) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  all_goals
    simp only [channelAmp, Fin.cases_zero, Fin.cases_succ]
    fun_prop

private noncomputable def belowAll {n : ℕ} (σ : ℝ) (μ : Fin n → ℝ)
    (r : Fin (n+1) → ℝ) := (ampLaw σ μ).real {x | ∀ k, x k < r k}

private theorem sameEvent {n : ℕ} (μ : Fin n → ℝ) {σ Θ γ : ℝ}
    (hs : 0 < σ) (hΘ : 0 < Θ) (_hg : 0 ≤ γ) :
    outage σ Θ γ μ = belowAll σ μ (fun _ => Real.sqrt (γ/Θ)) := by
  let S := {x : Fin (n+1) → ℝ | ∀ k, (x k)^2 * Θ < γ}
  let R := {x : Fin (n+1) → ℝ | ∀ k, x k < Real.sqrt (γ/Θ)}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ k, {x | (x k)^2 * Θ < γ} by ext; simp [S]]
    exact MeasurableSet.iInter fun k => measurableSet_lt (by fun_prop) measurable_const
  have hR : MeasurableSet R := by
    rw [show R = ⋂ k, {x | x k < Real.sqrt (γ/Θ)} by ext; simp [R]]
    exact MeasurableSet.iInter fun k => measurableSet_lt (measurable_pi_apply k) measurable_const
  have hpre : (channelAmp σ μ) ⁻¹' S = (channelAmp σ μ) ⁻¹' R := by
    ext z
    simp only [Set.mem_preimage,S,R,Set.mem_ofPred_eq]
    apply forall_congr'
    intro i
    have hx : 0 ≤ channelAmp σ μ z i := mul_nonneg hs.le (Real.sqrt_nonneg _)
    rw [← lt_div_iff₀ hΘ, Real.lt_sqrt hx]
  change ((ampLaw σ μ) S).toReal = ((ampLaw σ μ) R).toReal
  rw [ampLaw,Measure.map_apply (ampMeas _ _) hS, Measure.map_apply (ampMeas _ _) hR,hpre]

private theorem commonCDF {n : ℕ} (σ : ℝ) (μ : Fin n → ℝ)
    (hm : ∀ i, μ i = 1) (r : Fin (n+1) → ℝ) (u : ℝ)
    (hu : ∀ x, x < u ↔ ∀ i, σ*x < r i) :
    belowAll σ μ r = (Zpair {x | radial x < u}).toReal := by
  let S := {x : Fin (n+1) → ℝ | ∀ i, x i < r i}
  have mS : MeasurableSet S := by
    rw [show S = ⋂ i, {x | x i < r i} by ext; simp [S]]
    exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const
  have mB : MeasurableSet {x | radial x < u} :=
    measurableSet_lt (by unfold radial;fun_prop) measurable_const
  have he (z : Fin (n+1) → ℝ × ℝ) (i : Fin (n+1)) :
      channelAmp σ μ (splitSamples z) i = σ * radial (z 0) := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [channelAmp,splitSamples,radial,hm]
  have hep : MeasurePreserving (fun z : Fin (n+1) → ℝ × ℝ => z 0) (noisePairs (n+1)) Zpair :=
    measurePreserving_eval (fun _ : Fin (n+1) =>
      (gaussianReal 0 (1/2)).prod (gaussianReal 0 (1/2))) 0
  have eset : (channelAmp σ μ ∘ splitSamples) ⁻¹' S =
      (fun z : Fin (n+1) → ℝ × ℝ => z 0) ⁻¹' {x | radial x < u} := by
    ext z
    simp only [S,Set.mem_preimage,Set.mem_ofPred,Function.comp_apply,he]
    exact (hu _).symm
  change ((ampLaw σ μ) S).toReal = _
  rw [ampLaw,← (splitLaw (n+1)).map_eq,Measure.map_map (ampMeas _ _) (splitLaw _).measurable,
    Measure.map_apply ((ampMeas _ _).comp (splitLaw _).measurable) mS,eset,
    hep.measure_preimage mB.nullMeasurableSet]

private def jointEvent {n : ℕ} (μ : Fin n → ℝ) (x : ℝ) :
    Set ((ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
  {z | radial z.1 < Real.sqrt x ∧ ∀ i, raw (μ i) z.1 (z.2 i) < Real.sqrt x}

private theorem jointMeas {n : ℕ} (μ : Fin n → ℝ) (x : ℝ) :
    MeasurableSet (jointEvent μ x) := by
  have e : jointEvent μ x = {z | radial z.1 < Real.sqrt x} ∩
      ⋂ i, {z | raw (μ i) z.1 (z.2 i) < Real.sqrt x} := by ext; simp [jointEvent]
  rw [e]
  exact (measurableSet_lt (by unfold radial; fun_prop) measurable_const).inter
    (MeasurableSet.iInter fun i => measurableSet_lt (by unfold raw radial; fun_prop) measurable_const)

private theorem jointMass {n : ℕ} (μ : Fin n → ℝ) {σ Θ γ : ℝ}
    (hs : 0 < σ) (hΘ : 0 < Θ) (hg : 0 ≤ γ) :
    outage σ Θ γ μ = ((Zpair.prod (noisePairs n))
      (jointEvent μ (γ/(σ^2*Θ)))).toReal := by
  let S := {x : Fin (n+1) → ℝ | ∀ i, x i < Real.sqrt (γ/Θ)}
  have mS : MeasurableSet S := by
    rw [show S = ⋂ i, {x | x i < Real.sqrt (γ/Θ)} by ext; simp [S]]
    exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const
  rw [sameEvent μ hs hΘ hg]
  change ((ampLaw σ μ) S).toReal = _
  rw [ampLaw,← (splitLaw (n+1)).map_eq,Measure.map_map (ampMeas _ _) (splitLaw _).measurable,
    Measure.map_apply ((ampMeas _ _).comp (splitLaw _).measurable) mS]
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => Zpair) 0).symm
  have mA := mS.preimage ((ampMeas σ μ).comp (splitLaw _).measurable)
  unfold noisePairs
  rw [← mp.measure_preimage mA.nullMeasurableSet]
  have he : Real.sqrt (γ/Θ) = σ * Real.sqrt (γ/(σ^2*Θ)) := by
    rw [show σ * Real.sqrt (γ/(σ^2*Θ)) = Real.sqrt (σ^2*(γ/(σ^2*Θ))) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]]
    congr 1
    field_simp
  congr 2
  ext z
  simp [Set.mem_preimage, S, he, Function.comp_apply,
    MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.forall_fin_succ,
    jointEvent, raw, radial, channelAmp, splitSamples, mul_lt_mul_iff_right₀ hs]


private noncomputable def low (m x t : ℝ) : ℝ :=
  1 - marcum (Real.sqrt (2*m^2/(1-m^2))*Real.sqrt t) (rateScale m * Real.sqrt x)

private theorem lowCont (m x : ℝ) : Continuous (low m x) := by
  have hi : Continuous modBesselZero := by unfold modBesselZero; fun_prop
  unfold low marcum
  fun_prop

private theorem lowNonneg (m x t : ℝ) : 0 ≤ low m x t := by
  unfold low marcum
  rw [sub_sub_cancel]
  have hd : 0 ≤ rateScale m := Real.sqrt_nonneg _
  apply intervalIntegral.integral_nonneg (by positivity)
  intro r hr
  have hr' : 0 ≤ r := hr.1
  refine mul_nonneg (by positivity) (div_nonneg ?_ Real.pi_pos.le)
  exact intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => (Real.exp_pos _).le

private noncomputable def prior {n : ℕ} (μ : Fin n → ℝ) (x r : ℝ) :=
    (Set.Iio (Real.sqrt x)).indicator
      (fun t : ℝ => ENNReal.ofReal (∏ i : Fin n,low (μ i) x (t^2))) r

private theorem sliceMass {n : ℕ} (μ : Fin n → ℝ) (x : ℝ)
    (hm : ∀ i, μ i ^2 < 1) (p : ℝ × ℝ) :
    noisePairs n (Prod.mk p ⁻¹' jointEvent μ x) = prior μ x (radial p) := by
  by_cases hp : radial p < Real.sqrt x
  · have he : Prod.mk p ⁻¹' jointEvent μ x =
        Set.univ.pi (fun i => {z | raw (μ i) p z < Real.sqrt x}) := by
      ext z
      simp [jointEvent,hp,Set.mem_pi]
    rw [he, noisePairs, Measure.pi_pi, prior,
      Set.indicator_of_mem (show radial p ∈ Set.Iio (Real.sqrt x) from hp),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => lowNonneg _ _ _)]
    apply Finset.prod_congr rfl
    intro i _
    have hp' : 0 ≤ radial p := Real.sqrt_nonneg _
    simpa only [low,Real.sqrt_sq hp'] using portMass (μ i) x p (hm i)
  · have he : Prod.mk p ⁻¹' jointEvent μ x = ∅ := by ext; simp [jointEvent,hp]
    rw [he,measure_empty,prior,Set.indicator_of_notMem hp]


private noncomputable def varHalf (σ : ℝ) : ℝ≥0 :=
  (NNReal.mk (σ^2) (sq_nonneg _)) * (1/2)



private noncomputable def rayFactor (σ r : ℝ) :=
  2*r / σ^2 * Real.exp (-(r^2)/σ^2)

private theorem pairProd (σ : ℝ) (hs : 0 < σ) (u v : ℝ) :
    gaussianPDF 0 (varHalf σ) u * gaussianPDF 0 (varHalf σ) v =
    ENNReal.ofReal ((π * σ^2)⁻¹ * Real.exp (-(u^2+v^2)/σ^2)) := by
  have hv : ((varHalf σ : ℝ≥0) : ℝ) = σ^2 * (1/2) := by simp [varHalf]
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, hv, show 2*π*(σ^2*(1/2)) = π*σ^2 by ring,
    show 2*(σ^2*(1/2)) = σ^2 by ring]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, Real.mul_self_sqrt (by positivity),
    ← add_div, ← neg_add]

private theorem gaussCircle (σ : ℝ) (hs : 0 < σ) (r : ℝ) (hr : 0 < r) (θ : ℝ) :
    radial (r * Real.cos θ,r * Real.sin θ) = r ∧
    ENNReal.ofReal r * (gaussianPDF 0 (varHalf σ) (r * Real.cos θ) *
      gaussianPDF 0 (varHalf σ) (r * Real.sin θ)) =
      ENNReal.ofReal (r * ((π * σ^2)⁻¹ * Real.exp (-(r^2)/σ^2))) := by
  have hi : (r * Real.cos θ)^2 + (r * Real.sin θ)^2 = r^2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  refine ⟨by simp only [radial, hi, Real.sqrt_sq hr.le], ?_⟩
  rw [pairProd σ hs, hi, ENNReal.ofReal_mul hr.le]


private theorem polarDensity (σ : ℝ) (hs : 0 < σ)
    (F : ℝ → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ p, F (radial p) ∂(gaussianReal 0 (varHalf σ)).prod (gaussianReal 0 (varHalf σ))) =
      ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (rayFactor σ r) * F r := by
  have hv : varHalf σ ≠ 0 := by
    have hpos : 0 < ((varHalf σ : ℝ≥0) : ℝ) := by simp only [varHalf,NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]; positivity
    exact ne_of_gt hpos
  let g := gaussianPDF 0 (varHalf σ)
  have mg : Measurable g := measurable_gaussianPDF _ _
  have mr : Measurable radial := by unfold radial; fun_prop
  rw [gaussianReal_of_var_ne_zero _ hv, prod_withDensity mg mg, ← Measure.volume_eq_prod,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun z : ℝ × ℝ => g z.1 * g z.2) (g := fun z => F (radial z))
      (by fun_prop) (by fun_prop),
    ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hp : 0 < r := hr
    have he : (fun θ => ENNReal.ofReal r • ((g (r * Real.cos θ) * g (r * Real.sin θ)) *
        F (radial (r * Real.cos θ, r * Real.sin θ)))) =
        (fun _ : ℝ => ENNReal.ofReal (r * ((π * σ^2)⁻¹ * Real.exp (-(r^2)/σ^2))) * F r) := by
      funext θ
      obtain ⟨e₁,e₂⟩ := gaussCircle σ hs r hp θ
      change ENNReal.ofReal r * (_ * F _) = _
      rw [e₁, ← mul_assoc, e₂]
    change (∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal r • ((g (r * Real.cos θ) * g (r * Real.sin θ)) *
      F (radial (r * Real.cos θ, r * Real.sin θ)))) = _
    rw [he, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, mul_right_comm,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    unfold rayFactor
    have hπ := Real.pi_pos
    field_simp
    ring
  · apply Measurable.aemeasurable
    simp only [polarCoord_symm_apply, Pi.mul_apply, smul_eq_mul]
    fun_prop

private theorem pairRad (σ : ℝ) (hs : 0 < σ)
    (F : ℝ → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ p, F (σ * radial p) ∂(gaussianReal 0 (1/2)).prod (gaussianReal 0 (1/2))) =
      ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (rayFactor σ r) * F r := by
  have mp : MeasurePreserving (fun x : ℝ => σ * x) (gaussianReal 0 (1/2))
      (gaussianReal 0 (varHalf σ)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    rfl
  have mr : Measurable (fun z => F (radial z)) := by unfold radial; fun_prop
  have he := (mp.prod mp).lintegral_comp mr
  have hsc (z : ℝ × ℝ) :
      radial (Prod.map (fun x => σ*x) (fun x => σ*x) z) = σ * radial z := by
    simp only [Prod.map_fst, Prod.map_snd, radial, mul_pow, ← mul_add,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hs.le]
  simp only [hsc] at he
  exact he.trans (polarDensity σ hs F hf)




private theorem integrateJoint {n : ℕ} (μ : Fin n → ℝ) (x : ℝ)
    (hx : 0 ≤ x) (hm : ∀ i, μ i ^2 < 1) :
    ((Zpair.prod (noisePairs n)) (jointEvent μ x)).toReal =
    ∫ t in (0:ℝ)..x, Real.exp (-t) * ∏ i, low (μ i) x t := by
  let f := fun t => Real.exp (-t) * ∏ i, low (μ i) x t
  have hc : Continuous f :=
    (Real.continuous_exp.comp continuous_id.neg).mul
      (continuous_finsetProd _ (fun i _ => lowCont (μ i) x))
  have hpr : Measurable (prior μ x) := by
    apply Measurable.indicator _ measurableSet_Iio
    exact (show Continuous (fun t : ℝ => ∏ i,low (μ i) x (t^2)) from
      continuous_finsetProd _ (fun i _ => (lowCont (μ i) x).comp (continuous_id.pow 2))).measurable.ennreal_ofReal
  have e : (Zpair.prod (noisePairs n)) (jointEvent μ x) =
      ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (rayFactor 1 r) * prior μ x r := by
    rw [Measure.prod_apply (jointMeas _ _), ← pairRad 1 one_pos (prior μ x) hpr]
    exact lintegral_congr fun z => by simpa using sliceMass μ x hm z
  let g := fun r : ℝ => rayFactor 1 r * ∏ i, low (μ i) x (r^2)
  have hc' : Continuous g :=
    (show Continuous (rayFactor 1) by unfold rayFactor; fun_prop).mul
      (continuous_finsetProd _ (fun i _ => (lowCont (μ i) x).comp (continuous_id.pow 2)))
  have hd (t : ℝ) (_ : t ∈ Set.uIcc 0 (Real.sqrt x)) : HasDerivAt (fun r => r^2) (2*t) t := by
    simpa using hasDerivAt_pow 2 t
  have hsub := intervalIntegral.integral_comp_mul_deriv hd (by fun_prop) hc
  have ed : (∫ t in (0:ℝ)..x, f t) = ∫ r in (0:ℝ)..Real.sqrt x, g r := by
    simpa [Real.sq_sqrt hx,Function.comp_def,f,g,rayFactor,mul_assoc,mul_comm,mul_left_comm]
      using hsub.symm
  have nn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 (Real.sqrt x))] g := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r h
    have hp : 0 < r := h.1
    exact mul_nonneg (by unfold rayFactor; positivity) (Finset.prod_nonneg (fun _ _ => lowNonneg _ _ _))
  change _ = ∫ t in (0:ℝ)..x, f t
  rw [e,ed,intervalIntegral.integral_of_le (Real.sqrt_nonneg _),integral_Ioc_eq_integral_Ioo,
      integral_eq_lintegral_of_nonneg_ae nn hc'.aestronglyMeasurable]
  have hI := setLIntegral_indicator (μ := volume) (t:=Set.Ioi (0:ℝ))
      (measurableSet_Iio (a:=Real.sqrt x)) (fun r => ENNReal.ofReal (g r))
  rw [Set.inter_comm,Set.Ioi_inter_Iio] at hI
  rw [← hI]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hp : 0 < r := hr
  by_cases h : r ∈ Set.Iio (Real.sqrt x)
  · simp only [prior,g,Set.indicator_of_mem h,ENNReal.ofReal_mul
      (show 0 ≤ rayFactor 1 r by unfold rayFactor; positivity)]
  · simp [prior,h]


private noncomputable def wallis (n : ℕ) :=
  ∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1) / (2 * i + 2)

private theorem wallisFact (n : ℕ) :
    wallis n = ((2*n).factorial : ℝ) / ((2:ℝ)^(2*n) * (n.factorial : ℝ)^2) := by
  induction n with
  | zero => simp [wallis]
  | succ n ih =>
    have h : wallis (n+1) = wallis n * ((2 * (n : ℝ) + 1) / (2 * n + 2)) :=
      Finset.prod_range_succ _ _
    rw [h, ih, show 2*(n+1) = 2*n+1+1 by omega, pow_succ, pow_succ,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hn := (Nat.cast_pos (α := ℝ)).mpr n.factorial_pos
    field_simp
    ring

private theorem cosWall (n : ℕ) :
    (∫ u in (0:ℝ)..π, Real.cos u ^ (2*n)) = π * wallis n := by
  induction n with
  | zero => simp [wallis]
  | succ n ih =>
    have h : wallis (n+1) = wallis n * ((2 * (n : ℝ) + 1) / (2 * n + 2)) :=
      Finset.prod_range_succ _ _
    rw [show 2*(n+1) = 2*n+2 by omega, integral_cos_pow, ih, h, Real.sin_pi, Real.sin_zero]
    push_cast
    ring

private theorem average (x : ℝ) (f : ℝ → ℝ) (s : ℕ → ℝ) (p : ℝ → ℝ)
    (hf : Continuous f) (hb : ∀ u, |f u| ≤ 1) (hs : ∀ n, |s n| = 1)
    (hm : ∀ n : ℕ, (∫ u in (0:ℝ)..π, f u ^ (2*n)) = π * wallis n)
    (hp : ∀ w, HasSum (fun n : ℕ => s n * w ^ (2*n) / ((2*n).factorial : ℝ)) (p w)) :
    (∫ u in (0:ℝ)..π, p (x * f u)) / π =
      ∑' n : ℕ, s n * (x/2)^(2*n) / (n.factorial : ℝ)^2 := by
  let F : ℕ → ℝ → ℝ := fun n u => s n * (x * f u) ^ (2*n) / ((2*n).factorial : ℝ)
  have H : HasSum (fun n => ∫ u in (0:ℝ)..π, F n u) (∫ u in (0:ℝ)..π, p (x * f u)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (F := F)
      (fun n _ => |x|^(2*n) / ((2*n).factorial : ℝ))
    · intro n
      exact ((continuous_const.mul ((continuous_const.mul hf).pow _)).div_const _).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun u _ => by
        simp only [F, Real.norm_eq_abs, abs_div, abs_mul, hs, one_mul, abs_pow, Nat.abs_cast]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) (hb u)
    · exact Eventually.of_forall fun _ _ => (Real.hasSum_cosh |x|).summable
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun u _ => hp (x * f u)
  rw [← H.tsum_eq, ← tsum_div_const]
  apply tsum_congr
  intro n
  have he : F n = fun u => (s n * x^(2*n) / ((2*n).factorial : ℝ)) * f u ^ (2*n) := by
    ext
    simp only [F,mul_pow]
    ring
  rw [he, intervalIntegral.integral_const_mul, hm n, wallisFact, div_pow]
  have hn := (Nat.cast_pos (α := ℝ)).mpr n.factorial_pos
  have hm' := (Nat.cast_pos (α := ℝ)).mpr (2*n).factorial_pos
  have hpi := Real.pi_pos
  field_simp

private theorem sameBessel (x : ℝ) : besselZero x = ordinaryZero x :=
  average x Real.sin (fun n => (-1)^n) Real.cos Real.continuous_sin Real.abs_sin_le_one
    (by intro n; simp) integral_sin_pow_even Real.hasSum_cos

private theorem atZero : besselZero 0 = 1 := by
  simp [besselZero, Real.pi_ne_zero]

private theorem smallJ (x : ℝ) (hx : 0 < x) : besselZero x ^ 2 < 1 := by
  let f := fun t => Real.cos (x * Real.sin t)
  have hc : Continuous f := by unfold f; fun_prop
  have hl : -π < (∫ u in (0:ℝ)..π, f u) := by
    have hu : (∫ _u in (0:ℝ)..π, (-1:ℝ)) < ∫ u in (0:ℝ)..π, f u := by
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        Real.pi_pos continuousOn_const hc.continuousOn (fun t _ => Real.neg_one_le_cos _)
      exact ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, by norm_num [f]⟩
    simpa using hu
  have hr : (∫ u in (0:ℝ)..π, f u) < π := by
    have hu : (∫ u in (0:ℝ)..π, f u) < ∫ _u in (0:ℝ)..π, (1:ℝ) := by
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        Real.pi_pos hc.continuousOn continuousOn_const (fun t _ => Real.cos_le_one _)
      let a := min 1 (π / x)
      have ha : 0 < a := lt_min one_pos (by positivity)
      have hb : a ≤ 1 := min_le_left _ _
      have hd := (le_div_iff₀ hx).mp (show a ≤ π / x from min_le_right _ _)
      refine ⟨Real.arcsin a, ⟨Real.arcsin_nonneg.mpr ha.le,
        (Real.arcsin_le_pi_div_two a).trans (by linarith [Real.pi_pos])⟩, ?_⟩
      simp only [f, Real.sin_arcsin (by linarith : (-1:ℝ) ≤ a) hb]
      have hz := Real.strictAntiOn_cos
        (show (0:ℝ) ∈ Set.Icc (0:ℝ) π from ⟨le_rfl, Real.pi_pos.le⟩)
        (show x*a ∈ Set.Icc (0:ℝ) π from ⟨(mul_pos hx ha).le, by linarith⟩) (mul_pos hx ha)
      simpa using hz
    simpa using hu
  have l : -1 < besselZero x := (lt_div_iff₀ Real.pi_pos).mpr (by rw [neg_one_mul]; exact hl)
  have r : besselZero x < 1 := (div_lt_iff₀ Real.pi_pos).mpr (by rw [one_mul]; exact hr)
  nlinarith


private theorem samePort (n : ℕ) (W : ℝ) (i : Fin (n+1)) :
    portCoeff W i.succ = portCorr (n+1) W i := by
  simp only [portCorr, portCoeff, Fin.succ_ne_zero, ite_false, Fin.val_succ, Nat.cast_add,
    Nat.cast_one, sameBessel]
  congr 1
  ring

private theorem corrRange (n : ℕ) {W : ℝ} (hW : 0 < W) (i : Fin (n+1)) :
    portCorr (n+1) W i ^ 2 < 1 := by
  apply smallJ
  positivity

private theorem riceAngle (a r θ : ℝ) (hr : 0 < r) :
    ENNReal.ofReal r * (gaussianPDF a 1 (r*Real.cos θ) * gaussianPDF 0 1 (r*Real.sin θ)) =
    ENNReal.ofReal ((r * Real.exp (-(r^2+a^2)/2) / (2*π)) * Real.exp (a*r*Real.cos θ)) := by
  have hs : (r * Real.cos θ-a)^2 + (r * Real.sin θ)^2 = (r^2+a^2)-2*a*r*Real.cos θ := by
    nlinarith [congrArg (fun z => r^2*z) (Real.cos_sq_add_sin_sq θ)]
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul hr.le]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, Real.mul_self_sqrt (by positivity),
    ← add_div, ← neg_add, hs,
    show -((r^2+a^2)-2*a*r*Real.cos θ)/2 = -(r^2+a^2)/2 + a*r*Real.cos θ by ring,Real.exp_add]
  ring

private theorem ricePart (a r : ℝ) (hr : 0 < r) :
    (∫⁻ θ in Set.Ioo (-π) π, ENNReal.ofReal r * (gaussianPDF a 1 (r*Real.cos θ) *
      gaussianPDF 0 1 (r*Real.sin θ))) = ENNReal.ofReal (riced a r) := by
  let f := fun θ => r * Real.exp (-(r^2+a^2)/2) / (2*π) * Real.exp (a*r*Real.cos θ)
  have hc : Continuous f := by unfold f; fun_prop
  have hi : IntegrableOn f (Set.Ioo (-π) π) := hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hp : 0 ≤ᵐ[volume.restrict (Set.Ioo (-π) π)] f := by
    apply ae_of_all
    intro t
    simp only [Pi.zero_apply, f]
    positivity
  simp_rw [fun θ => riceAngle a r θ hr]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
  congr 1
  dsimp only [f,riced]
  rw [intervalIntegral.integral_const_mul,angleMass]
  have := Real.pi_pos
  field_simp

private theorem fullRice (a : ℝ) :
    (∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (riced a r)) = 1 := by
  have mg := measurable_gaussianPDF a 1
  have mh := measurable_gaussianPDF 0 1
  have h : (∫⁻ _p, (1:ℝ≥0∞) ∂(gaussianReal a 1).prod (gaussianReal 0 1)) = 1 := by
    simp
  refine Eq.trans ?_ h
  symm
  rw [gaussianReal_of_var_ne_zero a one_ne_zero,
      gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity mg mh,
      ← Measure.volume_eq_prod, lintegral_withDensity_eq_lintegral_mul _
        (f := fun z : ℝ × ℝ => gaussianPDF a 1 z.1 * gaussianPDF 0 1 z.2)
        (g := fun _ => (1:ℝ≥0∞)) (by fun_prop) measurable_const,
      ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [Pi.mul_apply,mul_one,polarCoord_symm_apply,smul_eq_mul]
    exact ricePart a r hr
  · apply Measurable.aemeasurable
    simp only [polarCoord_symm_apply, Pi.mul_apply, smul_eq_mul]
    fun_prop

private theorem riceMass (a : ℝ) :
    (∫ r in Set.Ioi (0:ℝ), riced a r) = 1 := by
  have hi : Continuous besselI0 := by
    unfold besselI0
    fun_prop
  have hc : Continuous (riced a) := by unfold riced; fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] riced a := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    change 0 ≤ r * Real.exp (-(r^2+a^2)/2) * besselI0 (a*r)
    have hp : 0 < r := hr
    refine mul_nonneg (by positivity) (div_nonneg ?_ Real.pi_pos.le)
    exact intervalIntegral.integral_nonneg Real.pi_pos.le (fun _ _ => (Real.exp_pos _).le)
  rw [integral_eq_lintegral_of_nonneg_ae hn hc.aestronglyMeasurable,fullRice,ENNReal.toReal_one]

private theorem marcumConn (a b : ℝ) (hb : 0 ≤ b) :
    marcum a b = marcumOne a b := by
  have hi : IntegrableOn (riced a) (Set.Ioi (0:ℝ)) := by
    by_contra hn
    have hh := riceMass a
    rw [integral_undef hn] at hh
    exact zero_ne_one hh
  have h := riceMass a
  have hd : Disjoint (Set.Ioc 0 b) (Set.Ioi b) :=
    Set.disjoint_left.mpr (fun _ ha hb' => not_lt.mpr ha.2 hb')
  rw [← Set.Ioc_union_Ioi_eq_Ioi hb, setIntegral_union hd measurableSet_Ioi
    (hi.mono_set Set.Ioc_subset_Ioi_self) (hi.mono_set (Set.Ioi_subset_Ioi hb)),
    ← intervalIntegral.integral_of_le hb] at h
  change 1 - (∫ x in (0:ℝ)..b, riced a x) = ∫ x in Set.Ioi b, riced a x
  exact sub_eq_iff_eq_add'.mpr h.symm


private theorem zeroWidth {n : ℕ} (μ : Fin n → ℝ)
    (hm : ∀ i, μ i = 1) {σ Θ γ : ℝ}
    (hs : 0 < σ) (hΘ : 0 < Θ) (hg : 0 ≤ γ) :
    outage σ Θ γ μ = (Zpair {z | radial z < Real.sqrt (γ/(σ^2*Θ))}).toReal := by
  let q := γ/(σ^2*Θ)
  have hu : Real.sqrt q = Real.sqrt (γ/Θ) / σ := by
    rw [show q = γ/Θ/σ^2 by unfold q; field_simp,
      Real.sqrt_div (div_nonneg hg hΘ.le),Real.sqrt_sq hs.le]
  have hx (x : ℝ) : x < Real.sqrt q ↔ ∀ _ : Fin (n+1), σ*x < Real.sqrt (γ/Θ) := by
    rw [hu,lt_div_iff₀ hs,mul_comm]
    exact ⟨fun h _ => h,fun h => h 0⟩
  exact (sameEvent μ hs hΘ hg).trans (commonCDF σ μ hm _ _ hx)

private theorem translateTerm {m : ℝ} (x t : ℝ) (hm : m^2 < 1) :
    condBelow m t (Real.sqrt x) = 1-portTail m x t := by
  rw [condBelow,ite_eq_right hm.ne,portTail,marcumConn]
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem translateOutage {n : ℕ} (μ : Fin n → ℝ) (hm : ∀ i, μ i ^2 < 1)
    {σ Θ γ : ℝ} (hs : 0 < σ) (hΘ : 0 < Θ) (hg : 0 ≤ γ) :
    outage σ Θ γ μ = risk μ (γ/(σ^2*Θ)) := by
  rw [jointMass μ hs hΘ hg, integrateJoint μ _ (by positivity) hm]
  have he (i : Fin n) (x t : ℝ) : low (μ i) x t = 1-portTail (μ i) x t := by
    rw [← translateTerm x t (hm i),condBelow, ite_eq_right (hm i).ne]
    rfl
  simp only [risk,he]



private theorem changeModel (n : ℕ) {W σ Θ γ : ℝ} (hw : 0 < W)
    (hs : 0 < σ) (hΘ : 0 < Θ) (hg : 0 ≤ γ) :
    let μ := portCorr (n+1) W
    let q := γ / (σ^2*Θ)
    let old := fun i : Fin n => μ i.castSucc
    (outage σ Θ γ old - outage σ Θ γ μ =
      ∫ t in (0:ℝ)..q, Real.exp (-t) *
        (1 - condBelow (μ (Fin.last n)) t (Real.sqrt q)) *
        ∏ i, condBelow (old i) t (Real.sqrt q)) ↔
    (risk old q - risk μ q =
      ∫ t in (0:ℝ)..q, Real.exp (-t) * portTail (μ (Fin.last n)) q t *
        ∏ i, (1 - portTail (old i) q t)) := by
  intro μ q old
  have hc : ∀ i, μ i ^2 < 1 := corrRange n hw
  have hc' : ∀ i, old i ^2 < 1 := fun i => hc i.castSucc
  rw [translateOutage old hc' hs hΘ hg, translateOutage μ hc hs hΘ hg]
  have et (t : ℝ) (i : Fin n) : condBelow (old i) t (Real.sqrt q) =
      1 - portTail (old i) q t := translateTerm q t (hc' i)
  have el (t : ℝ) : condBelow (μ (Fin.last n)) t (Real.sqrt q) =
      1 - portTail (μ (Fin.last n)) q t := translateTerm q t (hc _)
  simp only [et,el,sub_sub_cancel]
  rfl

theorem solution : Audit.A10907.claim_7 ↔ Audit.A10907s7.claim_1 := by
  constructor
  · intro h n W x hw hx
    have d := (changeModel n hw (σ:=1) (Θ:=1) one_pos one_pos hx).mp
      (h n W 1 1 x hw.le one_pos one_pos hx)
    dsimp only
    simpa only [samePort, one_pow, mul_one,div_one] using d
  · intro h n W σ Θ γ hw hs hΘ hg
    by_cases hW : W = 0
    · intro μ q old
      have hc (i : Fin (n+1)) : μ i = 1 := by simp [μ,portCorr,hW,atZero]
      have hq : 0 ≤ q := by unfold q; positivity
      rw [zeroWidth old (fun i => hc i.castSucc) hs hΘ hg,zeroWidth μ hc hs hΘ hg,
        sub_self,intervalIntegral.integral_of_le hq,integral_Ioc_eq_integral_Ioo]
      symm
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      have lt : Real.sqrt t < Real.sqrt q := Real.sqrt_lt_sqrt ht.1.le ht.2
      simp [condBelow,hc,lt]
    have hp := lt_of_le_of_ne hw (Ne.symm hW)
    apply (changeModel n hp hs hΘ hg).mpr
    have a := h n W (γ / (σ^2 * Θ)) hp (by positivity)
    dsimp only at a
    simpa only [samePort] using a

end Sub.S11050

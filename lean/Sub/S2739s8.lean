import Mathlib
import Audit.A2739
import Audit.A2739s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2739s8

open MeasureTheory Audit.A2739 Audit.A2739s8
open scoped NNReal ComplexConjugate ComplexOrder
universe u v w z

-- A copy of the complex field at the scalar level required by the other statement.
private noncomputable abbrev lifted : RCLike (ULift.{v} ℂ) := by
  classical
  letI : NormedField (ULift.{v} ℂ) :=
    { dist_eq := fun x y => NormedField.dist_eq x.down y.down
      norm_mul := fun x y => norm_mul x.down y.down }
  letI : DenselyNormedField (ULift.{v} ℂ) :=
    { lt_norm_lt := by
        intro x y hx h
        obtain ⟨a,ha⟩ := DenselyNormedField.lt_norm_lt (α := ℂ) x y hx h
        exact ⟨ULift.up a,ha⟩ }
  letI : StarRing (ULift.{v} ℂ) := {
    star := fun z => ULift.up (star z.down)
    star_involutive := fun x => congrArg ULift.up (star_star x.down)
    star_mul := fun x y => congrArg ULift.up (star_mul x.down y.down)
    star_add := fun x y => congrArg ULift.up (star_add x.down y.down) }
  let r : ULift.{v} ℂ →+ ℝ := ⟨⟨fun x => x.down.re,rfl⟩,fun x y => rfl⟩
  let i : ULift.{v} ℂ →+ ℝ := ⟨⟨fun x => x.down.im,rfl⟩,fun x y => rfl⟩
  exact {
    re := r
    im := i
    I := ULift.up Complex.I
    I_re_ax := rfl
    I_mul_I_ax := Or.inr (congrArg ULift.up Complex.I_mul_I)
    re_add_im_ax := fun x => congrArg ULift.up (Complex.re_add_im x.down)
    ofReal_re_ax := fun _ => rfl
    ofReal_im_ax := fun _ => rfl
    mul_re_ax := fun _ _ => rfl
    mul_im_ax := fun _ _ => rfl
    conj_re_ax := fun _ => rfl
    conj_im_ax := fun _ => rfl
    conj_I_ax := congrArg ULift.up Complex.conj_I
    norm_sq_eq_def_ax := fun z => RCLike.norm_sq_eq_def_ax z.down
    mul_im_I_ax := fun z => mul_one _
    le_iff_re_im := by intro x y;exact RCLike.le_iff_re_im (z := x.down) (w := y.down) }

private noncomputable def canon {K : Type*} [RCLike K] (z : K) : ℂ :=
  ⟨RCLike.re z,RCLike.im z⟩

private theorem canonNorm {K : Type*} [RCLike K] (x : K) : ‖canon x‖ = ‖x‖ := by
  have e : ‖canon x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [RCLike.norm_sq_eq_def_ax (canon x),RCLike.norm_sq_eq_def_ax x]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

private noncomputable def embedC (K : Type*) [RCLike K] : K →ₗᵢ[ℝ] ℂ where
  toFun := canon
  map_add' := by intro x y; apply Complex.ext <;> simp [canon]
  map_smul' := by intro t x; apply Complex.ext <;> simp [canon,RCLike.smul_re,RCLike.smul_im]
  norm_map' := canonNorm


private def compProp {T K : Type*} [MeasurableSpace T] [RCLike K] (μ : Measure T)
    (a A : K) (f g : T → K) : Prop :=
  let x := ∫ t, ‖f t‖^2 ∂μ
  let y := ∫ t, ‖g t‖^2 ∂μ
  let c := ∫ t, f t * star (g t) ∂μ
  let d := ∫ t, RCLike.re ((A*g t-f t) * (star (f t)-star a*star (g t))) ∂μ
  let e := ∫ t, ‖f t - ((a+A)/2)*g t‖^2 ∂μ
  (0 ≤ d ↔ e ≤ 1/4 * ‖A-a‖^2 * y) ∧
  (0 ≤ d → 0 ≤ x*y - ‖c‖^2 ∧ x*y - ‖c‖^2 ≤ 1/4 * ‖A-a‖^2 * y^2)

private def TestLaw : Prop :=
  ∀ (T : Type u) (K : Type v) [MeasurableSpace T] [RCLike K]
    (μ : Measure T) (a A : K) (f g : T → K),
      MemLp f 2 μ → MemLp g 2 μ → compProp μ a A f g

private theorem pullMem {T X K F : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [RCLike K] [RCLike F] {μ : Measure T} (p : T → X) (hp : AEMeasurable p μ)
    (j : K →ₗᵢ[ℝ] F) (w : X → F) (hw : Continuous w)
    {f : T → K} (hf : MemLp f 2 μ) (he : ∀ t, w (p t) = j (f t)) :
    MemLp w 2 (μ.map p) := by
  apply (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mpr
  apply (integrable_map_measure (hw.norm.pow 2).aestronglyMeasurable hp).mpr
  simpa only [Function.comp_def,Pi.pow_apply,he,j.norm_map] using
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf


private theorem transport {T X K F : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [RCLike K] [RCLike F] {μ : Measure T} {p : T → X} (hp : AEMeasurable p μ)
    (j : K →ₗᵢ[ℝ] F)
    (jm : ∀ a b, j (a*b) = j a * j b)
    (jc : ∀ a, j (star a) = star (j a))
    (jr : ∀ a, RCLike.re (j a) = RCLike.re a)
    (a A : K) (f g : T → K) (U V : X → F) (hu : Continuous U) (hv : Continuous V)
    (fu : ∀ t, U (p t) = j (f t)) (gv : ∀ t, V (p t) = j (g t))
    (ht : compProp (μ.map p) (j a) (j A) U V) : compProp μ a A f g := by
  have half : (j a + j A)/2 = j ((a+A)/2) := by
    have h (x : K) : x / 2 = (1/2 : ℝ) • x := by
      rw [RCLike.real_smul_eq_coe_mul]
      push_cast
      ring
    rw [h,map_smul,map_add,RCLike.real_smul_eq_coe_mul]
    push_cast
    ring
  have cross : (∫ x, U x * star (V x) ∂μ.map p) =
      j (∫ t, f t * star (g t) ∂μ) := by
    rw [integral_map hp (f := fun x => U x * star (V x)) (hu.mul hv.star).aestronglyMeasurable,← j.integral_comp_comm]
    simp only [fu,gv,← jc,← jm]
  have cond : (∫ x, RCLike.re ((j A*V x-U x)*(star (U x)-star (j a)*star (V x))) ∂μ.map p) =
      ∫ t, RCLike.re ((A*g t-f t)*(star (f t)-star a*star (g t))) ∂μ := by
    rw [integral_map hp (f := fun x => RCLike.re ((j A*V x-U x)*(star (U x)-star (j a)*star (V x))))
      (RCLike.continuous_re.comp (((continuous_const.mul hv).sub hu).mul
      (hu.star.sub (continuous_const.mul hv.star)))).aestronglyMeasurable]
    simp only [Function.comp_def,fu,gv,← jc,← jm,← map_sub,jr]
  have normf : (∫ x, ‖U x‖^2 ∂μ.map p) = ∫ t, ‖f t‖^2 ∂μ := by
    rw [integral_map hp (f := fun x => ‖U x‖^2) (hu.norm.pow 2).aestronglyMeasurable]
    simp only [fu, j.norm_map, Pi.pow_apply]
  have normg : (∫ x, ‖V x‖^2 ∂μ.map p) = ∫ t, ‖g t‖^2 ∂μ := by
    rw [integral_map hp (f := fun x => ‖V x‖^2) (hv.norm.pow 2).aestronglyMeasurable]
    simp only [gv, j.norm_map, Pi.pow_apply]
  have err : (∫ x, ‖U x - ((j a+j A)/2)*V x‖^2 ∂μ.map p) =
      ∫ t, ‖f t - ((a+A)/2)*g t‖^2 ∂μ := by
    rw [integral_map hp (f := fun x => ‖U x - ((j a + j A)/2)*V x‖^2) ((hu.sub (continuous_const.mul hv)).norm.pow 2).aestronglyMeasurable]
    simp only [fu,gv,half,← jm,← map_sub, j.norm_map, Pi.pow_apply]
  simpa only [compProp, normf,normg,cross,cond,err,← map_sub,j.norm_map] using ht


-- The joint law of f and g is carried by a pair of complex numbers. The two projections
-- preserve the norms and the complex inner product, including non-discrete measures.
private theorem across (h : TestLaw.{u,v}) : TestLaw.{w,z} := by
  intro T K _ _ μ a A f g hf hg
  let X := ULift.{u} (ℂ × ℂ)
  let F := ULift.{v} ℂ
  letI : RCLike F := lifted
  let j : K →ₗᵢ[ℝ] F :=
    { toFun := fun x => ULift.up (canon x)
      map_add' := fun x y => congrArg ULift.up (map_add (embedC K) x y)
      map_smul' := fun r x => congrArg ULift.up (map_smul (embedC K) r x)
      norm_map' := canonNorm }
  have jm (x y : K) : j (x*y) = j x * j y := by
    apply ULift.ext
    change canon (x*y) = canon x * canon y
    exact Complex.ext (RCLike.mul_re x y) (RCLike.mul_im x y)
  have jc (x : K) : j (star x) = star (j x) := by
    apply ULift.ext
    change canon (star x) = star (canon x)
    rw [RCLike.star_def (K := K)]
    exact Complex.ext (RCLike.conj_re x) (RCLike.conj_im x)
  let p : T → X := fun t => ULift.up (canon (f t),canon (g t))
  have hp : AEMeasurable p μ := by
    have xf := (embedC K).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
    have xg := (embedC K).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable
    exact measurable_up.comp_aemeasurable (xf.prodMk xg).aemeasurable
  let U : X → F := fun x => ULift.up x.down.1
  let V : X → F := fun x => ULift.up x.down.2
  have hu : Continuous U := continuous_uliftUp.comp (continuous_fst.comp continuous_uliftDown)
  have hv : Continuous V := continuous_uliftUp.comp (continuous_snd.comp continuous_uliftDown)
  refine transport hp j jm jc (fun _ => rfl) a A f g U V hu hv (fun _ => rfl) (fun _ => rfl)
    (h X F (μ.map p) (j a) (j A) U V ?_ ?_)
  · exact pullMem p hp j U hu hf (fun _ => rfl)
  · exact pullMem p hp j V hv hg (fun _ => rfl)


private theorem weighted {X K : Type*} [MeasurableSpace X] [RCLike K]
    {μ : Measure X} {ρ : X → NNReal} (hρ : Measurable ρ)
    {f : X → K} (hf : inLrho2 μ ρ f) :
    MemLp f 2 (μ.withDensity (fun x => ↑(ρ x))) := by
  have hm := AEStronglyMeasurable.mono_ac
    (withDensity_absolutelyContinuous μ (fun x => ↑(ρ x))) hf.1
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (integrable_withDensity_iff_integrable_coe_smul hρ).mpr
  simpa only [smul_eq_mul] using hf.2

private theorem unitWeight {X K : Type*} [MeasurableSpace X] [RCLike K]
    {μ : Measure X} {f : X → K} (hf : MemLp f 2 μ) :
    inLrho2 μ (fun _ => 1) f := by
  refine ⟨hf.aestronglyMeasurable,?_⟩
  simpa only [NNReal.coe_one,one_mul] using
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private theorem fromA (h : Audit.A2739.claim_8) : TestLaw.{0,0} := by
  intro T K _ _ μ a A f g hf hg
  have e : auditWeight μ (fun _ => 1) = μ := by
    unfold auditWeight
    simp only [ENNReal.coe_one]
    exact withDensity_one
  have out := h K T μ (fun _ => 1) measurable_const a A f g
    (by rw [e]; exact hf) (by rw [e]; exact hg)
  rw [e] at out
  simpa only [compProp,auditNumericBounds,auditNormSq,auditCross,auditCond,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,map_sub,map_mul,starRingEnd_apply] using out

private theorem fromB (h : Audit.A2739s8.claim_1.{u,v}) : TestLaw.{u,v} := by
  intro T K _ _ μ a A f g hf hg
  obtain ⟨e,x,_⟩ := h μ (fun _ => 1) measurable_const A a f g (unitWeight hf) (unitWeight hg)
  simp only [firstCondition,secondCondition,weightedInequality,weightedInner,weightedSqNorm,
    NNReal.coe_one,one_mul,one_smul] at e x
  exact ⟨e,x⟩

theorem solution : Audit.A2739.claim_8 ↔ Audit.A2739s8.claim_1.{u,v} := by
  constructor
  · intro h Ω K _ _ μ ρ hρ A a f g hf hg
    have law : TestLaw.{u,v} := across (fromA h)
    have b := law Ω K (μ.withDensity (fun x => ↑(ρ x))) a A f g (weighted hρ hf) (weighted hρ hg)
    simp only [compProp,integral_withDensity_eq_integral_smul hρ, NNReal.smul_def,smul_eq_mul] at b
    exact ⟨b.1,b.2,b.2 ∘ b.1.mpr⟩
  · intro h K _ Ω _ μ ρ _ a A f g hf hg
    have law : TestLaw.{0,0} := across (fromB h)
    have b := law Ω K (auditWeight μ ρ) a A f g hf hg
    simpa only [compProp,auditNumericBounds,auditNormSq,auditCross,auditCond,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,map_sub,map_mul,starRingEnd_apply] using b

end Sub.S2739s8

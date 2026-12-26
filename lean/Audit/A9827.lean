import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9827

open Filter MeasureTheory Set Real
open scoped Topology Real BigOperators

noncomputable def bh (x : ℝ) := 1 / (exp x - 1)
noncomputable def ih (x : ℝ) := if x = 0 then 0 else bh (1 / x)
theorem pow_exp_bound {a t u : ℝ} (k : ℕ) (ha : 0 < a) (ht : a ≤ t) (hu : 0 < u) :
    u^k * exp (-t*u) ≤ (k.factorial : ℝ) / a^k := by
  have hh := (pow_div_factorial_le_exp (a*u) (mul_pos ha hu).le k).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hu.le))
  rw [mul_pow] at hh
  rw [neg_mul,exp_neg,← div_eq_mul_inv]
  have hh' := (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp hh
  rw [div_le_div_iff₀ (exp_pos _) (by positivity),mul_comm,mul_comm (k.factorial:ℝ)]
  exact hh'

def completelyR (g : ℝ → ℝ) :=
  ∀ (k : ℕ) (t : ℝ), 0 < t → DifferentiableAt ℝ (iteratedDeriv k g) t ∧
    0 ≤ (-1:ℝ)^k * iteratedDeriv k g t

def hasLaplaceR (g : ℝ → ℝ) (σ : Measure ℝ) :=
  ∀ t : ℝ, 0 < t → Integrable (fun u => exp (-t*u)) σ ∧ g t = ∫ u, exp (-t*u) ∂σ

theorem supported_decay {g : ℝ → ℝ} {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 < u)
    (he : hasLaplaceR g σ) : Tendsto g atTop (𝓝 0) := by
  have hl := tendsto_integral_filter_of_dominated_convergence
    (F := fun (t u : ℝ) => exp (-t*u)) (f := fun _ => (0:ℝ)) (l := atTop)
    (fun u => exp (-1*u)) (by
      exact Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop)) (by
      filter_upwards [eventually_ge_atTop 1] with t ht
      filter_upwards [hs] with u hu
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) hu.le))
    (he 1 one_pos).1 (by
      filter_upwards [hs] with u hu
      have hx := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hu))
      simpa [Function.comp_def,neg_mul] using hx)
  rw [integral_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht using (he _ ht).2.symm

-- Literal open-measure paraphrase after (6.1). Tested separately with the constant 1.
def printedOpenSupport : Prop :=
  ∀ f : ℝ → ℝ, completelyR f ↔ ∃ σ : Measure ℝ, (∀ᵐ u ∂σ, 0 < u) ∧ hasLaplaceR f σ

theorem refute_printedOpenSupport : ¬ printedOpenSupport := by
  intro he
  have hf : completelyR (fun _ => 1) := by
    intro k t _
    have hz : iteratedDeriv k (fun _ : ℝ => (1:ℝ)) = fun _ => if k = 0 then 1 else 0 := by
      ext x
      rw [iteratedDeriv_const]
    rw [hz]
    refine ⟨differentiableAt_const _,?_⟩
    by_cases hk : k = 0 <;> simp [hk]
  obtain ⟨σ,hs,hg⟩ := (he _).mp hf
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (supported_decay hs hg))

noncomputable def cmD (f : ℝ → ℝ) (k : ℕ) (t : ℝ) := (-1:ℝ)^k * iteratedDeriv k f t
noncomputable def cmTaylor (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (s : ℝ) :=
  ∑ k ∈ Finset.range (n+1), cmD f k s * (s-x)^k / k.factorial

theorem cmD_deriv {f : ℝ → ℝ} (hf : completelyR f) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (cmD f k) (-cmD f (k+1) s) s := by
  have hd := (hf k s hs).1.hasDerivAt.const_mul ((-1:ℝ)^k)
  unfold cmD
  simpa [iteratedDeriv_succ,pow_succ] using hd

theorem cmTaylor_at {f : ℝ → ℝ} (x : ℝ) (n : ℕ) : cmTaylor f x n x = f x := by
  rw [cmTaylor,Finset.sum_range_succ']
  simp [cmD]

theorem cmTaylor_nonneg {f : ℝ → ℝ} (hf : completelyR f)
    {x s : ℝ} (hx : 0 < x) (hxs : x ≤ s) (n : ℕ) : 0 ≤ cmTaylor f x n s :=
  Finset.sum_nonneg fun k _ => div_nonneg (mul_nonneg (hf k s (hx.trans_le hxs)).2
    (pow_nonneg (sub_nonneg.mpr hxs) _)) (Nat.cast_nonneg _)

theorem cmTaylor_deriv {f : ℝ → ℝ} (hf : completelyR f) (x : ℝ) (n : ℕ)
    {s : ℝ} (hs : 0 < s) : HasDerivAt (cmTaylor f x n)
      (-(cmD f (n+1) s * (s-x)^n / n.factorial)) s := by
  induction n with
  | zero =>
    unfold cmTaylor
    simpa using cmD_deriv hf 0 hs
  | succ n ih =>
    have he : cmTaylor f x (n+1) = fun u => cmTaylor f x n u +
        cmD f (n+1) u * (u-x)^(n+1) / ((n+1).factorial:ℝ) := by
      ext u
      rw [cmTaylor,Finset.sum_range_succ,cmTaylor]
    rw [he]
    have hd := ((cmD_deriv hf (n+1) hs).mul
      (((hasDerivAt_id' s).sub_const x).pow (n+1))).div_const ((n+1).factorial:ℝ)
    convert (ih.add hd) using 1
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Pi.pow_apply,
      Nat.add_sub_cancel]
    field_simp
    ring

theorem cmTaylor_le {f : ℝ → ℝ} (hf : completelyR f)
    {x s : ℝ} (hx : 0 < x) (hxs : x ≤ s) (n : ℕ) : cmTaylor f x n s ≤ f x := by
  have hd (u : ℝ) (hu : x ≤ u) := cmTaylor_deriv hf x n (hx.trans_le hu)
  have hm : AntitoneOn (cmTaylor f x n) (Ici x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    intro u hu
    have hu' : x ≤ u := interior_subset hu
    rw [(hd u hu').deriv]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (hf _ _ (hx.trans_le hu')).2
      (pow_nonneg (sub_nonneg.mpr hu') _)) (Nat.cast_nonneg _))
  exact (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxs) hxs).trans_eq (cmTaylor_at x n)

theorem cmTaylor_gap {f : ℝ → ℝ} (hf : completelyR f)
    {x s : ℝ} (hx : 0 < x) (hxs : x ≤ s) (n : ℕ) :
    f x - cmTaylor f x n s ≤ ((s-x)/(s-x/2))^n * f (x/2) := by
  let r := (s-x)/(s-x/2)
  have ha := half_pos hx
  have hb := half_lt_self hx
  have hc : 0 < s-x/2 := by linarith
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hxs) hc.le
  have hgap (u : ℝ) (hu : x ≤ u) (hus : u ≤ s) : u-x ≤ r*(u-x/2) := by
    rw [show r = (s-x)/(s-x/2) from rfl,div_mul_eq_mul_div,le_div_iff₀ hc]
    nlinarith
  let g := fun u => cmTaylor f x n u - r^n * cmTaylor f (x/2) n u
  have hd (u : ℝ) (hu : x ≤ u) := (cmTaylor_deriv hf x n (hx.trans_le hu)).sub
    ((cmTaylor_deriv hf (x/2) n (hx.trans_le hu)).const_mul (r^n))
  have hm : MonotoneOn g (Icc x s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
    · exact fun u hu => (hd u (interior_subset hu).1).differentiableAt.differentiableWithinAt
    intro u hu
    obtain ⟨hu1,hu2⟩ := mem_Icc.mp (interior_subset hu)
    have hp := pow_le_pow_left₀ (sub_nonneg.mpr hu1) (hgap u hu1 hu2) n
    rw [mul_pow] at hp
    have hr' := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (show 0 ≤ cmD f (n+1) u from (hf _ _ (hx.trans_le hu1)).2))
      (Nat.cast_nonneg n.factorial (α := ℝ))
    change 0 ≤ deriv (cmTaylor f x n - fun z => r^n * cmTaylor f (x/2) n z) u
    rw [(hd u hu1).deriv]
    simp only [div_eq_mul_inv] at hr' ⊢
    linarith
  have hh := hm (left_mem_Icc.mpr hxs) (right_mem_Icc.mpr hxs) hxs
  simp only [g,cmTaylor_at] at hh
  have hj := mul_le_mul_of_nonneg_left (cmTaylor_le hf ha hb.le n) (pow_nonneg hr n)
  have hk := mul_nonneg (pow_nonneg hr n) (cmTaylor_nonneg hf ha (hb.le.trans hxs) n)
  change _ ≤ r^n * _
  linarith

theorem cmTaylor_sum {f : ℝ → ℝ} (hf : completelyR f)
    {x s : ℝ} (hx : 0 < x) (hxs : x ≤ s) :
    HasSum (fun k : ℕ => cmD f k s * (s-x)^k / k.factorial) (f x) := by
  have hh (k : ℕ) : 0 ≤ cmD f k s * (s-x)^k / k.factorial :=
    div_nonneg (mul_nonneg (hf k s (hx.trans_le hxs)).2
      (pow_nonneg (sub_nonneg.mpr hxs) _)) (Nat.cast_nonneg _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hh,← tendsto_add_atTop_iff_nat 1]
  have hd : 0 < s-x/2 := by linarith
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (sub_nonneg.mpr hxs) hd.le)
    ((div_lt_one hd).mpr (by linarith))
  have hl := (hr.mul_const (f (x/2))).const_sub (f x)
  rw [zero_mul,sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => sub_le_comm.mp (cmTaylor_gap hf hx hxs n)) (cmTaylor_le hf hx hxs)

noncomputable def meshR (n : ℕ) : ℝ := (n:ℝ)+1
noncomputable def offsetR (a : ℝ) (n : ℕ) :=
  meshR n - meshR n * exp (-a/meshR n)
noncomputable def coeffR (f : ℝ → ℝ) (a : ℝ) (n k : ℕ) :=
  cmD f k (meshR n) * (meshR n * exp (-a/meshR n))^k / k.factorial

theorem mesh_pos (n : ℕ) : 0 < meshR n := by unfold meshR; positivity

noncomputable def atomR (n k : ℕ) : Icc (0:ℝ) 1 :=
  ⟨exp (-(k:ℝ)/meshR n),(exp_pos _).le,
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (mesh_pos n).le)⟩

theorem offset_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < offsetR a n := by
  have hh := mesh_pos n
  exact sub_pos.mpr (mul_lt_of_lt_one_right hh
    (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hh)))

theorem offset_limit (a : ℝ) : Tendsto (offsetR a) atTop (𝓝 a) := by
  have hh : Tendsto meshR atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul (-a)).exp).tendsto_slope_zero_right
  have ht := (hd.comp (tendsto_inv_atTop_nhdsGT_zero.comp hh)).neg
  simp only [Function.comp_def,smul_eq_mul,zero_add,mul_zero,exp_zero,one_mul,mul_one,
    inv_inv,neg_neg] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [offsetR,div_eq_mul_inv]
  ring

theorem coeff_nn {f : ℝ → ℝ} (hf : completelyR f) (a : ℝ) (n k : ℕ) :
    0 ≤ coeffR f a n k :=
  div_nonneg (mul_nonneg (hf _ _ (mesh_pos n)).2
    (pow_nonneg (mul_pos (mesh_pos n) (exp_pos _)).le _)) (Nat.cast_nonneg _)

theorem coeff_sum {f : ℝ → ℝ} (hf : completelyR f) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    HasSum (coeffR f a n) (f (offsetR a n)) := by
  have he : offsetR a n ≤ meshR n := sub_le_self _ (mul_pos (mesh_pos n) (exp_pos _)).le
  refine (cmTaylor_sum hf (offset_pos ha n) he).congr_fun ?_
  intro k
  rw [coeffR,offsetR,sub_sub_cancel]

theorem coeff_tilt (f : ℝ → ℝ) (a b : ℝ) (n k : ℕ) :
    coeffR f a n k * (atomR n k : ℝ)^(b-a) = coeffR f b n k := by
  simp only [coeffR,atomR,← Real.exp_mul,mul_pow,← exp_nat_mul]
  rw [div_mul_eq_mul_div,mul_assoc, mul_assoc (meshR n ^ k),← Real.exp_add]
  rw [show (k:ℝ)*(-a/meshR n) + (-(k:ℝ)/meshR n)*(b-a) = (k:ℝ)*(-b/meshR n) by ring]

abbrev UnitR := ↥(Icc (0:ℝ) 1)

noncomputable def discreteR (f : ℝ → ℝ) (a : ℝ) (n : ℕ) : Measure UnitR :=
  Measure.sum (fun k => ENNReal.ofReal (coeffR f a n k) • Measure.dirac (atomR n k))

theorem discrete_mass {f : ℝ → ℝ} (hf : completelyR f) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    discreteR f a n univ = ENNReal.ofReal (f (offsetR a n)) := by
  rw [discreteR,Measure.sum_apply _ MeasurableSet.univ,
    ← (coeff_sum hf ha n).tsum_eq,ENNReal.ofReal_tsum_of_nonneg
      (coeff_nn hf _ n) (coeff_sum hf ha n).summable]
  simp

noncomputable def finiteR {f : ℝ → ℝ} (hf : completelyR f) {a : ℝ} (ha : 0 < a)
    (n : ℕ) : FiniteMeasure UnitR :=
  ⟨discreteR f a n,⟨by rw [discrete_mass hf ha n];exact ENNReal.ofReal_lt_top⟩⟩

theorem discrete_integral {f : ℝ → ℝ} (hf : completelyR f) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (g : BoundedContinuousFunction UnitR ℝ) :
    (∫ x, g x ∂(finiteR hf ha n : Measure UnitR)) =
      ∑' k, coeffR f a n k * g (atomR n k) := by
  have hi := g.integrable (finiteR hf ha n : Measure UnitR)
  change Integrable g (Measure.sum (fun k => ENNReal.ofReal (coeffR f a n k) •
    Measure.dirac (atomR n k))) at hi
  refine (integral_sum_measure hi).trans ?_
  apply tsum_congr
  intro k
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (coeff_nn hf a n k),smul_eq_mul]

noncomputable def ulR := Ultrafilter.of (atTop : Filter ℕ)

theorem offset_f_lim {f : ℝ → ℝ} (hf : completelyR f) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => f (offsetR a n)) atTop (𝓝 (f a)) := by
  have hc : ContinuousAt f a := by simpa using (hf 0 a ha).1.continuousAt
  exact hc.tendsto.comp (offset_limit a)

theorem finiteR_limit {f : ℝ → ℝ} (hf : completelyR f) {a : ℝ} (ha : 0 < a) :
    ∃ μ : FiniteMeasure UnitR, Tendsto (finiteR hf ha) (ulR : Filter ℕ) (𝓝 μ) := by
  have hK := isCompact_setOfPred_finiteMeasure_le_of_compactSpace UnitR (f a + 1).toNNReal
  have hh := (offset_f_lim hf ha).eventually_lt_const (lt_add_one (f a))
  have hle : (↑(Ultrafilter.map (finiteR hf ha) ulR) : Filter (FiniteMeasure UnitR)) ≤
      𝓟 {μ : FiniteMeasure UnitR | μ.mass ≤ (f a + 1).toNNReal} := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    apply (Ultrafilter.of_le (atTop : Filter ℕ))
    filter_upwards [hh] with n hn
    change (finiteR hf ha n).mass ≤ (f a + 1).toNNReal
    rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass]
    change discreteR f a n univ ≤ _
    rw [discrete_mass hf ha n]
    exact ENNReal.ofReal_le_ofReal hn.le
  obtain ⟨μ,_,hm⟩ := hK.ultrafilter_le_nhds _ hle
  rw [Ultrafilter.coe_map] at hm
  exact ⟨μ,hm⟩

noncomputable def weightedBy {α : Type} [MeasurableSpace α] (μ : Measure α) (W : α → ℝ) :=
  μ.withDensity (fun x => ((W x).toNNReal : ENNReal))

theorem weighted_int {α : Type} [MeasurableSpace α] {μ : Measure α} {W : α → ℝ}
    (hm : Measurable W) (hp : ∀ x, 0 ≤ W x) (g : α → ℝ) :
    Integrable g (weightedBy μ W) ↔ Integrable (fun x => W x * g x) μ := by
  rw [weightedBy,integrable_withDensity_iff_integrable_coe_smul hm.real_toNNReal]
  simp only [smul_eq_mul,Real.coe_toNNReal _ (hp _)]

theorem weighted_val {α : Type} [MeasurableSpace α] {μ : Measure α} {W : α → ℝ}
    (hm : Measurable W) (hp : ∀ x, 0 ≤ W x) (g : α → ℝ) :
    (∫ x, g x ∂weightedBy μ W) = ∫ x, W x * g x ∂μ := by
  rw [weightedBy,integral_withDensity_eq_integral_smul hm.real_toNNReal]
  apply integral_congr_ae
  filter_upwards with x
  change ((W x).toNNReal : ℝ) * g x = _
  rw [Real.coe_toNNReal _ (hp x)]

theorem weighted_finite {α : Type} [MeasurableSpace α] {μ : Measure α} {W : α → ℝ}
    (hm : Measurable W) (hp : ∀ x, 0 ≤ W x) (hi : Integrable W μ) :
    IsFiniteMeasure (weightedBy μ W) := by
  have h : Integrable (fun _ => (1:ℝ)) (weightedBy μ W) := by
    rw [weighted_int hm hp]
    simpa using hi
  exact (integrable_const_iff.mp h).resolve_left one_ne_zero

noncomputable def testPower {a b : ℝ} (hab : a < b) : BoundedContinuousFunction UnitR ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x : UnitR => (x:ℝ)^(b-a), continuous_subtype_val.rpow_const
      (fun _ => .inr (sub_nonneg.mpr hab.le))⟩

theorem power_nn {a b : ℝ} (hab : a < b) (x : UnitR) :
    0 ≤ testPower hab x := rpow_nonneg x.property.1 _

theorem test_moment {f : ℝ → ℝ} (hf : completelyR f) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {μ : FiniteMeasure UnitR} (hl : Tendsto (finiteR hf ha) (ulR : Filter ℕ) (𝓝 μ)) :
    (∫ x, testPower hab x ∂(μ : Measure UnitR)) = f b := by
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hl (testPower hab)
  have he := (offset_f_lim hf (ha.trans hab)).mono_left (Ultrafilter.of_le atTop)
  apply tendsto_nhds_unique ht
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [discrete_integral hf ha,← (coeff_sum hf (ha.trans hab) n).tsum_eq]
  exact tsum_congr fun k => (coeff_tilt f a b n k).symm

theorem tilt_eq {f : ℝ → ℝ} (hf : completelyR f) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a < b) {μ ν : FiniteMeasure UnitR}
    (hl : Tendsto (finiteR hf ha) (ulR : Filter ℕ) (𝓝 μ))
    (hl' : Tendsto (finiteR hf hb) (ulR : Filter ℕ) (𝓝 ν)) :
    (ν : Measure UnitR) = weightedBy (μ : Measure UnitR) (testPower hab) := by
  have hm := (testPower hab).continuous.measurable
  have := weighted_finite hm (power_nn hab) ((testPower hab).integrable (μ : Measure UnitR))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [weighted_val hm (power_nn hab)]
  have hx := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hl (testPower hab * g)
  have hy := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hl' g
  apply tendsto_nhds_unique hy
  refine hx.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [discrete_integral hf ha,discrete_integral hf hb]
  apply tsum_congr
  intro k
  rw [mul_apply,← mul_assoc]
  exact congrArg (fun z => z * g (atomR n k)) (coeff_tilt f a b n k)

noncomputable def logAxis (x : UnitR) := if (x:ℝ) = 0 then 0 else -log (x:ℝ)
noncomputable def unweight (x : UnitR) := if (x:ℝ) = 0 then 0 else (x:ℝ)⁻¹

theorem logAxis_meas : Measurable logAxis := by
  unfold logAxis
  exact Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const)
    measurable_const (by fun_prop)
theorem unweight_meas : Measurable unweight := by
  unfold unweight
  exact Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const)
    measurable_const (by fun_prop)
theorem unweight_nn (x : UnitR) : 0 ≤ unweight x := by
  unfold unweight
  split
  · exact le_rfl
  exact inv_nonneg.mpr x.property.1

theorem weight_cancel {a t : ℝ} (ha : a < 1) (ht : a < t) :
    (fun x : UnitR => testPower ha x * (unweight x * exp (-t * logAxis x))) = testPower ht := by
  ext x
  change (x:ℝ)^(1-a) * (unweight x * exp (-t*logAxis x)) = (x:ℝ)^(t-a)
  rcases x.property.1.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (sub_pos.mpr ha).ne',Real.zero_rpow (sub_pos.mpr ht).ne',zero_mul]
  rw [unweight,ite_eq_right h.ne',logAxis,ite_eq_right h.ne',neg_mul_neg,mul_comm t,← Real.rpow_def_of_pos h,
    ← Real.rpow_neg_one,← Real.rpow_add h,← Real.rpow_add h]
  congr 1
  ring

theorem widder_forward {f : ℝ → ℝ} (hf : completelyR f) :
    ∃ σ : Measure ℝ, (∀ᵐ u ∂σ, 0 ≤ u) ∧ hasLaplaceR f σ := by
  obtain ⟨μ,hμ⟩ := finiteR_limit hf one_pos
  refine ⟨(weightedBy (μ : Measure UnitR) unweight).map logAxis,?_,?_⟩
  · apply (ae_map_iff logAxis_meas.aemeasurable measurableSet_Ici).mpr
    filter_upwards with x
    change 0 ≤ logAxis x
    unfold logAxis
    split
    · exact le_rfl
    exact neg_nonneg.mpr (log_nonpos x.property.1 x.property.2)
  intro t ht
  let a := min t 1 / 2
  have ha : 0 < a := half_pos (lt_min ht one_pos)
  have hab : a < 1 := (half_lt_self (lt_min ht one_pos)).trans_le (min_le_right _ _)
  have hat : a < t := (half_lt_self (lt_min ht one_pos)).trans_le (min_le_left _ _)
  obtain ⟨ν,hν⟩ := finiteR_limit hf ha
  have he := tilt_eq hf ha one_pos hab hν hμ
  have hm := (testPower hab).continuous.measurable
  have hg : Measurable (fun u : ℝ => exp (-t*u)) := by fun_prop
  rw [integrable_map_measure hg.aestronglyMeasurable logAxis_meas.aemeasurable,
    integral_map logAxis_meas.aemeasurable hg.aestronglyMeasurable,
    weighted_int unweight_meas unweight_nn,weighted_val unweight_meas unweight_nn,he,
    weighted_int hm (power_nn hab),weighted_val hm (power_nn hab)]
  simp only [Function.comp_def]
  rw [weight_cancel hab hat]
  exact ⟨(testPower hat).integrable _, (test_moment hf ha hat hν).symm⟩

noncomputable def lapT (k : ℕ) (t u : ℝ) := u^k * exp (-t*u)
noncomputable def lapM (σ : Measure ℝ) (k : ℕ) (t : ℝ) := ∫ u, lapT k t u ∂σ

theorem lapT_nonneg (k : ℕ) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ lapT k t u :=
  mul_nonneg (pow_nonneg hu _) (exp_pos _).le

theorem lapT_bound {s a u : ℝ} (ha : 0 < a) (hs : 2*a ≤ s) (hu : 0 ≤ u) (k : ℕ) :
    ‖lapT k s u‖ ≤ ((k.factorial:ℝ)/a^k)*exp (-a*u) := by
  rw [Real.norm_of_nonneg (lapT_nonneg k s hu),lapT]
  rcases hu.eq_or_lt with rfl|hp
  · cases k with
    | zero => simp
    | succ k => simp; positivity
  have hh := mul_le_mul_of_nonneg_right
    (pow_exp_bound k ha (by linarith : a ≤ s-a) hp) (exp_pos (-a*u)).le
  rwa [mul_assoc,← exp_add,show -(s-a)*u + -a*u = -s*u by ring] at hh

theorem lapT_int {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun u => exp (-t*u)) σ)
    (k : ℕ) {t : ℝ} (ht : 0 < t) : Integrable (lapT k t) σ := by
  refine ((hi (t/2) (half_pos ht)).const_mul ((k.factorial:ℝ)/(t/2)^k)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold lapT
    fun_prop
  filter_upwards [hs] with u hu using lapT_bound (half_pos ht) (by linarith) hu k

theorem lapM_deriv {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun u => exp (-t*u)) σ)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lapM σ k) (-lapM σ (k+1) t) t := by
  have ha : 0 < t/4 := by positivity
  have hm (j : ℕ) (s : ℝ) : Measurable (lapT j s) := by unfold lapT; fun_prop
  unfold lapM
  rw [← integral_neg]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := lapT k)
    (F' := fun s u => -lapT (k+1) s u) (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun s => (hm _ s).aestronglyMeasurable)
    (lapT_int hs hi k ht) (hm (k+1) t).neg.aestronglyMeasurable _
    ((hi _ ha).const_mul (((k+1).factorial:ℝ)/(t/4)^(k+1))) _).2
  · filter_upwards [hs] with u hu
    intro s hst
    rw [norm_neg]
    exact lapT_bound ha (by linarith [mem_Ioi.mp hst]) hu _
  filter_upwards with u
  intro s _
  convert ((((hasDerivAt_id' s).neg.mul_const u).exp).const_mul (u^k)) using 1 <;> try rfl
  simp only [lapT,pow_succ,Pi.neg_apply]
  ring

theorem lapM_iter {σ : Measure ℝ} {g : ℝ → ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun u => exp (-t*u)) σ)
    (he : ∀ t, 0 < t → g t = lapM σ 0 t) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k g t = (-1:ℝ)^k * lapM σ k t ∧
    HasDerivAt (iteratedDeriv k g) ((-1:ℝ)^(k+1) * lapM σ (k+1) t) t := by
  induction k generalizing t with
  | zero =>
    refine ⟨by simp [he t ht],?_⟩
    simp only [iteratedDeriv_zero,Nat.zero_add,pow_one,neg_one_mul]
    apply (lapM_deriv hs hi 0 ht).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with s hp using he s hp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    refine ⟨(ih ht).2.deriv,?_⟩
    rw [pow_succ (-1:ℝ) (k+1),mul_assoc,neg_one_mul]
    apply ((lapM_deriv hs hi (k+1) ht).const_mul ((-1:ℝ)^(k+1))).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with s hp using (ih hp).2.deriv

-- [REPAIR] Include any mass at s = 0 in (6.1), in contrast to the open interval
-- in the following sentence. There is no finiteness assumption on the whole measure.
def closedSupportRepresentation : Prop :=
  ∀ f : ℝ → ℝ, completelyR f ↔ ∃ σ : Measure ℝ, (∀ᵐ u ∂σ, 0 ≤ u) ∧ hasLaplaceR f σ

theorem prove_closedSupportRepresentation : closedSupportRepresentation := by
  intro f
  refine ⟨widder_forward,?_⟩
  rintro ⟨σ,hs,hg⟩ k t ht
  have he (s : ℝ) (hp : 0 < s) : f s = lapM σ 0 s := by
    simp [lapM,lapT,(hg s hp).2]
  obtain ⟨hv,hd⟩ := lapM_iter hs (fun t ht => (hg t ht).1) he k ht
  refine ⟨hd.differentiableAt,?_⟩
  rw [hv,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  apply integral_nonneg_of_ae
  filter_upwards [hs] with u hu using lapT_nonneg k t hu

theorem integral_atom_limit {f : ℝ → ℝ} {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (he : hasLaplaceR f σ) :
    Tendsto f atTop (𝓝 (∫ u, ({0} : Set ℝ).indicator (fun v => exp (-1*v)) u ∂σ)) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun (t u : ℝ) => exp (-t*u))
    (f := ({0} : Set ℝ).indicator (fun v => exp (-1*v))) (l := atTop)
    (fun u => exp (-1*u)) (by
      exact Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop)) (by
      filter_upwards [eventually_ge_atTop 1] with t ht
      filter_upwards [hs] with u hu
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) hu))
    (he 1 one_pos).1 (by
      filter_upwards [hs] with u hu
      rcases hu.eq_or_lt with rfl|hu
      · simp
      have hx := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hu))
      simpa [Function.comp_def,neg_mul,hu.ne'] using hx)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht using (he _ ht).2.symm

theorem laplace_zero_limit {f : ℝ → ℝ} {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (he : hasLaplaceR f σ) : Tendsto f atTop (𝓝 (σ.real {0})) := by
  have h := integral_atom_limit hs he
  rw [integral_indicator (measurableSet_singleton _), Measure.restrict_singleton,
    integral_smul_measure, integral_dirac] at h
  simpa [Measure.real] using h

theorem laplace_atom_iff {f : ℝ → ℝ} {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (he : hasLaplaceR f σ) : Tendsto f atTop (𝓝 0) ↔ (∀ᵐ u ∂σ, 0 < u) := by
  refine ⟨fun h => ?_, fun h => supported_decay h he⟩
  have hi := (he 1 one_pos).1.indicator (measurableSet_singleton (0 : ℝ))
  have hn : 0 ≤ ({0} : Set ℝ).indicator (fun v => exp (-1*v)) := by
    intro u
    exact Set.indicator_nonneg (fun x _ => (exp_pos _).le) _
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp
    (tendsto_nhds_unique (integral_atom_limit hs he) h)
  filter_upwards [hs,hz] with u hu hv
  rcases hu.eq_or_lt with rfl|hpos
  · simp at hv
  exact hpos

theorem laplace_mass_iff {f : ℝ → ℝ} {σ : Measure ℝ} (hs : ∀ᵐ u ∂σ, 0 ≤ u)
    (he : hasLaplaceR f σ) : Tendsto f atTop (𝓝 0) ↔ σ {0} = 0 := by
  rw [laplace_atom_iff hs he]
  constructor
  · intro h
    have hn : ∀ᵐ u ∂σ, u ≠ 0 := h.mono (fun _ hx => hx.ne')
    simpa only [ae_iff,not_not,Set.ofPred_eq_eq_singleton] using hn
  intro hz
  have hn : ∀ᵐ u ∂σ, u ≠ 0 := by
    simpa only [ae_iff,not_not,Set.ofPred_eq_eq_singleton] using hz
  filter_upwards [hs, hn] with u hu hne using lt_of_le_of_ne hu (Ne.symm hne)

theorem open_laplace_exact (f : ℝ → ℝ) :
    (∃ σ : Measure ℝ, (∀ᵐ u ∂σ, 0 < u) ∧ hasLaplaceR f σ) ↔
    completelyR f ∧ Tendsto f atTop (𝓝 0) := by
  constructor
  · rintro ⟨σ,hs,he⟩
    exact ⟨(prove_closedSupportRepresentation f).mpr ⟨σ,hs.mono (fun _ h => h.le),he⟩, supported_decay hs he⟩
  rintro ⟨hc,hl⟩
  obtain ⟨σ,hs,he⟩ := (prove_closedSupportRepresentation f).mp hc
  exact ⟨σ,(laplace_atom_iff hs he).mp hl,he⟩

-- [REPAIR] Section 6.1, equation (6.1) and its restatement.
-- For the integral starting at 0 allow an atom at 0. For strictly positive s,
-- the exact additional condition is decay of f at infinity. Both are proved here.
-- Nondecreasing integrator means a positive Stieltjes measure. The equality
-- and integrability in hasLaplaceR are required separately at every t > 0.
def claim_1 : Prop :=
  ∀ f : ℝ → ℝ,
    (completelyR f ↔ ∃ σ : Measure ℝ, (∀ᵐ s ∂σ, 0 ≤ s) ∧ hasLaplaceR f σ) ∧
    (completelyR f ∧ Tendsto f atTop (𝓝 0) ↔
      ∃ σ : Measure ℝ, (∀ᵐ s ∂σ, 0 < s) ∧ hasLaplaceR f σ)

theorem prove_claim_1 : claim_1 :=
  fun f => ⟨prove_closedSupportRepresentation f, (open_laplace_exact f).symm⟩

end Audit.A9827

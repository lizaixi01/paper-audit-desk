import Mathlib
import Audit.A10232
import Audit.A10232s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s32

open MeasureTheory ProbabilityTheory Matrix

private lemma stdGaussian_eq_gaussianReal :
    Audit.A10232s32.stdGaussian = gaussianReal 0 1 := by
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)]
  unfold Audit.A10232s32.stdGaussian
  refine congrArg (volume.withDensity) (funext fun x => ?_)
  unfold gaussianPDF gaussianPDFReal Audit.A10232s32.phi
  simp

private lemma gaussianVector_eq_noise (n : ℕ) :
    Audit.A10232s32.gaussianVector n = Audit.A10232.noise n 1 := by
  unfold Audit.A10232s32.gaussianVector Audit.A10232.noise
  congr 1; funext _
  simpa using stdGaussian_eq_gaussianReal

private lemma measurable_dot {n : ℕ} (v : Fin n → ℝ) :
    Measurable (fun z : Fin n → ℝ => ∑ i : Fin n, v i * z i) := by
  have : ∀ s : Finset (Fin n), Continuous (fun z : Fin n → ℝ => ∑ i ∈ s, v i * z i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_apply a)).add ih
  exact (this Finset.univ).measurable

private lemma charFun_gaussian_proj {n : ℕ} (v : Fin n → ℝ) (hv : ∑ i : Fin n, v i ^ 2 = 1) :
    (Audit.A10232.noise n 1).map (fun z : Fin n → ℝ => ∑ i : Fin n, v i * z i) =
      gaussianReal 0 1 := by
  have h1 : Audit.A10232.noise n 1 = Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) 1) := by
    unfold Audit.A10232.noise
    congr 1; funext _; simp
  rw [h1]
  have hmeas : Measurable (fun z : Fin n → ℝ => ∑ i : Fin n, v i * z i) := measurable_dot v
  apply Measure.ext_of_charFun
  funext t
  have hcont_exp : Continuous (fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)) :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  rw [charFun_apply_real, integral_map hmeas.aemeasurable hcont_exp.aestronglyMeasurable]
  have hcf_rhs : charFun (gaussianReal 0 1) t = Complex.exp (-(↑t : ℂ) ^ 2 / 2) := by
    rw [charFun_gaussianReal]
    apply congrArg Complex.exp
    push_cast; ring
  rw [hcf_rhs]
  have hexp_eq : ∀ z : Fin n → ℝ,
      Complex.exp (↑t * ↑(∑ i : Fin n, v i * z i) * Complex.I) =
      ∏ i : Fin n, Complex.exp (↑(t * v i) * ↑(z i) * Complex.I) := by
    intro z
    rw [← Complex.exp_sum]
    apply congrArg Complex.exp
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul, Complex.ofReal_mul]; ring
  have hprod : ∫ z : Fin n → ℝ, ∏ i : Fin n, Complex.exp (↑(t * v i) * ↑(z i) * Complex.I)
      ∂(Measure.pi fun _ : Fin n => gaussianReal (0 : ℝ) 1) =
      ∏ i : Fin n, ∫ x : ℝ, Complex.exp (↑(t * v i) * ↑x * Complex.I) ∂(gaussianReal (0 : ℝ) 1) := by
    let g : Fin n → ℝ → ℂ := fun i x => Complex.exp (↑(t * v i) * ↑x * Complex.I)
    exact MeasureTheory.integral_fintype_prod_eq_prod g
  have hlhs_eq : (fun z : Fin n → ℝ => Complex.exp (↑t * ↑(∑ i : Fin n, v i * z i) * Complex.I)) =
      fun z => ∏ i : Fin n, Complex.exp (↑(t * v i) * ↑(z i) * Complex.I) := funext hexp_eq
  rw [hlhs_eq]
  refine hprod.trans ?_
  have hcf : ∀ i : Fin n,
      ∫ x : ℝ, Complex.exp (↑(t * v i) * ↑x * Complex.I) ∂(gaussianReal (0 : ℝ) 1) =
      Complex.exp (-((↑(t * v i) : ℂ) ^ 2 / 2)) := by
    intro i
    have h0 := charFun_gaussianReal (μ := 0) (v := (1 : NNReal)) (t * v i)
    rw [charFun_apply_real] at h0
    refine h0.trans ?_
    apply congrArg Complex.exp
    push_cast; ring
  have hprod_eq : ∏ i : Fin n, ∫ x : ℝ, Complex.exp (↑(t * v i) * ↑x * Complex.I) ∂(gaussianReal (0 : ℝ) 1) =
      Complex.exp (∑ i : Fin n, -((↑(t * v i) : ℂ) ^ 2 / 2)) := by
    rw [Complex.exp_sum]; exact Finset.prod_congr rfl fun i _ => hcf i
  rw [hprod_eq]
  apply congrArg Complex.exp
  have hsum : ∑ i : Fin n, -((↑(t * v i) : ℂ) ^ 2 / 2) =
      -((↑t : ℂ) ^ 2 / 2) * ∑ i : Fin n, (↑(v i) : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul]; ring
  rw [hsum]
  have hvc : ∑ i : Fin n, (↑(v i) : ℂ) ^ 2 = 1 := by exact_mod_cast hv
  rw [hvc]; ring

private lemma tail_int_eq {u : ℝ} (hu : 0 < u) :
    ∫ x in Set.Ioi u, x * Real.exp (-(x ^ 2) / 2) = Real.exp (-(u ^ 2) / 2) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2) / 2))
      (x * Real.exp (-(x ^ 2) / 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
      simpa [neg_div] using ((hasDerivAt_pow 2 x).neg.div_const 2)
    have h2 := ((Real.hasDerivAt_exp (-(x ^ 2) / 2)).comp x h1).neg
    have hfn : (fun t : ℝ => -Real.exp (-(t ^ 2) / 2)) =
        -(Real.exp ∘ fun t : ℝ => -(t ^ 2) / 2) := rfl
    rw [hfn]; convert h2 using 1; ring
  have hlim : Filter.Tendsto (fun t : ℝ => -Real.exp (-(t ^ 2) / 2)) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun t : ℝ => -(t ^ 2) / 2) Filter.atTop Filter.atBot :=
      Filter.tendsto_atBot_mono' Filter.atTop
        ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht => by nlinarith :
          ∀ᶠ t : ℝ in Filter.atTop, -(t ^ 2) / 2 ≤ (-t) * (1 / 2))
        (Filter.tendsto_neg_atTop_atBot.atBot_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
    simpa using (Real.tendsto_exp_atBot.comp ht).neg
  have h0 : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(1 / 2) * x ^ 2)) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (-1 : ℝ) < 1)
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-(x ^ 2) / 2)) (Set.Ioi u) :=
    IntegrableOn.congr_fun (h0.mono_set (Set.Ioi_subset_Ioi hu.le))
      (fun x _ => by rw [Real.rpow_one]; congr 2; ring) measurableSet_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hint hlim
  linarith

private lemma gaussian_Ioi_real_eq {u : ℝ} :
    (gaussianReal 0 1).real (Set.Ioi u) = ∫ x in Set.Ioi u, gaussianPDFReal 0 1 x := by
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0),
      Measure.real, withDensity_apply _ measurableSet_Ioi]
  have hpdf : ∀ x : ℝ, gaussianPDF 0 1 x = ENNReal.ofReal (gaussianPDFReal 0 1 x) := fun _ => rfl
  simp_rw [hpdf]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
        (Filter.Eventually.of_forall fun _ => gaussianPDFReal_nonneg _ _ _),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ => gaussianPDFReal_nonneg _ _ _)]

private lemma integrable_tail_rhs {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (x / u) * Real.exp (-(x ^ 2) / 2)) (Set.Ioi u) := by
  have h0 : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(1 / 2) * x ^ 2)) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (-1 : ℝ) < 1)
  have hI : IntegrableOn (fun x : ℝ => x * Real.exp (-(x ^ 2) / 2)) (Set.Ioi u) :=
    IntegrableOn.congr_fun (h0.mono_set (Set.Ioi_subset_Ioi hu.le))
      (fun x _ => by rw [Real.rpow_one]; congr 2; ring) measurableSet_Ioi
  exact IntegrableOn.congr_fun (hI.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ / u))
    (fun x _ => by ring) measurableSet_Ioi

private lemma tail_rhs_val {u : ℝ} (hu : 0 < u) :
    ∫ x in Set.Ioi u, (Real.sqrt (2 * Real.pi))⁻¹ * (x / u) * Real.exp (-(x ^ 2) / 2) =
      Audit.A10232.gaussDensity u / u := by
  have : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (x / u) * Real.exp (-(x ^ 2) / 2)) =
      fun x => ((Real.sqrt (2 * Real.pi))⁻¹ / u) * (x * Real.exp (-(x ^ 2) / 2)) := by
    ext x; ring
  rw [this, integral_const_mul, tail_int_eq hu]
  unfold Audit.A10232.gaussDensity; ring

-- Strict Mills ratio for standard Gaussian: P(Z > u) < phi(u) / u for u > 0
private lemma mills_ratio_strict {u : ℝ} (hu : 0 < u) :
    (gaussianReal 0 1).real (Set.Ioi u) < Audit.A10232.gaussDensity u / u := by
  have hint_rhs := integrable_tail_rhs hu
  have hint_lhs : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi u) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  rw [gaussian_Ioi_real_eq, ← tail_rhs_val hu]
  have hdiff_pos : 0 < ∫ x in Set.Ioi u,
      ((Real.sqrt (2 * Real.pi))⁻¹ * (x / u) * Real.exp (-(x ^ 2) / 2) - gaussianPDFReal 0 1 x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun x : ℝ =>
          (Real.sqrt (2 * Real.pi))⁻¹ * (x / u) * Real.exp (-(x ^ 2) / 2) - gaussianPDFReal 0 1 x) ∩ Set.Ioi u = Set.Ioi u := by
        ext x; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi, and_iff_right_iff_imp]
        intro hx
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
        have hpos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by positivity
        have hgt : 1 < x / u := (one_lt_div hu).mpr hx
        exact (sub_pos.mpr (by nlinarith [hpos, hgt])).ne'
      rw [hsupp, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      have hpos : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by positivity
      have hgt : 1 ≤ x / u := (one_le_div hu).mpr (Set.mem_Ioi.mp hx).le
      exact sub_nonneg.mpr (by nlinarith [hpos, hgt])
    · exact hint_rhs.sub hint_lhs
  rw [integral_sub hint_rhs hint_lhs] at hdiff_pos
  linarith

-- Non-strict two-sided Gaussian tail bound
private lemma two_sided_tail_le {u : ℝ} (hu : 0 < u) :
    (gaussianReal 0 1).real {x : ℝ | u < |x|} ≤ 2 * Audit.A10232.gaussDensity u / u := by
  have h1 : (gaussianReal 0 1).real (Set.Ioi u) ≤ Audit.A10232.gaussDensity u / u :=
    (mills_ratio_strict hu).le
  have hsym : (gaussianReal 0 1).real (Set.Iio (-u)) = (gaussianReal 0 1).real (Set.Ioi u) := by
    have hneg : (gaussianReal (0 : ℝ) 1).map Neg.neg = gaussianReal 0 1 := by
      simpa using (gaussianReal_map_neg (μ := 0) (v := (1 : NNReal)))
    have hpre : Neg.neg ⁻¹' Set.Ioi u = Set.Iio (-u) := by ext x; simp [lt_neg]
    rw [← hpre, Measure.real, ← Measure.map_apply measurable_neg measurableSet_Ioi, hneg, ← Measure.real]
  have hunion : {x : ℝ | u < |x|} = Set.Ioi u ∪ Set.Iio (-u) := by
    ext x; simp [lt_abs, lt_neg]
  rw [hunion]
  calc (gaussianReal 0 1).real (Set.Ioi u ∪ Set.Iio (-u))
      ≤ (gaussianReal 0 1).real (Set.Ioi u) + (gaussianReal 0 1).real (Set.Iio (-u)) :=
        measureReal_union_le _ _
    _ = 2 * (gaussianReal 0 1).real (Set.Ioi u) := by rw [hsym]; ring
    _ ≤ 2 * (Audit.A10232.gaussDensity u / u) := by linarith
    _ = 2 * Audit.A10232.gaussDensity u / u := by ring

theorem solution : Audit.A10232.claim_32 ↔ Audit.A10232s32.claim_1 := by
  constructor
  · intro h n p X u hunit hu
    by_cases hp0 : p = 0
    · subst hp0
      have hemp : {z : Fin n → ℝ | u < Audit.A10232s32.supAbs z X} = ∅ := by
        ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        unfold Audit.A10232s32.supAbs
        have : Set.range (fun j : Fin 0 => |Audit.A10232s32.columnInner z X j|) = ∅ := by
          ext x; simp
        rw [this, Real.sSup_empty]; exact hu.le
      rw [hemp, measure_empty]; simp
    · have hp : 0 < p := Nat.pos_of_ne_zero hp0
      have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 => by
        subst hn0; have := hunit ⟨0, hp⟩; simp at this
      have hunit' : Audit.A10232.unitCols X := fun j => by
        change ∑ i : Fin n, X i j * X i j = 1
        simpa [sq] using hunit j
      have hset_eq : {z : Fin n → ℝ | u < Audit.A10232s32.supAbs z X} =
          {z : Fin n → ℝ | ∃ j : Fin p, u < |(Xᵀ.mulVec z) j|} := by
        ext z
        simp only [Set.mem_setOf_eq, Audit.A10232s32.supAbs]
        have hcol : ∀ j : Fin p, Audit.A10232s32.columnInner z X j = (Xᵀ.mulVec z) j := fun j => by
          unfold Audit.A10232s32.columnInner
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        simp_rw [hcol]
        have hne : (Set.range fun j : Fin p => |(Xᵀ.mulVec z) j|).Nonempty :=
          ⟨|(Xᵀ.mulVec z) ⟨0, hp⟩|, ⟨0, hp⟩, rfl⟩
        have hfin : (Set.range fun j : Fin p => |(Xᵀ.mulVec z) j|).Finite := Set.finite_range _
        constructor
        · intro hlt
          by_contra hall; push_neg at hall
          have hle : sSup (Set.range fun j : Fin p => |(Xᵀ.mulVec z) j|) ≤ u :=
            csSup_le hne (by rintro _ ⟨j, rfl⟩; exact hall j)
          linarith
        · rintro ⟨j, hj⟩
          exact lt_of_lt_of_le hj (le_csSup hfin.bddAbove ⟨j, rfl⟩)
      rw [gaussianVector_eq_noise, hset_eq]
      have hprob_eq : Audit.A10232.noise n 1 {z | ∃ j, u < |(Xᵀ.mulVec z) j|} =
          ENNReal.ofReal ((Audit.A10232.noise n 1).real {z | ∃ j, u < |(Xᵀ.mulVec z) j|}) := by
        haveI : IsProbabilityMeasure (Audit.A10232.noise n 1) := by
          unfold Audit.A10232.noise; infer_instance
        exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [hprob_eq]
      apply ENNReal.ofReal_le_ofReal
      by_cases hp1 : 1 < p
      · exact (h X hn hp1 hunit').2.1 u hu
      · -- p = 1 case
        have hpeq : p = 1 := by omega
        subst hpeq
        have hproj := charFun_gaussian_proj (fun i : Fin n => X i ⟨0, hp⟩) (hunit ⟨0, hp⟩)
        have hsub : {z : Fin n → ℝ | ∃ j : Fin 1, u < |(Xᵀ.mulVec z) j|} =
            (fun z => ∑ i : Fin n, X i ⟨0, hp⟩ * z i) ⁻¹' {x : ℝ | u < |x|} := by
          ext z
          simp only [Set.mem_setOf_eq, Set.mem_preimage, Matrix.mulVec, dotProduct,
            Fin.exists_fin_one]
          rfl
        rw [hsub]
        have hm : Measurable (fun z : Fin n → ℝ => ∑ i : Fin n, X i ⟨0, hp⟩ * z i) :=
          measurable_dot (fun i : Fin n => X i ⟨0, hp⟩)
        have hs : MeasurableSet {x : ℝ | u < |x|} :=
          isOpen_lt continuous_const continuous_abs |>.measurableSet
        have hmap : (Audit.A10232.noise n 1).real ((fun z => ∑ i, X i ⟨0, hp⟩ * z i) ⁻¹' {x | u < |x|}) =
            ((Audit.A10232.noise n 1).map (fun z => ∑ i, X i ⟨0, hp⟩ * z i)).real {x | u < |x|} := by
          unfold Measure.real; rw [Measure.map_apply hm hs]
        rw [hmap, hproj]
        simpa [Audit.A10232.gaussDensity, Audit.A10232s32.phi] using two_sided_tail_le hu
  · intro h n p X hn hp1 hunit
    have hunit_sq : ∀ j : Fin p, ∑ i : Fin n, (X i j) ^ 2 = 1 := fun j => by
      have hj := hunit j; change ∑ i : Fin n, X i j * X i j = 1 at hj
      simpa [sq] using hj
    have hp : 0 < p := by omega
    have hpart1 : ∀ j : Fin p, (Audit.A10232.noise n 1).map (fun z => (Xᵀ.mulVec z) j) =
        gaussianReal 0 1 := fun j => by
      simpa [Matrix.mulVec, dotProduct] using charFun_gaussian_proj (fun i => X i j) (hunit_sq j)
    have hpart2 : ∀ u : ℝ, 0 < u →
        (Audit.A10232.noise n 1).real {z | ∃ j, u < |(Xᵀ.mulVec z) j|} ≤
          2 * (p : ℝ) * Audit.A10232.gaussDensity u / u := by
      intro u hu
      have hres := h n p X u hunit_sq hu
      rw [gaussianVector_eq_noise] at hres
      have hset_eq : {z : Fin n → ℝ | u < Audit.A10232s32.supAbs z X} =
          {z : Fin n → ℝ | ∃ j : Fin p, u < |(Xᵀ.mulVec z) j|} := by
        ext z; simp only [Set.mem_setOf_eq, Audit.A10232s32.supAbs]
        have hcol : ∀ j : Fin p, Audit.A10232s32.columnInner z X j = (Xᵀ.mulVec z) j := fun j => by
          unfold Audit.A10232s32.columnInner
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        simp_rw [hcol]
        have hne : (Set.range fun j : Fin p => |(Xᵀ.mulVec z) j|).Nonempty :=
          ⟨|(Xᵀ.mulVec z) ⟨0, hp⟩|, ⟨0, hp⟩, rfl⟩
        have hfin : (Set.range fun j : Fin p => |(Xᵀ.mulVec z) j|).Finite := Set.finite_range _
        constructor
        · intro hlt; by_contra hall; push_neg at hall
          linarith [csSup_le hne (by rintro _ ⟨j, rfl⟩; exact hall j)]
        · rintro ⟨j, hj⟩
          exact lt_of_lt_of_le hj (le_csSup hfin.bddAbove ⟨j, rfl⟩)
      rw [hset_eq] at hres
      haveI : IsProbabilityMeasure (Audit.A10232.noise n 1) := by
        unfold Audit.A10232.noise; infer_instance
      have hrhs_nn : 0 ≤ 2 * (p : ℝ) * Audit.A10232s32.phi u / u := by
        unfold Audit.A10232s32.phi; positivity
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hres
      rw [ENNReal.toReal_ofReal hrhs_nn] at this
      exact this
    refine ⟨hpart1, hpart2, fun a ha => ?_⟩
    haveI : IsProbabilityMeasure (Audit.A10232.noise n 1) := by
      unfold Audit.A10232.noise; infer_instance
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    have hu_pos : 0 < Audit.A10232.thresh p a := by
      unfold Audit.A10232.thresh
      exact Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two (by linarith)) hlogp_pos)
    have htail_strict : (Audit.A10232.noise n 1).real {z | ∃ j : Fin p, Audit.A10232.thresh p a < |(Xᵀ.mulVec z) j|} <
        2 * (p : ℝ) * Audit.A10232.gaussDensity (Audit.A10232.thresh p a) / Audit.A10232.thresh p a := by
      have hsub_u : {z : Fin n → ℝ | ∃ j : Fin p, Audit.A10232.thresh p a < |(Xᵀ.mulVec z) j|} =
          ⋃ j : Fin p, {z : Fin n → ℝ | Audit.A10232.thresh p a < |(Xᵀ.mulVec z) j|} := by
        ext z; simp
      rw [hsub_u]
      have hsingle : ∀ j : Fin p,
          (Audit.A10232.noise n 1).real {z : Fin n → ℝ | Audit.A10232.thresh p a < |(Xᵀ.mulVec z) j|} <
            2 * Audit.A10232.gaussDensity (Audit.A10232.thresh p a) / Audit.A10232.thresh p a := by
        intro j
        have hm : Measurable (fun z : Fin n → ℝ => (Xᵀ.mulVec z) j) := by fun_prop
        have hs : MeasurableSet {x : ℝ | Audit.A10232.thresh p a < |x|} :=
          (isOpen_lt continuous_const continuous_abs).measurableSet
        have hmap_eq : (Audit.A10232.noise n 1).real {z : Fin n → ℝ | Audit.A10232.thresh p a < |(Xᵀ.mulVec z) j|} =
            (gaussianReal 0 1).real {x : ℝ | Audit.A10232.thresh p a < |x|} := by
          rw [show {z : Fin n → ℝ | Audit.A10232.thresh p a < |(Xᵀ.mulVec z) j|} =
            (fun z => (Xᵀ.mulVec z) j) ⁻¹' {x : ℝ | Audit.A10232.thresh p a < |x|} from rfl,
            Measure.real, ← Measure.map_apply hm hs, hpart1 j, ← Measure.real]
        rw [hmap_eq]
        have hsym : (gaussianReal 0 1).real (Set.Iio (-(Audit.A10232.thresh p a))) =
            (gaussianReal 0 1).real (Set.Ioi (Audit.A10232.thresh p a)) := by
          have hneg : (gaussianReal (0 : ℝ) 1).map Neg.neg = gaussianReal 0 1 := by
            simpa using (gaussianReal_map_neg (μ := 0) (v := (1 : NNReal)))
          have hpre : Neg.neg ⁻¹' Set.Ioi (Audit.A10232.thresh p a) = Set.Iio (-(Audit.A10232.thresh p a)) := by
            ext x; simp [lt_neg]
          rw [← hpre, Measure.real, ← Measure.map_apply measurable_neg measurableSet_Ioi, hneg, ← Measure.real]
        have hunion : {x : ℝ | Audit.A10232.thresh p a < |x|} =
            Set.Ioi (Audit.A10232.thresh p a) ∪ Set.Iio (-(Audit.A10232.thresh p a)) := by
          ext x; simp [lt_abs, lt_neg]
        rw [hunion]
        calc (gaussianReal 0 1).real (Set.Ioi _ ∪ Set.Iio _)
            ≤ (gaussianReal 0 1).real (Set.Ioi _) + (gaussianReal 0 1).real (Set.Iio _) := measureReal_union_le _ _
          _ = 2 * (gaussianReal 0 1).real (Set.Ioi _) := by rw [hsym]; ring
          _ < 2 * (Audit.A10232.gaussDensity (Audit.A10232.thresh p a) / Audit.A10232.thresh p a) :=
              mul_lt_mul_of_pos_left (mills_ratio_strict hu_pos) zero_lt_two
          _ = 2 * Audit.A10232.gaussDensity (Audit.A10232.thresh p a) / Audit.A10232.thresh p a := by ring
      calc (Audit.A10232.noise n 1).real (⋃ j : Fin p, {z | Audit.A10232.thresh p a < |(Xᵀ.mulVec z) j|})
          ≤ ∑ j : Fin p, (Audit.A10232.noise n 1).real {z | Audit.A10232.thresh p a < |(Xᵀ.mulVec z) j|} :=
            measureReal_iUnion_fintype_le _
        _ < ∑ _j : Fin p, (2 * Audit.A10232.gaussDensity (Audit.A10232.thresh p a) / Audit.A10232.thresh p a) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun j _ => hsingle j)
        _ = 2 * (p : ℝ) * Audit.A10232.gaussDensity (Audit.A10232.thresh p a) / Audit.A10232.thresh p a := by
            simp; ring
    have hbd_eq : 2 * (p : ℝ) * Audit.A10232.gaussDensity (Audit.A10232.thresh p a) / Audit.A10232.thresh p a ≤
        (Real.sqrt (Real.pi * Real.log (p : ℝ)) * (p : ℝ) ^ a)⁻¹ := by
      unfold Audit.A10232.gaussDensity Audit.A10232.thresh
      have hsq : (Real.sqrt (2 * (1 + a) * Real.log (p : ℝ))) ^ 2 = 2 * (1 + a) * Real.log (p : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hexp : Real.exp (-(Real.sqrt (2 * (1 + a) * Real.log (p : ℝ))) ^ 2 / 2) =
          (p : ℝ) ^ (-(1 + a)) := by
        rw [hsq, show -(2 * (1 + a) * Real.log (p : ℝ)) / 2 = -(1 + a) * Real.log (p : ℝ) by ring,
            Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (p : ℝ)), mul_comm]
      rw [hexp]
      have hppow : (p : ℝ) * (p : ℝ) ^ (-(1 + a)) = ((p : ℝ) ^ a)⁻¹ := by
        calc (p : ℝ) * (p : ℝ) ^ (-(1 + a))
            = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(1 + a)) := by rw [Real.rpow_one]
          _ = (p : ℝ) ^ ((1 : ℝ) + -(1 + a)) := (Real.rpow_add (by linarith : (0 : ℝ) < (p : ℝ)) _ _).symm
          _ = (p : ℝ) ^ (-a) := by congr 1; ring
          _ = ((p : ℝ) ^ a)⁻¹ := Real.rpow_neg (by linarith : (0 : ℝ) ≤ (p : ℝ)) a
      have hmul_pos : 0 < Real.pi * (1 + a) * Real.log (p : ℝ) :=
        mul_pos (mul_pos Real.pi_pos (by linarith)) hlogp_pos
      have hsqrt_le : Real.sqrt (Real.pi * Real.log (p : ℝ)) ≤
          Real.sqrt (Real.pi * (1 + a) * Real.log (p : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_pos Real.pi_pos hlogp_pos, ha])
      have hdenom : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * (1 + a) * Real.log (p : ℝ)) =
          2 * Real.sqrt (Real.pi * (1 + a) * Real.log (p : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
            show 2 * Real.pi * (2 * (1 + a) * Real.log (p : ℝ)) = 4 * (Real.pi * (1 + a) * Real.log (p : ℝ)) by ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      calc 2 * (p : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ * (p : ℝ) ^ (-(1 + a))) / Real.sqrt (2 * (1 + a) * Real.log (p : ℝ))
          = 2 * ((p : ℝ) * (p : ℝ) ^ (-(1 + a))) /
              (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * (1 + a) * Real.log (p : ℝ))) := by ring
        _ = 2 * ((p : ℝ) ^ a)⁻¹ / (2 * Real.sqrt (Real.pi * (1 + a) * Real.log (p : ℝ))) := by
              rw [hppow, hdenom]
        _ = (Real.sqrt (Real.pi * (1 + a) * Real.log (p : ℝ)) * (p : ℝ) ^ a)⁻¹ := by
              have hpa : (p : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (p : ℝ)) a).ne'
              have hsq' : Real.sqrt (Real.pi * (1 + a) * Real.log (p : ℝ)) ≠ 0 :=
                (Real.sqrt_pos.mpr hmul_pos).ne'
              field_simp [hpa, hsq']
        _ ≤ (Real.sqrt (Real.pi * Real.log (p : ℝ)) * (p : ℝ) ^ a)⁻¹ := by
              apply inv_anti₀
              · positivity
              · exact mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg (by linarith) a)
    have hcompl : {z : Fin n → ℝ | Audit.A10232.cap (Xᵀ.mulVec z) (Audit.A10232.thresh p a)} =
        ({z : Fin n → ℝ | ∃ j : Fin p, Audit.A10232.thresh p a < |(Xᵀ.mulVec z) j|})ᶜ := by
      ext z; simp [Audit.A10232.cap]
    have hmeas_bad : MeasurableSet {z : Fin n → ℝ | ∃ j : Fin p, Audit.A10232.thresh p a < |(Xᵀ.mulVec z) j|} := by
      have : {z : Fin n → ℝ | ∃ j : Fin p, Audit.A10232.thresh p a < |(Xᵀ.mulVec z) j|} =
          ⋃ j : Fin p, {z : Fin n → ℝ | Audit.A10232.thresh p a < |(Xᵀ.mulVec z) j|} := by ext z; simp
      rw [this]
      exact MeasurableSet.iUnion fun j => (isOpen_lt continuous_const (by fun_prop)).measurableSet
    rw [hcompl, probReal_compl_eq_one_sub hmeas_bad]
    unfold Audit.A10232.confidence
    linarith [htail_strict, hbd_eq]

end Sub.S10232s32

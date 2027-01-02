import Mathlib
import Audit.A10232
import Audit.A10232s42

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s42

open MeasureTheory ProbabilityTheory

private lemma integral_sq_gaussian (σ : ℝ) (hσ : 0 ≤ σ) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (σ.toNNReal ^ 2)) = σ ^ 2 := by
  have hv : variance id (gaussianReal 0 (σ.toNNReal ^ 2)) = (σ.toNNReal ^ 2 : ℝ) := by
    rw [variance_id_gaussianReal]; simp [NNReal.coe_pow]
  have hmean : ∫ x : ℝ, x ∂(gaussianReal 0 (σ.toNNReal ^ 2)) = 0 := by
    exact integral_id_gaussianReal
  have hvar_eq : variance id (gaussianReal 0 (σ.toNNReal ^ 2)) =
      ∫ x : ℝ, (x - 0) ^ 2 ∂(gaussianReal 0 (σ.toNNReal ^ 2)) := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp [hmean]
  have hcast : ((σ.toNNReal ^ 2 : NNReal) : ℝ) = σ ^ 2 := by
    simp [Real.coe_toNNReal σ hσ]
  rw [hvar_eq] at hv
  simpa [hcast, max_eq_left hσ] using hv

private lemma my_integrable_finset_sum {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma my_integral_finset_sum {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (my_integrable_finset_sum μ t f fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_abs_stdGaussian :
    ∫ x : ℝ, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)]
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
    (Filter.Eventually.of_forall fun _ => by unfold gaussianPDF; exact ENNReal.ofReal_lt_top)]
  simp only [gaussianPDF, smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hpdf_nn : ∀ x : ℝ, 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := fun x =>
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
  simp_rw [ENNReal.toReal_ofReal (hpdf_nn _)]
  have hIoi : IntegrableOn (fun x : ℝ => x * Real.exp (-(1 / 2) * x ^ 2)) (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(1 / 2) * x ^ 2)) (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (-1 : ℝ) < 1)
    exact IntegrableOn.congr_fun h0 (fun x _ => by simp) measurableSet_Ioi
  have hsplit : ∫ x : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x| =
      2 * ∫ x in Set.Ioi (0 : ℝ),
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x := by
    have hint_pos : IntegrableOn (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x|) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hIoi.const_mul (Real.sqrt (2 * Real.pi))⁻¹) (fun x hx => by
        have hx' : 0 < x := hx
        rw [abs_of_pos hx']
        simp only [show -(x ^ 2) / 2 = -(1 / 2) * x ^ 2 by ring]
        ring) measurableSet_Ioi
    have hint_neg : IntegrableOn (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x|) (Set.Iic 0) := by
      have hIio : IntegrableOn (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x|) (Set.Iio 0) := by
        have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi 0)
          (f := fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x|)
        rw [hpre] at hmp
        exact IntegrableOn.congr_fun (hmp.mpr hint_pos) (fun x _ => by simp) measurableSet_Iio
      exact (integrableOn_Iic_iff_integrableOn_Iio' (by simp)).mpr hIio
    have hint_all : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x|) := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact hint_neg.union hint_pos
    rw [← integral_add_compl measurableSet_Ioi hint_all]
    have hpos_eq : ∫ x in Set.Ioi (0 : ℝ),
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x| =
        ∫ x in Set.Ioi (0 : ℝ),
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        rw [abs_of_pos (Set.mem_Ioi.mp hx)]
    have hneg_eq : ∫ x in (Set.Ioi (0 : ℝ))ᶜ,
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x| =
        ∫ x in Set.Ioi (0 : ℝ),
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x := by
      rw [Set.compl_Ioi, integral_Iic_eq_integral_Iio]
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding
        (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x|)
        (Set.Ioi 0)
      rw [hpre] at hmp
      have heven : ∫ x in Set.Iio (0 : ℝ),
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x| =
          ∫ x in Set.Iio (0 : ℝ),
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(-x) ^ 2 / 2) * |-x| :=
        setIntegral_congr_fun measurableSet_Iio fun x _ => by simp
      rw [heven, hmp]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [abs_of_pos (Set.mem_Ioi.mp hx)]
    rw [hpos_eq, hneg_eq]; ring
  rw [hsplit]
  have hpull : ∫ x in Set.Ioi (0 : ℝ),
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(1 / 2) * x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      simp only [show -(x ^ 2) / 2 = -(1 / 2) * x ^ 2 by ring]; ring
  rw [hpull]
  have hgamma : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(1 / 2) * x ^ 2) = 1 := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -Real.exp (-(1 / 2) * t ^ 2))
        (x * Real.exp (-(1 / 2) * x ^ 2)) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => -(1 / 2) * t ^ 2) (-x) x := by
        simpa [mul_comm, mul_assoc] using (hasDerivAt_pow 2 x).const_mul (-(1 / 2) : ℝ)
      have h2 := ((Real.hasDerivAt_exp (-(1 / 2) * x ^ 2)).comp x h1).neg
      have hfn : (fun t : ℝ => -Real.exp (-(1 / 2) * t ^ 2)) =
          -(Real.exp ∘ fun t : ℝ => -(1 / 2) * t ^ 2) := rfl
      rw [hfn]; convert h2 using 1; ring
    have hlim : Filter.Tendsto (fun t : ℝ => -Real.exp (-(1 / 2) * t ^ 2)) Filter.atTop (nhds 0) := by
      have ht : Filter.Tendsto (fun t : ℝ => -(1 / 2) * t ^ 2) Filter.atTop Filter.atBot :=
        Filter.tendsto_atBot_mono' Filter.atTop
          ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht => by nlinarith :
            ∀ᶠ t : ℝ in Filter.atTop, -(1 / 2) * t ^ 2 ≤ (-t) * (1 / 2))
          (Filter.tendsto_neg_atTop_atBot.atBot_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
      simpa using (Real.tendsto_exp_atBot.comp ht).neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hIoi hlim
    simpa using hftc
  rw [hgamma, mul_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hp : (Real.sqrt Real.pi : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [h2, hp]
  linarith [hsq2]

private lemma integrable_sq_gaussian (σ : ℝ) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (σ.toNNReal ^ 2)) := by
  have hm := memLp_id_gaussianReal (μ := 0) (v := σ.toNNReal ^ 2) 2
  exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp hm

private lemma integrable_abs_stdGaussian :
    Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
  have hm := memLp_id_gaussianReal (μ := 0) (v := (1 : NNReal)) 1
  exact (memLp_one_iff_integrable.mp hm).abs

private lemma integral_eval_pi {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (i : Fin n) (g : ℝ → ℝ) (hg : AEStronglyMeasurable g μ) :
    ∫ z : Fin n → ℝ, g (z i) ∂(Measure.pi fun _ => μ) = ∫ x : ℝ, g x ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin n => μ) i
  calc ∫ z : Fin n → ℝ, g (z i) ∂(Measure.pi fun _ => μ)
      = ∫ x : ℝ, g x ∂((Measure.pi fun _ => μ).map (Function.eval i)) :=
          (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm
    _ = ∫ x : ℝ, g x ∂μ := by rw [hmp.map_eq]

private lemma integrable_eval_pi {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (i : Fin n) (g : ℝ → ℝ) (hg : Integrable g μ) :
    Integrable (fun z : Fin n → ℝ => g (z i)) (Measure.pi fun _ => μ) := by
  have hmp := measurePreserving_eval (fun _ : Fin n => μ) i
  exact (integrable_map_measure (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)
    hmp.measurable.aemeasurable).mp (by rw [hmp.map_eq]; exact hg)

private lemma integral_e2_noise (n : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) :
    ∫ z, Audit.A10232.e2 z ∂(Audit.A10232.noise n σ) = (n : ℝ) * σ ^ 2 := by
  unfold Audit.A10232.e2 Audit.A10232.noise dotProduct
  rw [my_integral_finset_sum]
  · have heach : ∀ i : Fin n,
        ∫ z : Fin n → ℝ, z i * z i ∂(Measure.pi fun _ : Fin n => gaussianReal 0 (σ.toNNReal ^ 2)) =
          σ ^ 2 := by
      intro i
      have hsq_eq : (fun z : Fin n → ℝ => z i * z i) = fun z => (z i) ^ 2 := by ext z; ring
      rw [hsq_eq, integral_eval_pi (gaussianReal 0 (σ.toNNReal ^ 2)) i (fun x : ℝ => x ^ 2)
        (continuous_pow 2).aestronglyMeasurable]
      exact integral_sq_gaussian σ hσ
    simp_rw [heach]; simp
  · intro i _
    have h := integrable_eval_pi (gaussianReal 0 (σ.toNNReal ^ 2)) i (fun x : ℝ => x ^ 2)
      (integrable_sq_gaussian σ)
    simpa [sq] using h

private lemma integral_e2_amplitudes {p : ℕ} (T : Audit.A10232.Idx p) (sgn : Audit.A10232.V p)
    (hsgn : ∀ i ∈ T, sgn i = 1 ∨ sgn i = -1) :
    ∫ g, Audit.A10232.e2 (Audit.A10232.amplitudes T sgn g) ∂(Audit.A10232.noise p 1) =
      (T.card : ℝ) * (2 + 2 * Real.sqrt (2 / Real.pi)) := by
  have h1sq : ∫ x : ℝ, (1 + |x|) ^ 2 ∂(gaussianReal 0 1) = 2 + 2 * Real.sqrt (2 / Real.pi) := by
    have hsq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
      simpa using integral_sq_gaussian 1 zero_le_one
    have habs : ∫ x : ℝ, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) :=
      integral_abs_stdGaussian
    have hconst : ∫ _x : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) = 1 := by simp
    have hexp : (fun x : ℝ => (1 + |x|) ^ 2) = fun x => 1 + 2 * |x| + x ^ 2 := by
      ext x; rw [show (1 + |x|) ^ 2 = 1 + 2 * |x| + |x| ^ 2 by ring, sq_abs]
    have h12 : Integrable (fun x : ℝ => 1 + 2 * |x|) (gaussianReal 0 1) :=
      (integrable_const 1).add (integrable_abs_stdGaussian.const_mul 2)
    have hsq_int : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
      simpa using integrable_sq_gaussian 1
    rw [hexp, integral_add h12 hsq_int,
        integral_add (integrable_const 1) (integrable_abs_stdGaussian.const_mul 2),
        hconst, integral_const_mul, habs, hsq]
    ring
  have hint1 : Integrable (fun x : ℝ => (1 + |x|) ^ 2) (gaussianReal 0 1) := by
    have hexp : (fun x : ℝ => (1 + |x|) ^ 2) = fun x => 1 + 2 * |x| + x ^ 2 := by
      ext x; rw [show (1 + |x|) ^ 2 = 1 + 2 * |x| + |x| ^ 2 by ring, sq_abs]
    rw [hexp]
    exact ((integrable_const 1).add (integrable_abs_stdGaussian.const_mul 2)).add
      (by simpa using integrable_sq_gaussian 1)
  unfold Audit.A10232.e2 Audit.A10232.amplitudes Audit.A10232.noise dotProduct
  have hnoise1 : (fun _ : Fin p => gaussianReal (0 : ℝ) ((1 : ℝ).toNNReal ^ 2)) =
      (fun _ : Fin p => gaussianReal (0 : ℝ) 1) := by ext i; simp
  rw [hnoise1, my_integral_finset_sum]
  · have heach : ∀ i : Fin p,
        ∫ g : Fin p → ℝ,
          (if i ∈ T then sgn i * (1 + |g i|) else 0) * (if i ∈ T then sgn i * (1 + |g i|) else 0)
          ∂(Measure.pi fun _ : Fin p => gaussianReal 0 1) =
        if i ∈ T then 2 + 2 * Real.sqrt (2 / Real.pi) else 0 := by
      intro i
      by_cases hi : i ∈ T
      · simp only [hi, ↓reduceIte]
        have hs1 : sgn i * sgn i = 1 := by rcases hsgn i hi with h | h <;> rw [h] <;> norm_num
        have hfn : (fun g : Fin p → ℝ => sgn i * (1 + |g i|) * (sgn i * (1 + |g i|))) =
            fun g => (1 + |g i|) ^ 2 := by
          ext g; calc sgn i * (1 + |g i|) * (sgn i * (1 + |g i|))
              = (sgn i * sgn i) * (1 + |g i|) ^ 2 := by ring
            _ = (1 + |g i|) ^ 2 := by rw [hs1, one_mul]
        rw [hfn]
        have hev := integral_eval_pi (gaussianReal 0 1) i (fun x : ℝ => (1 + |x|) ^ 2)
          hint1.aestronglyMeasurable
        rw [hev, h1sq]
      · simp [hi]
    simp_rw [heach]; simp; ring
  · intro i _
    by_cases hi : i ∈ T
    · simp only [hi, ↓reduceIte]
      have hs1 : sgn i * sgn i = 1 := by rcases hsgn i hi with h | h <;> rw [h] <;> norm_num
      have hfn : (fun g : Fin p → ℝ => sgn i * (1 + |g i|) * (sgn i * (1 + |g i|))) =
          fun g => (1 + |g i|) ^ 2 := by
        ext g; calc sgn i * (1 + |g i|) * (sgn i * (1 + |g i|))
            = (sgn i * sgn i) * (1 + |g i|) ^ 2 := by ring
          _ = (1 + |g i|) ^ 2 := by rw [hs1, one_mul]
      rw [hfn]
      exact integrable_eval_pi (gaussianReal 0 1) i (fun x : ℝ => (1 + |x|) ^ 2) hint1
    · simp [hi]

private lemma noise_eq_card_div_nine (n : ℕ) (hn : 0 < n) (S : ℕ) :
    (n : ℝ) * (((1 : ℝ) / 3 * Real.sqrt ((S : ℝ) / (n : ℝ))) ^ 2) = (S : ℝ) / 9 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg S) hnR.le)]
  field_simp [hnR.ne']
  ring

theorem solution : Audit.A10232.claim_42 ↔ Audit.A10232s42.claim_1 := by
  constructor
  · rintro ⟨C, hCpos, hC⟩
    refine ⟨C, hCpos, fun S hS1 hSp => ?_⟩
    let T : Audit.A10232.Idx Audit.A10232s42.paper_p :=
      Finset.univ.filter fun i : Fin Audit.A10232s42.paper_p => i.val < S
    have hTcard : T.card = S := by
      have : T.card = (Finset.range S).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          have hkS : k < S := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_of_lt_of_le hkS hSp⟩, by simp [T, hkS], rfl⟩
      simpa using this
    have hres := (hC (n := 1000) T (fun _ => 1) (by decide) (fun _ _ => Or.inl rfl)).2
    have h1 := integral_e2_noise 1000 ((1 : ℝ) / 3 * Real.sqrt ((T.card : ℝ) / (1000 : ℝ)))
      (by positivity)
    have h2 := integral_e2_amplitudes T (fun _ => 1) (fun _ _ => Or.inl rfl)
    have hres' : (1000 : ℝ) * ((1 : ℝ) / 3 * Real.sqrt ((T.card : ℝ) / 1000)) ^ 2 =
        C * ((T.card : ℝ) * (2 + 2 * Real.sqrt (2 / Real.pi))) := by
      have := (h1.symm.trans hres).trans (congr_arg (C * ·) h2)
      simpa only [Nat.cast_ofNat] using this
    rw [hTcard] at hres'
    unfold Audit.A10232s42.noiseMeanSquaredNorm Audit.A10232s42.sigma
      Audit.A10232s42.parameterMeanSquaredNorm Audit.A10232s42.paper_n
    exact hres'
  · rintro ⟨c, hcpos, hc⟩
    have hc1 := hc 1 le_rfl (by decide : 1 ≤ Audit.A10232s42.paper_p)
    unfold Audit.A10232s42.noiseMeanSquaredNorm Audit.A10232s42.sigma
      Audit.A10232s42.parameterMeanSquaredNorm Audit.A10232s42.paper_n at hc1
    have hc_val : (1 : ℝ) / 9 = c * (2 + 2 * Real.sqrt (2 / Real.pi)) := by
      have h1000 : Real.sqrt 1000 ^ 2 = 1000 := Real.sq_sqrt (by norm_num)
      have h1000ne : Real.sqrt 1000 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hnorm : (1000 : ℝ) * (1 / 3 * Real.sqrt (1 / 1000)) ^ 2 = 1 / 9 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 1000)]; norm_num
      have h1eq : (1000 : ℝ) * (1 / 3 * Real.sqrt ((1 : ℝ) / 1000)) ^ 2 =
          c * (1 * (2 + 2 * Real.sqrt (2 / Real.pi))) := by
        simpa using hc1
      linarith [hnorm, h1eq]
    refine ⟨c, hcpos, fun {n p} T sgn hn hsgn => ?_⟩
    dsimp only
    have hσ : 0 ≤ (1 : ℝ) / 3 * Real.sqrt ((T.card : ℝ) / (n : ℝ)) := by positivity
    have h1 := integral_e2_noise n ((1 : ℝ) / 3 * Real.sqrt ((T.card : ℝ) / (n : ℝ))) hσ
    have h2 := integral_e2_amplitudes T sgn hsgn
    refine ⟨h1, ?_⟩
    rw [h1, h2, noise_eq_card_div_nine n hn T.card]
    nlinarith [hc_val]

end Sub.S10232s42

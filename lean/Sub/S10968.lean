import Mathlib
import Audit.A7370

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10968

open Audit.A7370 MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory Topology

theorem bnExp (x y : ℝ) (hy : 0 ≤ y) (hy' : y < 2) (hx : x ≤ y) :
    Real.exp x ≤ 1 + x + x^2 / (2-y) := by
  have pos : 0 < 2 - y := sub_pos.mpr hy'
  rcases le_total x 0 with h | h
  · have anti : Antitone (fun t : ℝ => 1 + t + t^2 / 2 - Real.exp t) := by
      apply antitone_of_hasDerivAt_nonpos (f' := fun t => 1 + t - Real.exp t)
      · intro t
        convert (((hasDerivAt_id' t).const_add 1).add
          (((hasDerivAt_id' t).pow 2).div_const 2)).sub (Real.hasDerivAt_exp t) using 1
        norm_num
      · intro t
        exact sub_nonpos.mpr (by linarith [Real.add_one_le_exp t])
    have ht := anti h
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, Real.exp_zero, sub_self] at ht
    have hd : x^2 / 2 ≤ x^2 / (2-y) :=
      div_le_div_of_nonneg_left (sq_nonneg x) pos (by linarith)
    linarith
  · have mono : Monotone (fun t : ℝ => 2 + t - (2-t)*Real.exp t) := by
      apply monotone_of_hasDerivAt_nonneg
        (f' := fun t => 1 - (-1 * Real.exp t + (2-t) * Real.exp t))
      · intro t
        exact ((hasDerivAt_id' t).const_add 2).sub
          (((hasDerivAt_id' t).const_sub 2).mul (Real.hasDerivAt_exp t))
      · intro t
        have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at ht
        change (0:ℝ) ≤ _
        linarith
    have ht := mono h
    simp only [add_zero, sub_zero, Real.exp_zero, mul_one, sub_self] at ht
    have hd : x^2 / (2-x) ≤ x^2 / (2-y) :=
      div_le_div_of_nonneg_left (sq_nonneg x) pos (by linarith)
    apply le_trans _ (add_le_add_right hd (1+x))
    rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < 2 - x)]
    linarith

theorem bnOne {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Integrable X μ) (h2 : MemLp X 2 μ) (b t : ℝ)
    (hb : 0 < b) (ht : 0 < t) (hbt : t*b < 2)
    (hub : ∀ᵐ ω ∂μ, X ω ≤ (∫ w, X w ∂μ) + b) :
    mgf X μ t ≤ Real.exp (t * (∫ w, X w ∂μ) + (t^2 / (2-t*b)) * variance X μ) := by
  let m := ∫ w, X w ∂μ
  let Y (ω : Ω) := X ω - m
  let d := t^2 / (2-t*b)
  have hY : Integrable Y μ := hX.sub' (integrable_const m)
  have hY2 : Integrable (fun ω => Y ω ^ 2) μ := (h2.sub (memLp_const m)).integrable_sq
  have hzero : (∫ ω, Y ω ∂μ) = 0 := by
    unfold Y
    rw [integral_sub hX (integrable_const m), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hvar : (∫ ω, Y ω ^ 2 ∂μ) = variance X μ := (variance_eq_integral hX.aemeasurable).symm
  let Q (ω : Ω) := 1 + t * Y ω + d * (Y ω)^2
  have hlin : Integrable (fun ω => 1 + t * Y ω) μ :=
    (integrable_const (1 : ℝ)).add (hY.const_mul t)
  have hQ : Integrable Q μ := hlin.add (hY2.const_mul d)
  have hbound : ∀ᵐ ω ∂μ, Real.exp (t * Y ω) ≤ Q ω := by
    filter_upwards [hub] with ω hω
    have hle : Y ω ≤ b := sub_le_iff_le_add'.mpr hω
    apply (bnExp (t * Y ω) (t*b) (mul_pos ht hb).le hbt
      (mul_le_mul_of_nonneg_left hle ht.le)).trans_eq
    unfold Q d
    ring
  have he : Integrable (fun ω => Real.exp (t * Y ω)) μ := by
    apply hQ.mono' (hY.const_mul t).aemeasurable.exp.aestronglyMeasurable
    filter_upwards [hbound] with ω hω
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hω
  have hmgf : mgf X μ t = Real.exp (t * m) * mgf Y μ t := by
    rw [← mgf_const_add]
    congr 1
    funext ω
    unfold Y
    ring
  rw [hmgf, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  calc
    mgf Y μ t ≤ ∫ ω, Q ω ∂μ := integral_mono_ae he hQ hbound
    _ = d * variance X μ + 1 := by
      unfold Q
      rw [integral_add hlin (hY2.const_mul d),
        integral_add (integrable_const (1 : ℝ)) (hY.const_mul t),
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
        hzero, hvar]
      ring
    _ ≤ _ := Real.add_one_le_exp _

theorem bnMany {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (U : Fin m → Ω → ℝ) (hi : ∀ i, Integrable (U i) μ)
    (h2 : ∀ i, MemLp (U i) 2 μ) (hind : iIndepFun U μ)
    (b t lam : ℝ) (hb : 0 < b) (ht : 0 < t) (hbt : t*b < 2)
    (hub : ∀ i, ∀ᵐ ω ∂μ, U i ω ≤ (∫ w, U i w ∂μ) + b) :
    μ.real {ω | (∑ i, ∫ w, U i w ∂μ) + lam ≤ ∑ i, U i ω} ≤
      Real.exp (-t * lam + (t^2 / (2-t*b)) * variance (∑ i, U i) μ) := by
  have hmeas (i : Fin m) : AEMeasurable (U i) μ := (hi i).aemeasurable
  have hs : Integrable (∑ i, U i) μ := integrable_finsetSum' _ (fun i _ => hi i)
  have hint : Integrable (fun ω => Real.exp (t * (∑ i, U i) ω)) μ := by
    refine (integrable_const (Real.exp (t * ∑ i, ((∫ w, U i w ∂μ) + b)))).mono'
      ((hs.aemeasurable.const_mul t).exp.aestronglyMeasurable) ?_
    filter_upwards [ae_all_iff.mpr hub] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, Finset.sum_apply]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hω i)) ht.le
  have hv : variance (∑ i, U i) μ = ∑ i, variance (U i) μ :=
    IndepFun.variance_sum (fun i _ => h2 i) (fun _ _ _ _ hij => hind.indepFun hij)
  have hmgf : mgf (∑ i, U i) μ t ≤
      Real.exp (t * (∑ i, ∫ w, U i w ∂μ) + (t^2 / (2-t*b)) * variance (∑ i, U i) μ) := by
    rw [hind.mgf_sum₀ hmeas, hv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun i _ =>
      bnOne μ (U i) (hi i) (h2 i) b t hb ht hbt (hub i))
  have H := measure_ge_le_exp_mul_mgf ((∑ i, ∫ w, U i w ∂μ) + lam) ht.le hint
  simp only [Finset.sum_apply] at H
  refine H.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

-- [REPAIR] L188-L191: finite variance is read in the real-valued sense. Square integrability makes the moments genuine. The centered upper bound b is positive to keep the denominator defined, even for constant variables.
-- [REPAIR] L184: supply an independent exponential-moment proof. Approximate V from above before optimizing to include V = 0.
theorem prove_claim_3 : claim_3 := by
  intro Ω _ μ _ m U hi h2 hind b lam hb hl hub
  let V := variance (∑ i, U i) μ
  have hV : 0 ≤ V := variance_nonneg _ _
  have hden : 2 * V + b * lam ≠ 0 := by positivity
  have hc : ContinuousAt (fun a : ℝ => Real.exp (-(lam ^ 2) / (2*a+b*lam))) V := by
    fun_prop (disch := assumption)
  rw [← ofReal_measureReal (μ := μ)]
  apply ENNReal.ofReal_le_ofReal
  apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi V) hc.tendsto)
  filter_upwards [self_mem_nhdsWithin] with a ha
  change V < a at ha
  have ha0 := hV.trans_lt ha
  let t := 2*lam / (2*a+b*lam)
  have ht : 0 < t := by unfold t; positivity
  have hbt : t*b < 2 := by
    unfold t
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  refine (bnMany μ m U hi h2 hind b t lam hb ht hbt hub).trans (Real.exp_le_exp.mpr ?_)
  calc
    -t * lam + t^2 / (2-t*b) * V ≤ -t * lam + t^2 / (2-t*b) * a :=
      add_le_add_right (mul_le_mul_of_nonneg_left ha.le
        (div_nonneg (sq_nonneg t) (sub_nonneg.mpr hbt.le))) _
    _ = -(lam^2) / (2*a+b*lam) := by
      have hid : 2-t*b = 4*a/(2*a+b*lam) := by
        unfold t
        field_simp
        ring
      rw [hid]
      unfold t
      field_simp
      ring

end Sub.S10968

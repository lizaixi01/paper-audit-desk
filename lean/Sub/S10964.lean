import Audit.A10907
import Audit.A10907s11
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

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10964

open Audit.A10907 Audit.A10907s11
open MeasureTheory ProbabilityTheory Filter
open scoped Real Topology ENNReal NNReal

private def splitSamples {N : ℕ} (z : Fin N → ℝ × ℝ) : Samples N :=
  fun k => if k.2 then (z k.1).2 else (z k.1).1

private noncomputable def noisePairs (N : ℕ) : Measure (Fin N → ℝ × ℝ) :=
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

private noncomputable def varHalf (σ : ℝ) : ℝ≥0 :=
  (NNReal.mk (σ^2) (sq_nonneg _)) * (1/2)

private noncomputable def radial (p : ℝ × ℝ) := Real.sqrt (p.1^2 + p.2^2)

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




private theorem mrcCont (L : ℕ) : Continuous (independentMRC L) := by
  unfold independentMRC
  fun_prop

private theorem integratedPoly (L : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..x, ∑ k ∈ Finset.range L, (1 / (k.factorial : ℝ)) * t^k) =
    (∑ k ∈ Finset.range (L+1), (1 / (k.factorial : ℝ)) * x^k) - 1 := by
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (show Continuous (fun t : ℝ => 1 / (i.factorial : ℝ) * t^i) by fun_prop).intervalIntegrable _ _)]
  rw [Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul, add_sub_cancel_right]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [intervalIntegral.integral_const_mul, integral_pow,zero_pow (Nat.succ_ne_zero i),
    sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem mrcStep (L : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..x, Real.exp (t-x) * independentMRC L t) =
      independentMRC (L+1) x := by
  let fs := fun t : ℝ => ∑ k ∈ Finset.range L, (1 / (k.factorial : ℝ)) * t^k
  have he (t : ℝ) : Real.exp (t-x) * independentMRC L t =
      Real.exp t * Real.exp (-x) - Real.exp (-x) * fs t := by
    change Real.exp (t-x) * (1 - Real.exp (-t) * fs t) = _
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg t]
    field_simp
  simp_rw [he]
  have hf : Continuous fs := by unfold fs; fun_prop
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun t => Real.exp t * Real.exp (-x)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t => Real.exp (-x) * fs t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, integral_exp, Real.exp_zero,
    intervalIntegral.integral_const_mul]
  dsimp only [fs]
  rw [integratedPoly, Real.exp_neg]
  unfold independentMRC
  rw [Real.exp_neg]
  field_simp
  ring

private theorem mrcRadial (L : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ r in (0:ℝ)..Real.sqrt x, (2*r * Real.exp (-(r^2))) * independentMRC L (x-r^2)) =
      independentMRC (L+1) x := by
  let g := fun t : ℝ => Real.exp (t-x) * independentMRC L t
  have hg : Continuous g := by
    exact (Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul (mrcCont L)
  have hd (t : ℝ) (_ : t ∈ Set.uIcc 0 (Real.sqrt x)) :
      HasDerivAt (fun r => x - r^2) (-(2*t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_sub x)
  have h := intervalIntegral.integral_comp_mul_deriv hd (by fun_prop) hg
  rw [Real.sq_sqrt hx.le, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero,
    intervalIntegral.integral_symm (a:=0) (b:=x)] at h
  have e (r : ℝ) : (g ∘ fun s => x - s^2) r * (-(2*r)) =
      -(2*r * Real.exp (-(r^2)) * independentMRC L (x-r^2)) := by
    simp only [Function.comp_apply, g, show x-r^2-x = -(r^2) by ring]
    ring
  simp only [e, intervalIntegral.integral_neg, neg_inj] at h
  exact h.trans (mrcStep L x)

private instance noiseProb (n : ℕ) : IsProbabilityMeasure (noisePairs n) := by
  unfold noisePairs
  infer_instance

private noncomputable def energy {n : ℕ} (z : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i, ((z i).1^2 + (z i).2^2)

private noncomputable def tailMass (n : ℕ) (x : ℝ) :=
  noisePairs n {z | energy z < x}

set_option maxHeartbeats 700000 in
private theorem oneMore (n : ℕ) (x : ℝ) :
    tailMass (n+1) x =
      ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (rayFactor 1 r) * tailMass n (x-r^2) := by
  let Z := (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))
  let A := {z : Fin (n+1) → ℝ × ℝ | energy z < x}
  let B := {u : (ℝ × ℝ) × (Fin n → ℝ × ℝ) | u.1.1^2 + u.1.2^2 + energy u.2 < x}
  have mA : MeasurableSet A := by
    apply measurableSet_lt _ measurable_const
    unfold energy
    fun_prop
  have mB : MeasurableSet B := by
    apply measurableSet_lt _ measurable_const
    unfold energy
    fun_prop
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => Z) 0).symm
  have step : tailMass (n+1) x = Z.prod (noisePairs n) B := by
    change (Measure.pi (fun _ : Fin (n+1) => Z)) A = Z.prod (Measure.pi (fun _ : Fin n => Z)) B
    rw [← mp.measure_preimage mA.nullMeasurableSet]
    congr 1
    ext z
    simp [B,A,energy,MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv,Fin.sum_univ_succ]
  let F : ℝ → ℝ≥0∞ := fun r => tailMass n (x-r^2)
  have hm : Measurable F := by
    let T := {u : ℝ × (Fin n → ℝ × ℝ) | energy u.2 < x-u.1^2}
    have hT : MeasurableSet T := by
      apply measurableSet_lt
      · unfold energy; fun_prop
      · fun_prop
    change Measurable (fun r : ℝ => noisePairs n (Prod.mk r ⁻¹' T))
    exact measurable_measure_prodMk_left (ν := noisePairs n) hT
  rw [step,Measure.prod_apply mB, ← pairRad 1 (by norm_num) F hm]
  apply lintegral_congr
  intro p
  simp only [one_mul, F, radial, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), tailMass]
  congr 1
  ext z
  simp only [B,Set.mem_preimage,Set.mem_ofPred_eq]
  rw [lt_sub_iff_add_lt']

set_option maxHeartbeats 700000 in
private theorem tailEq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (tailMass n x).toReal = independentMRC n x := by
  induction n generalizing x with
  | zero =>
    have he : {z : Fin 0 → ℝ × ℝ | energy z < x} = Set.univ := by
      ext z
      simp [energy, hx]
    simp [tailMass,he,independentMRC]
  | succ n ih =>
    let H := fun r : ℝ => (2*r * Real.exp (-(r^2))) * independentMRC n (x-r^2)
    have hH : Continuous H := by
      exact (show Continuous (fun r : ℝ => 2*r*Real.exp (-(r^2))) by fun_prop).mul
        ((mrcCont n).comp (show Continuous (fun r : ℝ => x-r^2) by fun_prop))
    have hr : ∀ r ∈ Set.Ioo 0 (Real.sqrt x), 0 < x-r^2 := by
      intro r hr
      exact sub_pos.mpr ((Real.lt_sqrt hr.1.le).mp hr.2)
    have h0 : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 (Real.sqrt x))] H := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r h
      change 0 ≤ 2*r * Real.exp (-(r^2)) * independentMRC n (x-r^2)
      rw [← ih (hr r h)]
      have := h.1
      positivity
    rw [oneMore, ← mrcRadial n hx, intervalIntegral.integral_of_le (Real.sqrt_nonneg _),
      integral_Ioc_eq_integral_Ioo, integral_eq_lintegral_of_nonneg_ae h0 hH.aestronglyMeasurable]
    have hi := setLIntegral_indicator (μ := volume) (t:=Set.Ioi (0:ℝ))
      (measurableSet_Iio (a:=Real.sqrt x)) (fun r => ENNReal.ofReal (H r))
    rw [Set.inter_comm,Set.Ioi_inter_Iio] at hi
    rw [← hi]
    congr 1
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr'
    change 0 < r at hr'
    by_cases h : r < Real.sqrt x
    · rw [Set.indicator_of_mem (show r ∈ Set.Iio (Real.sqrt x) from h)]
      dsimp only [H,rayFactor]
      rw [one_pow,div_one,div_one, ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r * Real.exp (-(r^2))),
        ← ih (hr r ⟨hr', h⟩), ENNReal.ofReal_toReal (by unfold tailMass; exact measure_ne_top _ _)]
    · rw [Set.indicator_of_notMem (show r ∉ Set.Iio (Real.sqrt x) from h)]
      have hu : x ≤ r^2 := (Real.sqrt_le_iff.mp (le_of_not_gt h)).2
      have ht : {z : Fin n → ℝ × ℝ | energy z < x-r^2} = ∅ := by
        ext z
        have hb : 0 ≤ energy z := Finset.sum_nonneg fun i _ => by positivity
        exact iff_of_false (not_lt_of_ge ((sub_nonpos.mpr hu).trans hb)) (Set.notMem_empty _)
      simp [tailMass,ht]

private theorem sameMRC (L : ℕ) {x : ℝ} (hx : 0 < x) :
    mrcOut L x = independentMRC L x := by
  let S := {z : Samples L | (∑ i : Fin L, ((z (i,false))^2 + (z (i,true))^2)) < x}
  have hm : MeasurableSet S := by
    apply measurableSet_lt _ measurable_const
    fun_prop
  change (sourceLaw L S).toReal = _
  rw [← (splitLaw L).measure_preimage hm.nullMeasurableSet]
  exact tailEq L hx

private theorem mrcPositive (L : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < independentMRC L x / (1 - Real.exp (-x)) := by
  have hd : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  refine div_pos (sub_pos.mpr ?_) (sub_pos.mpr hd)
  have ha := Real.sum_le_exp_of_nonneg hx.le (L+1)
  rw [Finset.sum_range_succ] at ha
  have hs : (∑ i ∈ Finset.range L, x^i/(i.factorial : ℝ)) < Real.exp x :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity : (0:ℝ) < x^L/(L.factorial : ℝ))) ha
  have ht := mul_lt_mul_of_pos_left hs (Real.exp_pos (-x))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at ht
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using ht

private theorem sameFactor (κ m x : ℝ) : upperFactor κ m x = branchFactor κ x m := by
  unfold upperFactor branchFactor
  rw [neg_div]
  rfl

private theorem sameOutage {n : ℕ} (μ : Fin n → ℝ) (x m : ℝ)
    (hm : 0 < m) (hu : m < 1) (ha : ∀ i, |μ i| = m) :
    outageIntegral μ x = Audit.A10907s11.outage μ x := by
  have hf (i : Fin n) (t : ℝ) :
      condBelow (μ i) t (Real.sqrt x) =
      riceBelow (Real.sqrt (2 * (μ i)^2 / (1 - (μ i)^2)) * Real.sqrt t)
        (Real.sqrt (2 / (1 - (μ i)^2)) * Real.sqrt x) := by
    have h1 : (μ i)^2 ≠ 1 := by
      rw [←sq_abs, ha i]
      nlinarith
    rw [condBelow, ite_eq_right h1, marcum, sub_sub_cancel]
    rfl
  unfold outageIntegral Audit.A10907s11.outage
  simp only [hf]

theorem solution : Audit.A10907.claim_11 ↔ Audit.A10907s11.claim_1 := by
  constructor
  · intro h n L x κ m hn hL hx hk hr hr' hm hu μ ha hb _hv hN
    let : NeZero n := ⟨hn.ne'⟩
    let : NeZero L := ⟨hL.ne'⟩
    have a := h n L μ m x 1 κ hx one_pos hk hr hr' hm hu ha
    simp only [div_one] at a
    rw [sameFactor, sameMRC L hx, sameOutage μ _ m hm hu ha] at a
    exact a hb hN
  · intro h n L _ _ μ m γ Γ κ hγ hΓ hk hr hr' hm hu ha
    have hx := div_pos hγ hΓ
    dsimp only
    rw [sameFactor, sameMRC L hx, sameOutage μ _ m hm hu ha]
    intro hb hN
    exact h n L (γ/Γ) κ m (Nat.pos_of_ne_zero (NeZero.ne n))
      (Nat.pos_of_ne_zero (NeZero.ne L)) hx hk hr hr' hm hu μ ha hb (mrcPositive L hx) hN

end Sub.S10964

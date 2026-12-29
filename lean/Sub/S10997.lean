import Audit.A10907
import Audit.A10907s2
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

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10997

open Audit.A10907 Audit.A10907s2 MeasureTheory ProbabilityTheory Filter
open scoped Real Topology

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

private theorem sameMod (x : ℝ) : modBesselZero x = modifiedZero x := by
  have h0 : (∫ u in (0:ℝ)..π, Real.exp (-(x * Real.cos u))) =
      ∫ u in (0:ℝ)..π, Real.exp (x * Real.cos u) := by
    simpa only [Real.cos_pi_sub, mul_neg, sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
        (fun u => Real.exp (x * Real.cos u)) π)
  have ha : (∫ u in (0:ℝ)..π, Real.cosh (x * Real.cos u)) =
      ∫ u in (0:ℝ)..π, Real.exp (x * Real.cos u) := by
    simp only [Real.cosh_eq]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add, h0]
    · ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hb := average x Real.cos (fun _ => 1) Real.cosh Real.continuous_cos Real.abs_cos_le_one
    (by simp) cosWall (by intro w; simpa using Real.hasSum_cosh w)
  rw [ha] at hb
  simpa only [one_mul, modBesselZero, modifiedZero] using hb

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

private theorem samePort (n : ℕ) (W : ℝ) (i : Fin (n+1)) :
    portCoeff W i.succ = portCorr (n+1) W i := by
  simp only [portCorr, portCoeff, Fin.succ_ne_zero, ite_false, Fin.val_succ, Nat.cast_add,
    Nat.cast_one, sameBessel]
  congr 1
  ring

private theorem ampMeas {n : ℕ} (σ : ℝ) (μ : Fin n → ℝ) :
    Measurable (channelAmp σ μ) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  all_goals
    simp only [channelAmp, Fin.cases_zero, Fin.cases_succ]
    fun_prop

private theorem sameAmp {n : ℕ} (σ W : ℝ) (hs : 0 < σ) :
    channelAmp σ (portCorr (n+1) W) ∘ splitSamples = @envelope n σ W := by
  funext z i
  have he (a b : ℝ) : σ * Real.sqrt (a^2+b^2) =
      Real.sqrt ((σ*a)^2 + (σ*b)^2) := by
    rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [channelAmp, envelope, splitSamples, portCoeff, he]
  · simp only [Function.comp_apply, channelAmp, Fin.cases_succ, envelope, samePort]
    exact he _ _

private theorem sameLaw (n : ℕ) (σ W : ℝ) (hs : 0 < σ) :
    ampLaw σ (portCorr (n+1) W) = (sampleLaw n).map (envelope σ W) := by
  rw [ampLaw, ← (splitLaw (n+2)).map_eq, Measure.map_map (ampMeas _ _) (splitLaw _).measurable,
    sameAmp σ W hs]
  rfl


private theorem corrRange (n : ℕ) {W : ℝ} (hW : 0 < W) (i : Fin (n+1)) :
    portCorr (n+1) W i ^ 2 < 1 := by
  apply smallJ
  positivity

private theorem zeroWidth {n : ℕ} {W : ℝ} (hW : 0 ≤ W)
    (hμ : ∀ i, portCorr (n+1) W i ^ 2 < 1) : 0 < W := by
  refine hW.lt_of_ne (fun e => ?_)
  subst W
  simpa [portCorr, atZero] using hμ 0

private theorem sameDensityTwo (σ W : ℝ) (r : Fin 2 → ℝ) :
    (if 0 ≤ r 0 ∧ 0 ≤ r 1 then ENNReal.ofReal
        ((4*r 0*r 1/(σ^4*(1-(portCorr 1 W 0)^2))) * Real.exp (-(r 0)^2/σ^2) *
          Real.exp (-((r 1)^2 + (portCorr 1 W 0)^2*(r 0)^2)/(σ^2*(1-(portCorr 1 W 0)^2))) *
          modBesselZero (2*(portCorr 1 W 0)*r 0*r 1/(σ^2*(1-(portCorr 1 W 0)^2)))) else 0) =
      ENNReal.ofReal (twoPortDensity σ W r) := by
  have hport : portCoeff (n:=0) W 1 = portCorr 1 W 0 := samePort 0 W 0
  unfold twoPortDensity
  dsimp only
  split
  · simp only [hport, sameMod]
  · simp

theorem solution : Audit.A10907.claim_2 ↔ Audit.A10907s2.claim_1 := by
  constructor
  · intro h σ W hs hw
    have he := h W σ hw.le hs (corrRange 0 hw 0)
    rw [sameLaw 0 σ W hs, funext (sameDensityTwo σ W)] at he
    exact he
  · intro h W σ hw hs m hm
    have ha : ∀ i, portCorr 1 W i ^ 2 < 1 := by
      intro i
      rw [Subsingleton.elim i 0]
      exact hm
    have hp : 0 < W := zeroWidth (n:=0) hw ha
    unfold m
    rw [sameLaw 0 σ W hs, funext (sameDensityTwo σ W)]
    exact h σ W hs hp

end Sub.S10997

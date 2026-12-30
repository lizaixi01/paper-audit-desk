import Audit.A10907
import Audit.A10907s9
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
namespace Sub.S11069

open Audit.A10907 Audit.A10907s9 MeasureTheory ProbabilityTheory Filter
open scoped Real Topology ENNReal NNReal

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


private theorem sameEvent {n : ℕ} (μ : Fin n → ℝ) {σ Θ γ : ℝ}
    (hs : 0 < σ) (hΘ : 0 < Θ) (_hg : 0 ≤ γ) :
    outage σ Θ γ μ = (ampLaw σ μ).real {x | ∀ k, x k < Real.sqrt (γ/Θ)} := by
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


private theorem sameLimit {W σ Θ γ : ℝ} (hs : 0 < σ) (ht : 0 < Θ) (hg : 0 ≤ γ) :
    Tendsto (fun n : ℕ => outage σ Θ γ (portCorr n W)) atTop (𝓝 0) ↔
    Tendsto (fun n : ℕ => idealOut n σ W Θ γ) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have he (n : ℕ) : outage σ Θ γ (portCorr (n+1) W) = idealOut n σ W Θ γ := by
    have hm : MeasurableSet {x : Fin (n+2) → ℝ | ∀ k, x k < Real.sqrt (γ/Θ)} := by
      rw [show {x : Fin (n+2) → ℝ | ∀ k, x k < Real.sqrt (γ/Θ)} =
          ⋂ k, {x | x k < Real.sqrt (γ/Θ)} by ext; simp]
      exact MeasurableSet.iInter fun k => measurableSet_lt (measurable_pi_apply k) measurable_const
    have me : Measurable (@envelope n σ W) := by
      rw [← sameAmp σ W hs]
      exact (ampMeas _ _).comp (splitLaw _).measurable
    rw [sameEvent _ hs ht hg,measureReal_def,sameLaw _ _ _ hs,Measure.map_apply me hm]
    rfl
  simp only [he]

theorem solution : Audit.A10907.claim_9 ↔ Audit.A10907s9.claim_1 := by
  constructor
  · intro h σ W Θ γ hs hw ht hg hμ
    refine (sameLimit hs ht hg).mp (h W σ Θ γ hw.le hs ht hg ?_)
    rintro (_|n) i
    · exact Fin.elim0 i
    · rw [← samePort n W i]
      exact hμ n i
  · intro h W σ Θ γ hw hs ht hg hμ
    have hw' : 0 < W := by
      refine lt_of_le_of_ne hw ?_
      rintro rfl
      simpa [portCorr,atZero] using hμ 1 0
    refine (sameLimit hs ht hg).mpr (h σ W Θ γ hs hw' ht hg ?_)
    intro n i
    rw [samePort]
    exact hμ (n+1) i

end Sub.S11069

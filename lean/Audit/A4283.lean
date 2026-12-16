import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Group.Hom
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Module.Submodule.Equiv

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4283

universe u

open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVFrequentEvents.tvHigh (failure : ℕ → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, failure n ≤ K * (n : ℝ) ^ (-c)

open TVFrequentEvents in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVFrequentEvents.tvOverwhelming (failure : ℕ → ℝ) : Prop :=
  ∀ c > (0 : ℝ), ∃ K > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, failure n ≤ K * (n : ℝ) ^ (-c)

open TVFrequentEvents in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVFrequentEvents.tvPolynomial (m : ℕ → ℕ) : Prop :=
  ∃ d ≥ (0 : ℝ), ∃ B > (0 : ℝ), ∃ N : ℕ,
    ∀ n ≥ N, (m n : ℝ) ≤ B * (n : ℝ) ^ d

open TVFrequentEvents in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVFrequentEvents.tvUniformOverwhelming {m : ℕ → ℕ}
    (failure : (n : ℕ) → Fin (m n) → ℝ) : Prop :=
  ∀ c > (0 : ℝ), ∃ K > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
    ∀ i, failure n i ≤ K * (n : ℝ) ^ (-c)

open TVFrequentEvents in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVFrequentEvents.tvUniformHigh {m : ℕ → ℕ}
    (failure : (n : ℕ) → Fin (m n) → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
    ∀ i, failure n i ≤ K * (n : ℝ) ^ (-c)

open TVFrequentEvents in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVFrequentEvents.tvRemark4Overwhelming : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    (m : ℕ → ℕ) (E : (n : ℕ) → Fin (m n) → Set Ω),
    (∀ n, IsProbabilityMeasure (μ n)) →
    (∀ n i, MeasurableSet (E n i)) →
    tvPolynomial m →
    tvUniformOverwhelming (fun n i => (μ n).real (E n i)ᶜ) →
      tvOverwhelming (fun n => (μ n).real (⋂ i, E n i)ᶜ)

open TVFrequentEvents in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
theorem TVFrequentEvents.tvRemark4OverwhelmingProof : tvRemark4Overwhelming := by
  intro Ω _ μ m E hμ _ hpoly hE C hC
  obtain ⟨D, hD, B, hB, N, hm⟩ := hpoly
  obtain ⟨K, hK, N', hf⟩ := hE (C + D) (by linarith)
  refine ⟨B * K, mul_pos hB hK, max 1 (max N N'), ?_⟩
  intro n hn
  have n_pos : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_left 1 (max N N')).trans hn))
  have hN : N ≤ n := (le_max_left N N').trans ((le_max_right 1 _).trans hn)
  have hN' : N' ≤ n := (le_max_right N N').trans ((le_max_right 1 _).trans hn)
  have : IsProbabilityMeasure (μ n) := hμ n
  calc
    (μ n).real (⋂ i, E n i)ᶜ = (μ n).real (⋃ i, (E n i)ᶜ) := by
      rw [Set.compl_iInter]
    _ ≤ ∑ i, (μ n).real (E n i)ᶜ := measureReal_iUnion_fintype_le (fun i => (E n i)ᶜ)
    _ ≤ ∑ _i : Fin (m n), K * (n : ℝ) ^ (-(C + D)) :=
      Finset.sum_le_sum (fun i _ => hf n hN' i)
    _ = (m n : ℝ) * (K * (n : ℝ) ^ (-(C + D))) := by simp
    _ ≤ (B * (n : ℝ) ^ D) * (K * (n : ℝ) ^ (-(C + D))) :=
      mul_le_mul_of_nonneg_right (hm n hN)
        (mul_nonneg hK.le (Real.rpow_nonneg n_pos.le _))
    _ = B * K * (n : ℝ) ^ (-C) := by
      rw [← show D + -(C + D) = -C by ring, Real.rpow_add n_pos]
      ring

open TVFrequentEvents in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVFrequentEvents.tvRemark4High : Prop :=
  ∃ (μ : ℕ → Measure ℕ) (m : ℕ → ℕ) (E : (n : ℕ) → Fin (m n) → Set ℕ),
    (∀ n, IsProbabilityMeasure (μ n)) ∧
    (∀ n i, MeasurableSet (E n i)) ∧
    tvPolynomial m ∧
    tvUniformHigh (fun n i => (μ n).real (E n i)ᶜ) ∧
    ¬ tvHigh (fun n => (μ n).real (⋂ i, E n i)ᶜ)

open TVFrequentEvents in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
theorem TVFrequentEvents.tvRemark4HighProof : tvRemark4High := by
  let μ (n : ℕ) := uniformOn (Finset.range (n + 1) : Set ℕ)
  let E (n : ℕ) (i : Fin (n + 1)) : Set ℕ := {i.val}ᶜ
  refine ⟨μ, fun n => n + 1, E, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    apply isProbabilityMeasure_uniformOn (Finset.range (n + 1)).finite_toSet
    exact ⟨0, by simp⟩
  · intro n i
    exact (MeasurableSet.singleton i.val).compl
  · refine ⟨1, zero_le_one, 2, by norm_num, 1, ?_⟩
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    rw [Real.rpow_one]
    linarith
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, ?_⟩
    intro n hn i
    have hi : i.val ∈ Finset.range (n + 1) := Finset.mem_range.mpr i.isLt
    have hs : Finset.range (n + 1) ∩ {i.val} = {i.val} :=
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hi)
    change (μ n).real ({i.val}ᶜ)ᶜ ≤ 1 * (n : ℝ) ^ (-(1 : ℝ))
    rw [compl_compl, Measure.real, show ({i.val} : Set ℕ) =
      (({i.val} : Finset ℕ) : Set ℕ) by simp]
    unfold μ
    rw [uniformOn_apply_finset, hs, Finset.card_singleton, Finset.card_range,
      ENNReal.toReal_div, Real.rpow_neg (by positivity), Real.rpow_one]
    simp only [Nat.cast_one, ENNReal.toReal_one, ENNReal.toReal_natCast, one_mul, one_div]
    exact inv_anti₀ (by positivity) (by push_cast; linarith)
  · rintro ⟨c, hc, K, hK, N, hlim⟩
    have full (n : ℕ) : (⋂ i, E n i)ᶜ = (Finset.range (n + 1) : Set ℕ) := by
      rw [Set.compl_iInter]
      ext x
      simp only [E, compl_compl, mem_iUnion, mem_singleton_iff, Finset.mem_coe, Finset.mem_range]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    have mass (n : ℕ) : (μ n).real (⋂ i, E n i)ᶜ = 1 := by
      rw [full, Measure.real]
      unfold μ
      rw [uniformOn_apply_finset, Finset.inter_self, Finset.card_range, ENNReal.div_self]
      · exact ENNReal.toReal_one
      · exact_mod_cast Nat.succ_ne_zero n
      · exact ENNReal.natCast_ne_top _
    have hz : Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-c)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_apply, mul_zero] using h.const_mul K
    have hevent := hz.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨n, hn, hlt⟩ := (eventually_ge_atTop N).and hevent |>.exists
    have hge := hlim n hn
    change (μ n).real (⋂ i, E n i)ᶜ ≤ K * (n : ℝ) ^ (-c) at hge
    rw [mass] at hge
    exact (not_lt_of_ge hge) hlt


noncomputable def TVTrigMoments.tvCot (θ : ℝ) : ℝ := Real.cos θ / Real.sin θ

open TVTrigMoments in
noncomputable def TVTrigMoments.tvTwoPointMoment (θ : ℝ) (k : ℕ) : ℝ :=
  Real.cos θ ^ 2 * Real.tan θ ^ k + Real.sin θ ^ 2 * (-tvCot θ) ^ k

open TVTrigMoments in
def TVTrigMoments.tvPrintedTrigonometricMoments : Prop :=
  ∀ θ : ℝ, -Real.pi / 2 < θ → θ < Real.pi / 2 → Real.sin θ ≠ 0 →
    tvTwoPointMoment θ 1 = 0 ∧ tvTwoPointMoment θ 2 = 1 ∧
      tvTwoPointMoment θ 3 = -2 * tvCot (2 * θ) ∧
      tvTwoPointMoment θ 4 = 4 / Real.sin (2 * θ) - 3

open TVTrigMoments in
theorem TVTrigMoments.tvPrintedTrigonometricMomentsRefuted : ¬ tvPrintedTrigonometricMoments := by
  intro h
  let θ := -(Real.pi / 4)
  have hsin : Real.sin θ = -(Real.sqrt 2 / 2) := by
    simp [θ, Real.sin_pi_div_four]
  have hcos : Real.cos θ = Real.sqrt 2 / 2 := by
    simp [θ, Real.cos_pi_div_four]
  have htan : Real.tan θ = -1 := by
    simp [θ, Real.tan_pi_div_four]
  have hdouble : Real.sin (2 * θ) = -1 := by
    rw [show 2 * θ = -(Real.pi / 2) by dsimp [θ]; ring, Real.sin_neg, Real.sin_pi_div_two]
  have hx : Real.sqrt 2 / 2 ≠ 0 := ne_of_gt (by positivity)
  have hcot : tvCot θ = -1 := by
    rw [tvCot, hsin, hcos, div_neg, div_self hx]
  have h4 := (h θ (by dsimp [θ]; linarith [Real.pi_pos])
    (by dsimp [θ]; linarith [Real.pi_pos]) (hsin ▸ neg_ne_zero.mpr hx)).2.2.2
  rw [tvTwoPointMoment, hsin, hcos, htan, hcot, hdouble] at h4
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  norm_num at h4
  nlinarith only [hs, h4]


open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
abbrev TVRandomMatrices.HMatrix (n : ℕ) := {A : Matrix (Fin n) (Fin n) ℂ // A.IsHermitian}

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
abbrev TVRandomMatrices.Upper (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≤ ij.2}
open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
abbrev TVRandomMatrices.StrictUpper (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
abbrev TVRandomMatrices.AtomIndex (n : ℕ) := Sum (Fin n) (StrictUpper n × Bool)

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVRandomMatrices.eigenvalue {n : ℕ} (A : HMatrix n) (i : Fin n) : ℝ :=
  A.property.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev)

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVRandomMatrices.coarse {n : ℕ} (A : HMatrix n) : HMatrix n :=
  ⟨((Real.sqrt n)⁻¹ : ℝ) • A.val, A.property.smul (isSelfAdjoint_iff.mpr (star_trivial _))⟩

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVRandomMatrices.fine {n : ℕ} (A : HMatrix n) : HMatrix n :=
  ⟨(Real.sqrt n : ℝ) • A.val, A.property.smul (isSelfAdjoint_iff.mpr (star_trivial _))⟩

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVRandomMatrices.semicircle (x : ℝ) : ℝ :=
  if |x| ≤ 2 then Real.sqrt (4 - x ^ 2) / (2 * Real.pi) else 0

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVRandomMatrices.count {n : ℕ} (A : HMatrix n) (s : Set ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => eigenvalue A i ∈ s)).card

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVRandomMatrices.entry {n : ℕ} (A : HMatrix n) (k : Upper n) : ℂ :=
  A.val k.val.1 k.val.2

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVRandomMatrices.atom {n : ℕ} (A : HMatrix n) : AtomIndex n → ℝ
  | .inl i => (A.val i i).re
  | .inr (k, false) => (A.val k.val.1 k.val.2).re
  | .inr (k, true) => (A.val k.val.1 k.val.2).im

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.ExpTail {K : Type} [MeasurableSpace K] [Norm K]
    (μ : Measure K) (power threshold : ℝ) : Prop :=
  ∀ t ≥ threshold, μ.real {x | t ^ power ≤ ‖x‖} ≤ Real.exp (-t)

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.C0 {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → HMatrix n) (power threshold : ℝ) : Prop :=
  0 < power ∧ 0 < threshold ∧ IsProbabilityMeasure μ ∧
    iIndepFun (fun k ω => entry (M ω) k) μ ∧
    (∀ k, Measurable (fun ω => entry (M ω) k) ∧
      Integrable (fun ω => entry (M ω) k) μ ∧
      Integrable (fun ω => ‖entry (M ω) k‖ ^ 2) μ ∧
      (∫ ω, entry (M ω) k ∂μ) = 0 ∧
      (∫ ω, ‖entry (M ω) k‖ ^ 2 ∂μ) = 1 ∧
      ExpTail (Measure.map (fun ω => entry (M ω) k) μ) power threshold)

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.AtomLaw (μ : Measure ℝ) (variance : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable (fun x : ℝ => x) μ ∧
  Integrable (fun x : ℝ => x ^ 2) μ ∧ (∫ x : ℝ, x ∂μ) = 0 ∧
  (∫ x : ℝ, x ^ 2 ∂μ) = variance

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.Wigner {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → HMatrix n) (off diag : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ AtomLaw off (1/2) ∧ AtomLaw diag 1 ∧
    (∃ C > (0 : ℝ), ∃ C' > (0 : ℝ), ExpTail off C C' ∧ ExpTail diag C C') ∧
    iIndepFun (fun k ω => atom (M ω) k) μ ∧
    (∀ k, Measurable (fun ω => atom (M ω) k)) ∧
    (∀ i : Fin n, Measure.map (fun ω => atom (M ω) (.inl i)) μ = diag) ∧
    (∀ p : StrictUpper n × Bool, Measure.map (fun ω => atom (M ω) (.inr p)) μ = off)

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.GUE {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → HMatrix n) : Prop :=
  Wigner μ M (gaussianReal 0 (1 / 2)) (gaussianReal 0 1)

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.Matches {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') (X : Ω → ℂ) (Y : Ω' → ℂ) (d : ℕ) : Prop :=
  ∀ a b : ℕ, a + b ≤ d →
    (∫ x, (X x).re ^ a * (X x).im ^ b ∂μ) =
    (∫ y, (Y y).re ^ a * (Y y).im ^ b ∂ν)

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVRandomMatrices.cdf {n : ℕ} (A : HMatrix n) (x : ℝ) : ℝ :=
  count (coarse A) (Iic x) / (n : ℝ)

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVRandomMatrices.semicircleCdf (x : ℝ) : ℝ :=
  ∫ y in (-2 : ℝ)..x, semicircle y

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.UniformBoundedAtoms {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (M : Ω → HMatrix n) (K : ℝ) : Prop :=
  ∀ k : Upper n, ∀ᵐ ω ∂μ, ‖entry (M ω) k‖ ≤ K

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.ConvergesInProbability {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℝ) (limit : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun n => μ.real {ω | ε ≤ |f n ω - limit|}) atTop (𝓝 0)

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.SharedMinors {Ω : Type} (M : (n : ℕ) → Ω → HMatrix n) : Prop :=
  ∃ X : Ω → ℕ → ℕ → ℂ, ∀ n ω i j, (M n ω).val i j = X ω i.val j.val

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.printedTheorem5 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner μ (M n) off diag) →
    ∀ x : ℝ, ConvergesInProbability μ (fun n ω => cdf (M n ω) x) (semicircleCdf x) ∧
      (SharedMinors M → ∀ᵐ ω ∂μ, Tendsto (fun n => cdf (M n ω) x) atTop
        (𝓝 (semicircleCdf x)))


open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.BulkIndices {n k : ℕ} (ε : ℝ) (index : Fin k → Fin n) : Prop :=
  StrictMono index ∧
    ∀ j, ε * (n : ℝ) ≤ ((index j).val + 1 : ℕ) ∧
      ((index j).val + 1 : ℕ) ≤ (1 - ε) * (n : ℝ)

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open scoped ContDiff in
def TVRandomMatrices.DerivativesBounded {k : ℕ} (G : (Fin k → ℝ) → ℝ) (B : ℕ → ℝ) : Prop :=
  ContDiff ℝ ∞ G ∧
  ∀ j ≤ 5, ∀ (x : Fin k → ℝ) (axes : Fin j → Fin k),
    |iteratedFDeriv ℝ j G x (fun l => Pi.single (axes l) 1)| ≤ B j

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.CompareSmoothEigenvalues
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n k : ℕ}
    (μ : Measure Ω) (ν : Measure Ω') (M : Ω → HMatrix n) (M' : Ω' → HMatrix n)
    (ε c : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ (G : (Fin k → ℝ) → ℝ) (index : Fin k → Fin n),
    DerivativesBounded G B → BulkIndices ε index →
    |(∫ ω, G (fun l => eigenvalue (fine (M ω)) (index l)) ∂μ) -
      (∫ ω, G (fun l => eigenvalue (fine (M' ω)) (index l)) ∂ν)| ≤ (n : ℝ) ^ (-c)

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.MatchEntries
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n : ℕ}
    (μ : Measure Ω) (ν : Measure Ω') (M : Ω → HMatrix n) (M' : Ω' → HMatrix n)
    (offOrder diagOrder : ℕ) : Prop :=
  ∀ k : Upper n, Matches μ ν (fun ω => entry (M ω) k) (fun ω => entry (M' ω) k)
    (if k.val.1 < k.val.2 then offOrder else diagOrder)

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.printedTheorem15 : Prop :=
  ∃ c > (0 : ℝ), ∃ A > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, 1 ≤ k →
    ∀ C C' : ℝ, 0 < C → 0 < C' → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
      (μ : Measure Ω) (ν : Measure Ω') (M : Ω → HMatrix n) (M' : Ω' → HMatrix n),
      C0 μ M C C' → C0 ν M' C C' →
      (MatchEntries μ ν M M' 4 2 →
        @CompareSmoothEigenvalues Ω Ω' _ _ n k μ ν M M' ε c (fun _ => (n : ℝ) ^ c)) ∧
      (MatchEntries μ ν M M' 3 2 →
        @CompareSmoothEigenvalues Ω Ω' _ _ n k μ ν M M' ε c
          (fun j => (n : ℝ) ^ (-A * j * c)))

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVRandomMatrices.printedPreTruncation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (C C' : ℝ),
    (∀ n, C0 μ (M n) C C') →
    ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      μ.real {ω | ∃ i j : Fin n, (Real.log n) ^ (C + 1) < ‖(M n ω).val i j‖} ≤
        K * (n : ℝ) ^ (-R)




open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
abbrev TVBulk.IndexFamily := (n : ℕ) → Fin (n + 1)

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def TVBulk.classicalLocation (a : ℝ) : ℝ :=
  sInf {x ∈ Icc (-2 : ℝ) 2 | a ≤ semicircleCdf x}

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
def TVBulk.NormalizedIndices (i : IndexFamily) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    Tendsto (fun n => (((i n).val + 1 : ℕ) : ℝ) / (n + 1 : ℝ)) atTop (𝓝 c)

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
def TVBulk.weaklyTends {Ω : Type} {E : Type} [MeasurableSpace Ω]
    [MeasurableSpace E] [PseudoMetricSpace E]
    (P : Measure Ω) (X : ℕ → Ω → E) (ν : Measure E) : Prop :=
  ∀ f : BoundedContinuousFunction E ℝ, Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (𝓝 (∫ x, f x ∂ν))

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def TVBulk.fluctuation {Ω : Type} (M : (n : ℕ) → Ω → HMatrix n)
    (i : IndexFamily) (n : ℕ) (ω : Ω) : ℝ :=
  let N : ℝ := (n + 1 : ℕ)
  let α := classicalLocation ((((i n).val + 1 : ℕ) : ℝ) / N)
  Real.sqrt ((4 - α ^ 2) / 2) * ((eigenvalue (fine (M (n + 1) ω)) (i n) -
    α * N) / Real.sqrt (Real.log N))

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
def TVBulk.printedTheorem19 : Prop :=
  ∀ c > (0 : ℝ), ∃ c' > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C C' : ℝ, 0 < C → 0 < C' →
    ∃ N : ℕ, ∀ n ≥ N, ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) (M : Ω → HMatrix (n + 1)),
      C0 P M C C' →
      ∀ i : Fin n, ε * (n + 1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) →
        ((i.val + 1 : ℕ) : ℝ) ≤ (1 - ε) * (n + 1 : ℝ) →
        P.real {ω | eigenvalue (fine (M ω)) i.succ -
          eigenvalue (fine (M ω)) i.castSucc ≤ (n + 1 : ℝ) ^ (-c)} ≤ (n + 1 : ℝ) ^ (-c')

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
def TVBulk.printedTheorem20 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (i : IndexFamily),
    (∀ n, GUE μ (M n)) → NormalizedIndices i →
    weaklyTends μ (fluctuation M i) (gaussianReal 0 1)

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
def TVBulk.Gaussian34Moments (off : Measure ℝ) : Prop :=
  Integrable (fun x : ℝ => x ^ 4) off ∧
    (∫ x, x ^ 3 ∂off) = 0 ∧ (∫ x, x ^ 4 ∂off) = 3/4

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
def TVBulk.printedCorollary21 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ) (i : IndexFamily),
    (∀ n, Wigner μ (M n) off diag) → NormalizedIndices i → Gaussian34Moments off →
    weaklyTends μ (fluctuation M i) (gaussianReal 0 1)

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
def TVBulk.printedClassicalLocationRate : Prop :=
  ∃ δ > (0 : ℝ),
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner μ (M n) off diag) →
    ∃ K > (0 : ℝ), Tendsto (fun n =>
      μ.real {ω | ∃ i : Fin n,
        K * (n : ℝ) ^ (-δ) <
        |eigenvalue (coarse (M n ω)) i -
          classicalLocation ((((i.val + 1 : ℕ) : ℝ)) / (n : ℝ))|}) atTop (𝓝 0)

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def TVBulk.spectralRadius {n : ℕ} (A : HMatrix n) : ℝ := by
  classical
  exact sSup (Set.range fun i : Fin n => |eigenvalue A i|)

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
def TVBulk.printedLargestAbsoluteEigenvalue : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner μ (M n) off diag) →
    ConvergesInProbability μ (fun n ω => spectralRadius (M n ω) / (2 * Real.sqrt n)) 1

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
def TVBulk.printedTheorem32 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner μ (M n) off diag) → (∫ x, x ^ 3 ∂off) = 0 →
    ∀ c ε : ℝ, 0 < c → 0 < ε → ∃ K > (0 : ℝ), Tendsto (fun n =>
      μ.real {ω | ∃ i : Fin n,
        ε * (n : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) ∧
        ((i.val + 1 : ℕ) : ℝ) ≤ (1-ε) * (n : ℝ) ∧
        K * (n : ℝ) ^ (-1+c) <
        |eigenvalue (coarse (M n ω)) i -
          classicalLocation ((((i.val + 1 : ℕ) : ℝ)) / (n : ℝ))|}) atTop (𝓝 0)

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
def TVBulk.AtLeastThreeAtoms (off : Measure ℝ) : Prop :=
  ∃ x y z : ℝ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    x ∈ off.support ∧ y ∈ off.support ∧ z ∈ off.support

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def TVBulk.detShift {n : ℕ} (A : HMatrix n) (z : ℂ) : ℂ :=
  (A.val - (((Real.sqrt n : ℝ) : ℂ) * z) • (1 : Matrix (Fin n) (Fin n) ℂ)).det

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def TVBulk.semicirclePotential (z : ℂ) : ℝ :=
  ∫ y in (-2 : ℝ)..2, Real.log ‖(y : ℂ) - z‖ * semicircle y

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
def TVBulk.printedTheorem34 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner μ (M n) off diag) →
    (∫ x, x ^ 3 ∂off) = 0 → AtLeastThreeAtoms off →
    ∃ c > (0 : ℝ),
      Tendsto (fun n : ℕ => μ.real {ω |
        (M n ω).val.det = 0 ∨
        (n : ℝ) ^ (1-c) ≤ |Real.log ‖(M n ω).val.det‖ -
          Real.log (Real.sqrt (Nat.factorial n))|}) atTop (𝓝 0) ∧
      ∀ z : ℂ, Tendsto (fun n : ℕ => μ.real {ω |
        detShift (M n ω) z = 0 ∨
        (n : ℝ) ^ (1-c) ≤ |Real.log ‖detShift (M n ω) z‖ - (n : ℝ) / 2 * Real.log n -
          (n : ℝ) * semicirclePotential z|}) atTop (𝓝 0)




open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
noncomputable def TVReplacement.basedProjection {n : ℕ} (A : HMatrix n)
    (indices : Fin n → Prop) [DecidablePred indices] :
    Matrix (Fin n) (Fin n) ℂ :=
  let U := A.property.eigenvectorUnitary
  let toPos := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) : Fin (Fintype.card (Fin n)) ≃ Fin n).symm
  U.val * Matrix.diagonal (fun j =>
    if indices (Fin.cast (Fintype.card_fin n) (toPos j)).rev then 1 else 0) * U.valᴴ

open TVReplacement in
open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
noncomputable def TVReplacement.qValue {n : ℕ} (A : HMatrix n) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, |eigenvalue A j - eigenvalue A i|⁻¹ ^ 2

open TVReplacement in
open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
noncomputable def TVReplacement.vectorNorm {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖

open TVReplacement in
open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
def TVReplacement.MatrixFamily {n : ℕ} (A : ℂ → HMatrix n) (p q : Fin n → ℂ) : Prop :=
  vectorNorm p = 1 ∧ vectorNorm q = 1 ∧
  ∀ z, (A z).val = (A 0).val + z • Matrix.vecMulVec p (fun i => conj (q i)) +
    conj z • Matrix.vecMulVec q (fun i => conj (p i))

open TVReplacement in
open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
def TVReplacement.OnGrid (n : ℕ) (C : ℝ) (z : ℂ) : Prop :=
  ∃ a b : ℤ, z.re = a * (n : ℝ) ^ (-C) ∧ z.im = b * (n : ℝ) ^ (-C)

open TVReplacement in
open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
noncomputable def TVReplacement.atIndexProjection {n : ℕ} (A : HMatrix n) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℂ := by
  classical
  exact basedProjection A (fun j => eigenvalue A j = eigenvalue A i)

open TVReplacement in
open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
noncomputable def TVReplacement.bandProjection {n : ℕ} (A : HMatrix n) (i : Fin n) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℂ := by
  classical
  exact basedProjection A (fun l => ∃ j : Fin n, eigenvalue A l = eigenvalue A j ∧
    (2 : ℝ) ^ a ≤ |(j.val : ℝ) - i.val| ∧ |(j.val : ℝ) - i.val| < (2 : ℝ) ^ (a+1))

open TVReplacement in
open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
def TVReplacement.GoodAt {n : ℕ} (A : HMatrix n) (p q : Fin n → ℂ) (ε : ℝ) (i : Fin n) : Prop :=
  (∀ j : Fin n, (n : ℝ) ^ ε ≤ |(j.val : ℝ) - i.val| →
    (n : ℝ)^(-ε) * |(j.val : ℝ) - i.val| ≤ |eigenvalue A j - eigenvalue A i|) ∧
  vectorNorm (atIndexProjection A i *ᵥ p) ≤ (n : ℝ)^(-1/2+ε) ∧
  vectorNorm (atIndexProjection A i *ᵥ q) ≤ (n : ℝ)^(-1/2+ε) ∧
  ∀ a : ℝ, 0 ≤ a →
    vectorNorm (bandProjection A i a *ᵥ p) ≤ (2 : ℝ)^(a/2) * (n : ℝ)^(-1/2+ε) ∧
    vectorNorm (bandProjection A i a *ᵥ q) ≤ (2 : ℝ)^(a/2) * (n : ℝ)^(-1/2+ε)

open TVReplacement in
open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
def TVReplacement.GoodConfiguration {n k : ℕ} (A : ℂ → HMatrix n) (p q : Fin n → ℂ)
    (ε C : ℝ) (idx : Fin k → Fin n) : Prop :=
  MatrixFamily A p q ∧ ∀ z : ℂ, ‖z‖ ≤ (n : ℝ)^(1/2+ε) → OnGrid n C z →
    ∀ l, GoodAt (A z) p q ε (idx l)

open TVReplacement in
open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
abbrev TVReplacement.TestInput (k : ℕ) := (Fin k ⊕ Fin k) → ℝ

open TVReplacement in
open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
open scoped ContDiff in
def TVReplacement.SwapTest {k : ℕ} (n : ℕ) (ε : ℝ) (G : TestInput k → ℝ) (B : ℕ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ G {x | ∀ j : Fin k, 0 ≤ x (.inr j)} ∧
    (∀ x : TestInput k, (∃ j, (n : ℝ)^ε < x (.inr j)) → G x = 0) ∧
    (∀ j ≤ 5, ∀ (x : TestInput k) (axes : Fin j → Fin k ⊕ Fin k),
      (∀ l, 0 ≤ x (.inr l)) →
      |iteratedFDerivWithin ℝ j G {y | ∀ l : Fin k, 0 ≤ y (.inr l)}
        x (fun l => Pi.single (axes l) 1)| ≤ B j)

open TVReplacement in
open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
noncomputable def TVReplacement.swapFunction {n k : ℕ} (A : ℂ → HMatrix n) (idx : Fin k → Fin n)
    (G : TestInput k → ℝ) (z : ℂ) : ℝ := by
  classical
  
  exact if ∃ j : Fin k, ∃ l : Fin n, l ≠ idx j ∧
      eigenvalue (A z) l = eigenvalue (A z) (idx j) then 0
    else G (Sum.elim (fun j => eigenvalue (A z) (idx j)) (fun j => qValue (A z) (idx j)))

open TVReplacement in
open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
def TVReplacement.printedProposition46 : Prop :=
  ∃ C₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ D ≥ (0 : ℝ),
    ∀ k : ℕ, 1 ≤ k → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∃ K > (0 : ℝ),
    ∀ n ≥ N, ∀ (A : ℂ → HMatrix n) (p q : Fin n → ℂ) (idx : Fin k → Fin n),
      StrictMono idx → GoodConfiguration A p q ε C₁ idx →
    ∀ (r : ℕ), 2 ≤ r → r ≤ 4 →
    ∀ (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ᵐ z ∂μ, ‖z‖ ≤ (n : ℝ)^(1/2+ε)) →
      (∀ᵐ z ∂ν, ‖z‖ ≤ (n : ℝ)^(1/2+ε)) → Matches μ ν id id r →
    ∀ G : TestInput k → ℝ,
      let delta := |(∫ z, swapFunction A idx G z ∂μ) - (∫ z, swapFunction A idx G z ∂ν)|
      (SwapTest n ε G (fun _ => (n : ℝ)^ε) →
        delta ≤ K * (n : ℝ)^(-((r : ℝ)+1)/2 + D * ε)) ∧
      (SwapTest n ε G (fun j => (n : ℝ)^(-C * j * ε)) →
        delta ≤ K * (n : ℝ)^(-((r : ℝ)+1)/2 - ε))




open Filter Matrix in
open scoped Matrix BigOperators Topology in
abbrev TVBetterBound.Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
abbrev TVBetterBound.Z := ℝ × ℝ

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
noncomputable def TVBetterBound.perturbation {n : ℕ} (A B C : Square n) (z : Z) : Square n :=
  A + z.1 • B + z.2 • C

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
def TVBetterBound.orderedChart {n : ℕ} (A B C : Square n) (z₀ : Z)
    (lam : Z → Fin n → ℝ) (U : Z → Square n) : Prop :=
  ∀ᶠ z in 𝓝 z₀, Monotone (lam z) ∧ (U z)ᴴ * U z = 1 ∧ U z * (U z)ᴴ = 1 ∧
    perturbation A B C z = U z * diagonal (fun j => (lam z j : ℂ)) * (U z)ᴴ

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
noncomputable def TVBetterBound.projection {n : ℕ} (U : Square n) (p : Fin n → Prop)
    [DecidablePred p] : Square n :=
  U * diagonal (fun j => if p j then 1 else 0) * Uᴴ

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
noncomputable def TVBetterBound.R {n : ℕ} (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (z : Z) : Square n :=
  U z * diagonal (fun j => if j = i then 0 else ((lam z j : ℂ) - lam z i)⁻¹) * (U z)ᴴ

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
noncomputable def TVBetterBound.Frob {n : ℕ} (P : Square n) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖P i j‖ ^ 2)

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
noncomputable def TVBetterBound.Q {n : ℕ} (lam : Z → Fin n → ℝ) (i : Fin n) (z : Z) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, |lam z j - lam z i|⁻¹ ^ 2

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
noncomputable def TVBetterBound.component {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : Z → E) (z : Z) (m : Fin (k + 1)) : E :=
  iteratedFDeriv ℝ k f z (fun j => if j.val < m.val then (1,0) else (0,1))

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
noncomputable def TVBetterBound.derivNorm (k : ℕ) (f : Z → ℝ) (z : Z) : ℝ :=
  Real.sqrt (∑ m : Fin (k + 1), (component k f z m) ^ 2)

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
noncomputable def TVBetterBound.matrixDerivNorm {n : ℕ} (k : ℕ) (f : Z → Square n) (z : Z)
    (P P' : Square n) : ℝ :=
  Real.sqrt (∑ m : Fin (k + 1),
    (Frob (P * Matrix.of (fun i j : Fin n => component k (fun x => f x i j) z m) * P')) ^ 2)

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
def TVBetterBound.BetterInputs {n m : ℕ} (A B C : Square n) (z₀ : Z)
    (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ)
    (L v : ℝ) : Prop :=
  A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian ∧ orderedChart A B C z₀ lam U ∧
  (∀ j ≠ i, lam z₀ j ≠ lam z₀ i) ∧
  (∀ j, part j = none ↔ j = i) ∧
  (∀ α, 0 < r α ∧ 1 ≤ c α ∧
    ∀ j, part j = some α → r α ≤ |lam z₀ j - lam z₀ i|) ∧
  0 < L ∧ 0 < v ∧ (∑ α, c α ^ 2 / r α) ≤ L ∧
  (∀ α β, let Pα := projection (U z₀) (fun j => part j = some α)
          let Pβ := projection (U z₀) (fun j => part j = some β)
          Real.sqrt (Frob (Pα * B * Pβ) ^ 2 + Frob (Pα * C * Pβ) ^ 2) ≤ v * c α * c β)

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
def TVBetterBound.printedLemma57 : Prop :=
  ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z)
    (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ)
    (L v : ℝ), BetterInputs A B C z₀ lam U i part r c L v →
    let Pi := projection (U z₀) (fun j => j = i)
    let band := fun α : Fin m => projection (U z₀) (fun j => part j = some α)
    let P := fun z => projection (U z) (fun j => j = i)
    let KLP := K * L ^ (k - 1) * v ^ k
    (1 ≤ k →
      derivNorm k (fun z => lam z i) z₀ ≤ KLP ∧
      matrixDerivNorm k P z₀ Pi Pi ≤ K * L ^ k * v ^ k ∧
      (∀ α, matrixDerivNorm k P z₀ (band α) Pi = matrixDerivNorm k P z₀ Pi (band α) ∧
        matrixDerivNorm k P z₀ (band α) Pi ≤ K * (c α / r α) * L ^ (k - 1) * v ^ k) ∧
      (∀ α β, matrixDerivNorm k P z₀ (band α) (band β) ≤
        K * (c α * c β / (r α * r β)) * L ^ ((k : ℤ) - 2) * v ^ k)) ∧
    matrixDerivNorm k (R lam U i) z₀ Pi Pi ≤ K * L ^ (k + 1) * v ^ k ∧
    (∀ α, matrixDerivNorm k (R lam U i) z₀ (band α) Pi =
        matrixDerivNorm k (R lam U i) z₀ Pi (band α) ∧
      matrixDerivNorm k (R lam U i) z₀ (band α) Pi ≤
        K * (c α / r α) * L ^ k * v ^ k) ∧
    (∀ α β, matrixDerivNorm k (R lam U i) z₀ (band α) (band β) ≤
      K * (c α * c β / (r α * r β)) * L ^ ((k : ℤ) - 1) * v ^ k)

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
def TVBetterBound.a2 : Square 2 := diagonal ![0,1]
open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
def TVBetterBound.b2 : Square 2 := diagonal ![1,0]
open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
def TVBetterBound.cut2 (j : Fin 2) : Option (Fin 1) := if j = 0 then none else some 0

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
def TVBetterBound.lam2 (z : Z) : Fin 2 → ℝ := ![z.1, 1]
open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
def TVBetterBound.u2 (_z : Z) : Square 2 := 1

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
theorem TVBetterBound.chart2 : orderedChart a2 b2 0 0 lam2 u2 := by
  have he : ∀ᶠ z : Z in 𝓝 0, z.1 < 1 :=
    (continuous_fst.tendsto (0 : Z)).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [he] with z hz
  refine ⟨?_, by simp [u2], by simp [u2], ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam2, hz.le]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [perturbation, a2, b2, u2, lam2, Matrix.smul_apply]

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
theorem TVBetterBound.good2 (v : ℝ) (hv : 0 < v) :
    BetterInputs a2 b2 0 0 lam2 u2 (0 : Fin 2) cut2
      (fun _ => 1) (fun _ => 1) 1 v := by
  refine ⟨?_,?_,Matrix.isHermitian_zero,chart2,?_,?_,?_,zero_lt_one,hv,?_,?_⟩
  · apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    fin_cases i <;> simp [IsSelfAdjoint]
  · apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    fin_cases i <;> simp [IsSelfAdjoint]
  · intro j hj
    fin_cases j <;> simp_all [lam2]
  · intro j
    fin_cases j <;> simp [cut2]
  · intro α
    refine ⟨zero_lt_one,le_rfl,?_⟩
    intro j hj
    fin_cases j <;> simp_all [cut2,lam2]
  · simp
  · intro α β
    have P_eq : ∀ α : Fin 1, projection (u2 0) (fun j => cut2 j = some α) = a2 := by
      intro α
      fin_cases α
      ext i j
      fin_cases i <;> fin_cases j <;> simp [projection,u2,cut2,a2]
    simp only [P_eq, mul_one, mul_zero, zero_mul]
    have hab : a2 * b2 = 0 := by
      rw [a2,b2,Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hab, zero_mul]
    simp [Frob, hv.le]

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
theorem TVBetterBound.grad2 : derivNorm 1 (fun z => lam2 z 0) 0 = 1 := by
  have ht : (fun z : Z => lam2 z 0) = Prod.fst := by funext z; rfl
  rw [ht]
  unfold derivNorm
  rw [Fin.sum_univ_two]
  simp [component, iteratedFDeriv_one_apply, fderiv_fst]

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
theorem TVBetterBound.refutePrintedLemma57 : ¬ printedLemma57 := by
  intro h
  obtain ⟨K,hK,hbound⟩ := h 1
  let v := 1 / (2 * K)
  have hv : 0 < v := by dsimp [v]; positivity
  have hb := (hbound 2 1 a2 b2 0 0 lam2 u2 0 cut2
    (fun _ => 1) (fun _ => 1) 1 v (good2 v hv)).1 le_rfl |>.1
  have hsmall : (1 : ℝ) ≤ K * v := by
    simpa only [grad2, Nat.sub_self, pow_zero, mul_one, pow_one] using hb
  have he : K * v = (1 : ℝ) / 2 := by
    dsimp [v]
    field_simp [hK.ne']
  linarith only [hsmall, he]


open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
noncomputable def TVBetterBound.vNorm {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  Real.sqrt (∑ j, ‖x j‖ ^ 2)

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
noncomputable def TVBetterBound.outer {n : ℕ} (p q : Fin n → ℂ) : Square n :=
  vecMulVec p (fun j => star (q j))

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
def TVBetterBound.SpecialInputs {n m : ℕ} (A : Z → Square n) (z₀ : Z)
    (p q : Fin n → ℂ) (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (part : Fin n → Option (Fin m)) (r : Fin m → ℝ)
    (d : Option (Fin m) → ℝ) (w : ℝ) : Prop :=
  (∀ z : Z, A z = A 0 + (⟨z.1,z.2⟩ : ℂ) • outer p q +
    star (⟨z.1,z.2⟩ : ℂ) • outer q p) ∧
  (∀ z, (A z).IsHermitian) ∧
  (∀ᶠ z in 𝓝 z₀, Monotone (lam z) ∧ (U z)ᴴ * U z = 1 ∧ U z * (U z)ᴴ = 1 ∧
    A z = U z * diagonal (fun j => (lam z j : ℂ)) * (U z)ᴴ) ∧
  (∀ j ≠ i, lam z₀ j ≠ lam z₀ i) ∧
  (∀ j, part j = none ↔ j = i) ∧
  (∀ α, 0 < r α ∧ ∀ j, part j = some α → r α ≤ |lam z₀ j - lam z₀ i|) ∧
  0 < w ∧ (∀ a, 1 ≤ d a) ∧
  (∀ a, let P := projection (U z₀) (fun j => part j = a)
    vNorm (P *ᵥ p) ≤ w * Real.sqrt (d a) ∧ vNorm (P *ᵥ q) ≤ w * Real.sqrt (d a))

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
def TVBetterBound.printedCorollary58 : Prop :=
  ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ (n m : ℕ) (A : Z → Square n)
    (z₀ : Z) (p q : Fin n → ℂ) (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (part : Fin n → Option (Fin m)) (r : Fin m → ℝ)
    (d : Option (Fin m) → ℝ) (w : ℝ),
    SpecialInputs A z₀ p q lam U i part r d w →
    let L := ∑ α, d (some α) / r α
    (1 ≤ k → derivNorm k (fun z => lam z i) z₀ ≤ K * L ^ (k-1) * w ^ (2*k)) ∧
    derivNorm k (Q lam i) z₀ ≤ K * L ^ (k+2) * w ^ (2*k)

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
def TVBetterBound.lam58 (z : Z) : Fin 2 → ℝ := ![2 * z.1, 1]
open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
noncomputable def TVBetterBound.A58 (z : Z) : Square 2 :=
  diagonal (fun i => (lam58 z i : ℂ))
open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
def TVBetterBound.e58 : Fin 2 → ℂ := Pi.single 0 1
open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
noncomputable def TVBetterBound.d58 (B : ℝ) (a : Option (Fin 1)) : ℝ :=
  if a = none then B ^ 2 else 1

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
lemma TVBetterBound.special58 (B : ℝ) (hB : 1 ≤ B) :
    SpecialInputs A58 0 e58 e58 lam58 u2 0 cut2 (fun _ => 1) (d58 B) B⁻¹ := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  refine ⟨?_,?_,?_,?_,?_,?_,inv_pos.mpr hBp,?_,?_⟩
  · intro z
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A58, lam58, e58, outer, Matrix.smul_apply, vecMulVec, Complex.ext_iff,
        Complex.mul_re, Complex.mul_im] <;> ring
  · intro z
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    simp [IsSelfAdjoint]
  · have he : ∀ᶠ z : Z in 𝓝 0, z.1 < 1/2 :=
      (continuous_fst.tendsto (0 : Z)).eventually (gt_mem_nhds (by norm_num))
    filter_upwards [he] with z hz
    refine ⟨?_,by simp [u2],by simp [u2],by simp [u2,A58]⟩
    intro i j hij
    have hsmall : 2 * z.1 ≤ 1 := by linarith
    fin_cases i <;> fin_cases j <;> simp_all [lam58]
  · intro j hj
    fin_cases j <;> simp_all [lam58]
  · intro j
    fin_cases j <;> simp [cut2]
  · intro α
    refine ⟨zero_lt_one,?_⟩
    intro j hj
    fin_cases j <;> simp_all [cut2,lam58]
  · intro a
    by_cases h : a = none
    · rw [d58, if_pos h]
      simpa only [one_pow] using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hB 2
    · simp [d58,h]
  · intro a
    cases a with
    | none =>
      have ha : projection (u2 0) (fun j => cut2 j = none) *ᵥ e58 = e58 := by
        ext j
        fin_cases j <;> simp [projection,u2,cut2,e58,Matrix.mulVec_diagonal]
      change vNorm (projection (u2 0) (fun j => cut2 j = none) *ᵥ e58) ≤
        B⁻¹ * Real.sqrt (d58 B none) ∧
        vNorm (projection (u2 0) (fun j => cut2 j = none) *ᵥ e58) ≤
        B⁻¹ * Real.sqrt (d58 B none)
      rw [ha]
      simp [d58,vNorm,e58,Fin.sum_univ_two,Real.sqrt_sq hBp.le,hBp.ne']
    | some a =>
      fin_cases a
      have ha : projection (u2 0) (fun j => cut2 j = some 0) *ᵥ e58 = 0 := by
        ext j
        fin_cases j <;> simp [projection,u2,cut2,e58,Matrix.mulVec_diagonal]
      simp [ha,d58,vNorm,hB.trans' zero_le_one]

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
theorem TVBetterBound.grad58 : derivNorm 1 (fun z => lam58 z 0) 0 = 2 := by
  have ht : (fun z : Z => lam58 z 0) = fun z => 2 * z.1 := by funext z; rfl
  rw [ht]
  unfold derivNorm
  rw [Fin.sum_univ_two]
  have hd : fderiv ℝ (fun z : Z => 2 * z.1) 0 =
      (2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    simpa using (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      (x := (0 : Z))).const_mul (2 : ℝ)).fderiv
  norm_num [component, iteratedFDeriv_one_apply, hd, Fin.val_one, Fin.val_zero]
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

open TVBetterBound in
open Filter Matrix in
open scoped Matrix BigOperators Topology in
theorem TVBetterBound.refutePrintedCorollary58 : ¬ printedCorollary58 := by
  intro h
  obtain ⟨K,hK,hbound⟩ := h 1
  let B := K + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hle := (hbound 2 1 A58 0 e58 e58 lam58 u2 0 cut2
    (fun _ => 1) (d58 B) B⁻¹ (special58 B hB)).1 le_rfl
  have hb : (2 : ℝ) ≤ K * (B⁻¹)^2 := by
    simpa only [grad58,Nat.sub_self,pow_zero,mul_one, Nat.mul_one] using hle
  have hp : 0 < B ^ 2 := by have hp := zero_lt_one.trans_le hB; positivity
  rw [inv_pow, ← div_eq_mul_inv] at hb
  have hv := (le_div_iff₀ hp).mp hb
  dsimp [B] at hv
  nlinarith only [hv,hK,sq_nonneg K]



open TVBetterBound in
open Matrix in
theorem TVBetterBound.matrixDerivNorm_lower_bound_component57 {n : ℕ} (k : ℕ) (f : Z → Square n)
    (z : Z) (P P' : Square n) (m : Fin (k+1)) (a b : Fin n) :
    ‖(P * Matrix.of (fun j l : Fin n => component k (fun x => f x j l) z m) * P') a b‖ ≤
      matrixDerivNorm k f z P P' := by
  let M (r : Fin (k+1)) := P * Matrix.of (fun j l : Fin n => component k (fun x => f x j l) z r) * P'
  have hA : ‖M m a b‖^2 ≤ ∑ j, ∑ l, ‖M m j l‖^2 :=
    (Finset.single_le_sum (fun l _ => sq_nonneg ‖M m a l‖) (Finset.mem_univ b)).trans
      (Finset.single_le_sum
        (fun j _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖M m j l‖) (Finset.mem_univ a))
  have hM : 0 ≤ ∑ j, ∑ l, ‖M m j l‖^2 := Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun l _ => sq_nonneg ‖M m j l‖
  have hB : (Frob (M m))^2 ≤ ∑ r, (Frob (M r))^2 :=
    Finset.single_le_sum (fun r _ => sq_nonneg (Frob (M r))) (Finset.mem_univ m)
  have hC : 0 ≤ ∑ r, (Frob (M r))^2 := Finset.sum_nonneg fun r _ => sq_nonneg (Frob (M r))
  change ‖M m a b‖ ≤ Real.sqrt _
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hC]
  unfold Frob at hB
  rw [Real.sq_sqrt hM] at hB
  exact hA.trans hB

open TVBetterBound in
open Matrix in
theorem TVBetterBound.affineReciprocal58 (a : ℝ) (k : ℕ) :
    fderiv ℝ (fun z : Z => ((1-a*z.1)⁻¹)^k) 0 =
      ((k:ℝ)*a) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have ha : HasDerivAt (fun x : ℝ => 1-a*x) (-a) 0 := by
    have hMul : HasDerivAt (fun x : ℝ => a*x) a 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul a
    exact HasDerivAt.const_sub 1 hMul
  have hi : HasDerivAt (fun x : ℝ => (1-a*x)⁻¹) a 0 := by
    simpa using ha.fun_inv (by norm_num)
  have hp : HasDerivAt (fun x : ℝ => ((1-a*x)⁻¹)^k) ((k:ℝ)*a) 0 := by
    simpa [mul_comm] using hi.fun_pow k
  have hs := hp.hasFDerivAt.comp (0:Z)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=(0:Z)))
  change fderiv ℝ ((fun x : ℝ => ((1-a*x)⁻¹)^k) ∘
    (ContinuousLinearMap.fst ℝ ℝ ℝ)) 0 = _
  rw [hs.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]

open TVBetterBound in
open Matrix in
def TVBetterBound.printedCorollary58Q : Prop :=
  ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ (n m : ℕ) (A : Z → Square n)
    (z₀ : Z) (p q : Fin n → ℂ) (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (part : Fin n → Option (Fin m)) (r : Fin m → ℝ)
    (d : Option (Fin m) → ℝ) (w : ℝ),
    SpecialInputs A z₀ p q lam U i part r d w →
    let L := ∑ α, d (some α) / r α
    derivNorm k (Q lam i) z₀ ≤ K * L ^ (k+2) * w ^ (2*k)

open TVBetterBound in
open Matrix in
def TVBetterBound.printedCorollary58Eigenvalue : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ K > (0 : ℝ), ∀ (n m : ℕ) (A : Z → Square n)
    (z₀ : Z) (p q : Fin n → ℂ) (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (part : Fin n → Option (Fin m)) (r : Fin m → ℝ)
    (d : Option (Fin m) → ℝ) (w : ℝ),
    SpecialInputs A z₀ p q lam U i part r d w →
    let L := ∑ α, d (some α) / r α
    derivNorm k (fun z => lam z i) z₀ ≤ K * L ^ (k-1) * w ^ (2*k)

open TVBetterBound in
open Matrix in
theorem TVBetterBound.refutePrintedCorollary58Eigenvalue : ¬ printedCorollary58Eigenvalue := by
  intro h
  obtain ⟨K,hK,hbound⟩ := h 1 le_rfl
  let B := K+1
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hh := hbound 2 1 A58 0 e58 e58 lam58 u2 0 cut2
    (fun _ => 1) (d58 B) B⁻¹ (special58 B hB)
  have hLow : (2:ℝ) ≤ K*(B⁻¹)^2 := by
    simpa only [grad58,Nat.sub_self,pow_zero,mul_one,Nat.mul_one] using hh
  have hPos : 0 < B^2 := by dsimp [B]; positivity
  rw [inv_pow,← div_eq_mul_inv] at hLow
  have hFinal := (le_div_iff₀ hPos).mp hLow
  dsimp [B] at hFinal
  nlinarith only [hFinal,hK,sq_nonneg K]

open TVBetterBound in
open Matrix in
theorem TVBetterBound.Q58Derivative : derivNorm 1 (Q lam58 0) 0 = 4 := by
  have hQ : Q lam58 0 = fun z : Z => ((1-2*z.1)⁻¹)^2 := by
    funext z
    unfold Q
    have hErase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [hErase,Finset.sum_singleton]
    change |1-2*z.1|⁻¹ ^ 2 = _
    rw [← abs_inv,sq_abs]
  rw [hQ]
  unfold derivNorm
  rw [Fin.sum_univ_two]
  have hD := affineReciprocal58 2 2
  norm_num at hD
  norm_num [component,iteratedFDeriv_one_apply,hD,Fin.val_one,Fin.val_zero]
  rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤4)]

open TVBetterBound in
open Matrix in
theorem TVBetterBound.refutePrintedCorollary58Q : ¬ printedCorollary58Q := by
  intro h
  obtain ⟨K,hK,hbound⟩ := h 1
  let B := K+1
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hh := hbound 2 1 A58 0 e58 e58 lam58 u2 0 cut2
    (fun _ => 1) (d58 B) B⁻¹ (special58 B hB)
  have hLow : (4:ℝ) ≤ K*(B⁻¹)^2 := by
    simpa [Q58Derivative,d58] using hh
  have hPos : 0 < B^2 := by dsimp [B]; positivity
  rw [inv_pow,← div_eq_mul_inv] at hLow
  have hFinal := (le_div_iff₀ hPos).mp hLow
  dsimp [B] at hFinal
  nlinarith only [hFinal,hK,sq_nonneg K]

open TVBetterBound in
open Matrix in
def TVBetterBound.printedLemma57ComplementResolvent : Prop :=
  ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z)
    (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ)
    (L v : ℝ), BetterInputs A B C z₀ lam U i part r c L v →
    let band := fun α : Fin m => projection (U z₀) (fun j => part j = some α)
    ∀ α β, matrixDerivNorm k (R lam U i) z₀ (band α) (band β) ≤
      K * (c α * c β / (r α * r β)) * L ^ ((k : ℤ)-1) * v^k

open TVBetterBound in
open Matrix in
def TVBetterBound.printedLemma57Eigenvalue : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ K > (0 : ℝ), ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z)
    (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ)
    (L v : ℝ), BetterInputs A B C z₀ lam U i part r c L v →
    derivNorm k (fun z => lam z i) z₀ ≤ K * L^(k-1) * v^k

open TVBetterBound in
open Matrix in
theorem TVBetterBound.refutePrintedLemma57Eigenvalue : ¬ printedLemma57Eigenvalue := by
  intro h
  obtain ⟨K,hK,hbound⟩ := h 1 le_rfl
  let v := 1/(2*K)
  have hv : 0 < v := by dsimp [v]; positivity
  have hb := hbound 2 1 a2 b2 0 0 lam2 u2 0 cut2
    (fun _ => 1) (fun _ => 1) 1 v (good2 v hv)
  have hLow : (1:ℝ) ≤ K*v := by simpa only [grad2,Nat.sub_self,pow_zero,mul_one,pow_one] using hb
  have hEq : K*v = 1/2 := by dsimp [v]; field_simp
  linarith only [hLow,hEq]

open TVBetterBound in
open Matrix in
theorem TVBetterBound.resolventComplementEntry57 (z : Z) (a b : Fin 2) :
    R lam2 u2 0 z a b = if a=1 ∧ b=1 then (((1-z.1)⁻¹:ℝ):ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [R,lam2,u2,← Complex.ofReal_sub,← Complex.ofReal_inv]

open TVBetterBound in
open Matrix in
theorem TVBetterBound.resolventComplementComponent57 (a b : Fin 2) (m : Fin 2) :
    component 1 (fun z => R lam2 u2 0 z a b) 0 m =
      if a=1 ∧ b=1 ∧ m=1 then 1 else 0 := by
  by_cases h : a=1 ∧ b=1
  · simp only [resolventComplementEntry57,h,if_true,component,iteratedFDeriv_one_apply]
    have f := affineReciprocal58 1 1
    simp only [Nat.cast_one,one_mul,pow_one] at f
    have hf : DifferentiableAt ℝ (fun z : Z => (1-z.1)⁻¹) 0 :=
      (show DifferentiableAt ℝ (fun z : Z => 1-z.1) 0 by fun_prop).fun_inv (by norm_num)
    let c := Complex.ofRealCLM
    change fderiv ℝ (c ∘ (fun z : Z => (1-z.1)⁻¹)) 0 _ = _
    have hh := c.hasFDerivAt.comp (0:Z) hf.hasFDerivAt
    rw [hh.fderiv,f]
    fin_cases m <;> simp [c]
  · have hf : ¬(a=1 ∧ b=1 ∧ m=1) := fun hh => h ⟨hh.1,hh.2.1⟩
    simp [component,resolventComplementEntry57,h,hf]

open TVBetterBound in
open Matrix in
theorem TVBetterBound.resolventComplementNorm57 :
    let P := projection (u2 0) (fun j => cut2 j = some (0 : Fin 1))
    matrixDerivNorm 1 (R lam2 u2 0) 0 P P = 1 := by
  dsimp only
  unfold matrixDerivNorm
  rw [Fin.sum_univ_two]
  have hZero :
      Matrix.of (fun a b : Fin 2 => component 1 (fun z => R lam2 u2 0 z a b) 0 (0 : Fin 2)) =
        (0:Square 2) := by
    ext a b
    simp [resolventComplementComponent57]
  have hOne :
      Matrix.of (fun a b : Fin 2 => component 1 (fun z => R lam2 u2 0 z a b) 0 (1 : Fin 2)) =
        diagonal ![0,1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [resolventComplementComponent57,Matrix.diagonal]
  have hP : projection (u2 0) (fun j => cut2 j = some (0 : Fin 1)) = diagonal ![0,1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [projection,u2,cut2,Matrix.diagonal]
  rw [hZero,hOne,hP]
  have hid : (diagonal (![0,1] : Fin 2 → ℂ)) * diagonal ![0,1] = diagonal ![0,1] := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    fin_cases j <;> simp
  rw [hid,hid]
  norm_num [Frob,Fin.sum_univ_two,Matrix.diagonal]

open TVBetterBound in
open Matrix in
theorem TVBetterBound.refutePrintedLemma57ComplementResolvent : ¬ printedLemma57ComplementResolvent := by
  intro h
  obtain ⟨K,hK,hbound⟩ := h 1
  let v := 1/(2*K)
  have hv : 0 < v := by dsimp [v]; positivity
  have hb := hbound 2 1 a2 b2 0 0 lam2 u2 0 cut2
    (fun _ => 1) (fun _ => 1) 1 v (good2 v hv) 0 0
  have hLow : (1:ℝ) ≤ K*v := by simpa [resolventComplementNorm57] using hb
  have hEq : K*v = 1/2 := by dsimp [v]; field_simp
  linarith only [hLow,hEq]




open TVBetterBound in
open Matrix in
open scoped ContDiff in
noncomputable def TVBetterBound.sep57 (x : ℝ) := Real.sqrt (1+4*x^2)

open TVBetterBound in
open Matrix in
open scoped ContDiff in
noncomputable def TVBetterBound.upper57 (x : ℝ) := (1+sep57 x)/2

open TVBetterBound in
open Matrix in
open scoped ContDiff in
theorem TVBetterBound.sep57_pos (x : ℝ) : 0 < sep57 x := by
  unfold sep57
  positivity

open TVBetterBound in
open Matrix in
open scoped ContDiff in
theorem TVBetterBound.upper57_pos (x : ℝ) : 0 < upper57 x := by
  unfold upper57
  exact div_pos (add_pos zero_lt_one (sep57_pos x)) (by norm_num)

open TVBetterBound in
open Matrix in
open scoped ContDiff in
theorem TVBetterBound.upper57_relation (x : ℝ) : upper57 x * (upper57 x-1)=x^2 := by
  have hh := Real.sq_sqrt (show 0 ≤ 1+4*x^2 by positivity)
  change (sep57 x)^2 = 1+4*x^2 at hh
  unfold upper57
  nlinarith only [hh]

open TVBetterBound in
open Matrix in
open scoped ContDiff in
theorem TVBetterBound.upper57_separation (x : ℝ) : upper57 x-(1-upper57 x)=sep57 x := by
  unfold upper57
  ring

open TVBetterBound in
open Matrix in
open scoped ContDiff in
def TVBetterBound.off57 : Square 2 := !![0,1;1,0]

open TVBetterBound in
open Matrix in
open scoped ContDiff in
noncomputable def TVBetterBound.lamOff57 (z : Z) : Fin 2 → ℝ := ![1-upper57 z.1,upper57 z.1]

open TVBetterBound in
open Matrix in
open scoped ContDiff in
noncomputable def TVBetterBound.coeff57 (x : ℝ) := Real.sqrt ((upper57 x)^2+x^2)

open TVBetterBound in
open Matrix in
open scoped ContDiff in
theorem TVBetterBound.coeff57_pos (x : ℝ) : 0 < coeff57 x := by
  unfold coeff57
  exact Real.sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (pow_pos (upper57_pos x) _) (sq_nonneg _))

open TVBetterBound in
open Matrix in
open scoped ContDiff in
theorem TVBetterBound.coeff57_square (x : ℝ) : (coeff57 x)^2 = (upper57 x)^2+x^2 :=
  Real.sq_sqrt (by positivity)

open TVBetterBound in
open Matrix in
open scoped ContDiff in
noncomputable def TVBetterBound.UOff57 (z : Z) : Square 2 :=
  !![((upper57 z.1/coeff57 z.1:ℝ):ℂ),((z.1/coeff57 z.1:ℝ):ℂ);
    ((-z.1/coeff57 z.1:ℝ):ℂ),((upper57 z.1/coeff57 z.1:ℝ):ℂ)]

open TVBetterBound in
open Matrix in
open scoped ContDiff in
theorem TVBetterBound.offChart57 : orderedChart a2 off57 0 0 lamOff57 UOff57 := by
  apply Filter.Eventually.of_forall
  intro z
  have hSq := coeff57_square z.1
  have hRel := upper57_relation z.1
  have hSep := upper57_separation z.1
  have hPos := sep57_pos z.1
  have hC := (coeff57_pos z.1).ne'
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lamOff57] <;> linarith only [hSep,hPos]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [UOff57,Matrix.mul_apply,Fin.sum_univ_two,Complex.ext_iff,Matrix.one_apply] <;>
      field_simp [hC] <;> nlinarith only [hSq]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [UOff57,Matrix.mul_apply,Fin.sum_univ_two,Complex.ext_iff,Matrix.one_apply] <;>
      field_simp [hC] <;> nlinarith only [hSq]
  · have hEV : perturbation a2 off57 0 z * UOff57 z =
        UOff57 z * diagonal (fun j => (lamOff57 z j:ℂ)) := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [a2,off57,UOff57,lamOff57,perturbation,Matrix.mul_apply,Fin.sum_univ_two,
          Complex.ext_iff,Matrix.vecMul_diagonal,Complex.mul_re,Complex.mul_im] <;>
        field_simp [hC] <;> nlinarith only [hRel]
    have hU : UOff57 z * (UOff57 z)ᴴ = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [UOff57,Matrix.mul_apply,Fin.sum_univ_two,Complex.ext_iff,Matrix.one_apply] <;>
        field_simp [hC] <;> nlinarith only [hSq]
    have hh := congrArg (fun V : Square 2 => V * (UOff57 z)ᴴ) hEV
    simpa [mul_assoc,hU] using hh

open TVBetterBound in
open Matrix in
open scoped ContDiff in
theorem TVBetterBound.offAtZero57 : UOff57 0 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [UOff57,upper57,sep57,coeff57,Matrix.one_apply]

open TVBetterBound in
open Matrix in
open scoped ContDiff in
noncomputable def TVBetterBound.pCore57 : Square 2 := diagonal ![1,0]

open TVBetterBound in
open Matrix in
open scoped ContDiff in
noncomputable def TVBetterBound.pComp57 : Square 2 := diagonal ![0,1]

open TVBetterBound in
open Matrix in
open scoped ContDiff in
theorem TVBetterBound.offProjectorCore57 :
    projection (UOff57 0) (fun j => j=(0:Fin 2)) = pCore57 := by
  rw [offAtZero57]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projection,pCore57,Matrix.diagonal]

open TVBetterBound in
open Matrix in
open scoped ContDiff in
theorem TVBetterBound.offProjectorComp57 :
    projection (UOff57 0) (fun j => cut2 j = some (0:Fin 1)) = pComp57 := by
  rw [offAtZero57]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projection,pComp57,Matrix.diagonal,cut2]

open TVBetterBound in
open Matrix in
open scoped ContDiff in
theorem TVBetterBound.offInputs57 (v : ℝ) (hv : 0 < v) :
    BetterInputs a2 off57 0 0 lamOff57 UOff57 0 cut2 (fun _ => 1) (fun _ => 1) 1 v := by
  refine ⟨?_,?_,by simp,offChart57,?_,?_,?_,by norm_num,hv,by simp,?_⟩
  · exact (good2 v hv).1
  · unfold Matrix.IsHermitian
    ext a b
    fin_cases a <;> fin_cases b <;> simp [off57]
  · intro j hj
    fin_cases j <;> simp_all [lamOff57,upper57,sep57]
  · intro j
    fin_cases j <;> simp [cut2]
  · intro b
    fin_cases b
    refine ⟨by norm_num,le_rfl,?_⟩
    intro j hj
    fin_cases j <;> simp_all [cut2,lamOff57,upper57,sep57]
  · intro a b
    have hA : a = 0 := Subsingleton.elim _ _
    have hB : b = 0 := Subsingleton.elim _ _
    subst a b
    dsimp only
    rw [offProjectorComp57]
    have hh : pComp57 * off57 * pComp57 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pComp57,off57,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal]
    simp [hh,Frob,hv.le]




open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
noncomputable def TVBetterBound.denom57 (x : ℝ) : ℝ := (upper57 x)^2+x^2

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.denom57_pos (x : ℝ) : 0 < denom57 x := by
  unfold denom57
  exact add_pos_of_pos_of_nonneg (pow_pos (upper57_pos x) _) (sq_nonneg x)

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.smoothSep57 : ContDiff ℝ ∞ sep57 := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (by fun_prop : ContDiffAt ℝ ∞ (fun t : ℝ => 1+4*t^2) x).sqrt (by positivity)

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.smoothUpper57 : ContDiff ℝ ∞ upper57 := by
  unfold upper57
  exact (contDiff_const.add smoothSep57).div_const _

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.smoothDenom57 : ContDiff ℝ ∞ denom57 :=
  (smoothUpper57.pow 2).add (contDiff_id.pow 2)

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.smoothInvDenom57 : ContDiff ℝ ∞ (fun x => (denom57 x)⁻¹) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (smoothDenom57.contDiffAt).inv (denom57_pos x).ne'

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.smoothInvSep57 : ContDiff ℝ ∞ (fun x => (sep57 x)⁻¹) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (smoothSep57.contDiffAt).inv (sep57_pos x).ne'

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
noncomputable def TVBetterBound.offP57 (z : Z) : Square 2 :=
  projection (UOff57 z) (fun j => j = (0:Fin 2))

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.offPEntry57 (z : Z) (a b : Fin 2) :
    offP57 z a b = UOff57 z a 0 * star (UOff57 z b 0) := by
  unfold offP57 projection
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal,Fin.sum_univ_two]

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.offREntry57 (z : Z) (a b : Fin 2) :
    R lamOff57 UOff57 0 z a b = UOff57 z a 1 * ((sep57 z.1 : ℝ) : ℂ)⁻¹ * star (UOff57 z b 1) := by
  have hg : (lamOff57 z 1 : ℂ) - lamOff57 z 0 = (sep57 z.1 : ℂ) := by
    rw [← Complex.ofReal_sub]
    exact_mod_cast upper57_separation z.1
  unfold R
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal,Fin.sum_univ_two,hg]

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.scaledProduct57 (x a b : ℝ) :
    (a/coeff57 x)*(b/coeff57 x) = (a*b)*(denom57 x)⁻¹ := by
  rw [div_mul_div_comm,← pow_two,coeff57_square,div_eq_mul_inv]
  rfl

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.offP00Formula57 (z : Z) :
    offP57 z 0 0 = ((1-z.1^2*(denom57 z.1)⁻¹ : ℝ) : ℂ) := by
  rw [offPEntry57]
  change ((upper57 z.1 / coeff57 z.1 : ℝ) : ℂ) * star ((upper57 z.1 / coeff57 z.1 : ℝ) : ℂ) = _
  simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_inj]
  rw [scaledProduct57]
  field_simp [(denom57_pos z.1).ne']
  unfold denom57
  ring

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.offP11Formula57 (z : Z) :
    offP57 z 1 1 = ((z.1^2*(denom57 z.1)⁻¹ : ℝ) : ℂ) := by
  rw [offPEntry57]
  change ((-z.1 / coeff57 z.1 : ℝ) : ℂ) * star ((-z.1 / coeff57 z.1 : ℝ) : ℂ) = _
  simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_inj]
  rw [scaledProduct57]
  ring

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.offP10Formula57 (z : Z) :
    offP57 z 1 0 = ((z.1*(-upper57 z.1*(denom57 z.1)⁻¹) : ℝ) : ℂ) := by
  rw [offPEntry57]
  change ((-z.1 / coeff57 z.1 : ℝ) : ℂ) * star ((upper57 z.1 / coeff57 z.1 : ℝ) : ℂ) = _
  simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_inj]
  rw [scaledProduct57]
  ring

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.offR00Formula57 (z : Z) :
    R lamOff57 UOff57 0 z 0 0 = ((z.1^2*((denom57 z.1)⁻¹*(sep57 z.1)⁻¹) : ℝ) : ℂ) := by
  rw [offREntry57]
  change ((z.1 / coeff57 z.1 : ℝ) : ℂ) * ((sep57 z.1 : ℝ) : ℂ)⁻¹ *
    star ((z.1 / coeff57 z.1 : ℝ) : ℂ) = _
  simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_inv,← Complex.ofReal_mul,
    Complex.ofReal_inj]
  rw [mul_right_comm,scaledProduct57]
  ring

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.offR10Formula57 (z : Z) :
    R lamOff57 UOff57 0 z 1 0 =
      ((z.1*(upper57 z.1*(denom57 z.1)⁻¹*(sep57 z.1)⁻¹) : ℝ) : ℂ) := by
  rw [offREntry57]
  change ((upper57 z.1 / coeff57 z.1 : ℝ) : ℂ) * ((sep57 z.1 : ℝ) : ℂ)⁻¹ *
    star ((z.1 / coeff57 z.1 : ℝ) : ℂ) = _
  simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_inv,← Complex.ofReal_mul,
    Complex.ofReal_inj]
  rw [mul_right_comm,scaledProduct57]
  ring

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.componentFstOfReal57 (k : ℕ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    component k (fun z : Z => ((g z.1 : ℝ) : ℂ)) 0 (Fin.last k) =
      ((iteratedDeriv k g 0 : ℝ) : ℂ) := by
  let f := Complex.ofRealCLM
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hSmooth : ContDiffAt ℝ ∞ (g ∘ L) 0 := (hg.comp L.contDiff).contDiffAt
  unfold component
  change iteratedFDeriv ℝ k (f ∘ (g ∘ L)) 0
    (fun j => if j.val < (Fin.last k).val then (1,0) else (0,1)) = _
  rw [f.iteratedFDeriv_comp_left hSmooth (by simp),L.iteratedFDeriv_comp_right hg 0 (by simp)]
  simp [f,L,Fin.val_last,fun j : Fin k => j.isLt,iteratedDeriv_eq_iteratedFDeriv]

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.derivLinearFactor57 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv 1 (fun x => x*f x) 0 = f 0 := by
  rw [iteratedDeriv_one]
  have hF : HasDerivAt f (deriv f 0) 0 :=
    ((hf.differentiable (by simp)) 0).hasDerivAt
  have h : HasDerivAt (fun x : ℝ => x*f x) (1*f 0+0*deriv f 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul hF
  simpa using h.deriv

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.derivSquareFactor57 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv 2 (fun x => x^2*f x) 0 = 2*f 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop : ContDiffAt ℝ 2 (fun x : ℝ => x^2) 0)
    (hf.contDiffAt.of_le (by simp))]
  norm_num [Finset.sum_range_succ,iteratedDeriv_fun_pow_zero]

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
def TVBetterBound.diagSlot57 (i : Fin 2) : Square 2 :=
  diagonal (fun j => if j=i then 1 else 0)

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.coreSlot57 : pCore57 = diagSlot57 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pCore57,diagSlot57,Matrix.diagonal]

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.compSlot57 : pComp57 = diagSlot57 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pComp57,diagSlot57,Matrix.diagonal]

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.frobSlot57 (M : Square 2) (a b : Fin 2) :
    Frob (diagSlot57 a * M * diagSlot57 b) = ‖M a b‖ := by
  unfold Frob diagSlot57
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two]

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.entryLeBlock57 (k : ℕ) (F : Z → Square 2) (a b : Fin 2) :
    ‖component k (fun z => F z a b) 0 (Fin.last k)‖ ≤
      matrixDerivNorm k F 0 (diagSlot57 a) (diagSlot57 b) := by
  unfold matrixDerivNorm
  simp_rw [frobSlot57,Matrix.of_apply]
  rw [← Real.sqrt_sq (norm_nonneg (component k (fun z => F z a b) 0 (Fin.last k)))]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun m => ‖component k (fun z => F z a b) 0 m‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (Fin.last k))

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.scalarBlockBound57 (k : ℕ) (F : Z → Square 2) (a b : Fin 2)
    (g : ℝ → ℝ) (hG : ContDiff ℝ ∞ g) (hEntry : ∀ z, F z a b = (g z.1 : ℂ))
    (hSize : 1 ≤ |iteratedDeriv k g 0|) :
    1 ≤ matrixDerivNorm k F 0 (diagSlot57 a) (diagSlot57 b) := by
  have h := entryLeBlock57 k F a b
  rw [funext hEntry,componentFstOfReal57 k g hG,Complex.norm_real,Real.norm_eq_abs] at h
  exact hSize.trans h

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.offP00Bound57 : 1 ≤ matrixDerivNorm 2 offP57 0 pCore57 pCore57 := by
  let g (x : ℝ) := x^2*(denom57 x)⁻¹
  have hg : ContDiff ℝ ∞ g := (contDiff_id.pow 2).mul smoothInvDenom57
  rw [coreSlot57]
  refine scalarBlockBound57 2 offP57 0 0 (fun x => 1-g x) (contDiff_const.sub hg) offP00Formula57 ?_
  have hd : iteratedDeriv 2 g 0 = 2*(denom57 0)⁻¹ := derivSquareFactor57 smoothInvDenom57
  rw [iteratedDeriv_const_sub (by decide : 0 < 2) (1 : ℝ),iteratedDeriv_neg,hd]
  norm_num [denom57,upper57,sep57]

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.offP11Bound57 : 1 ≤ matrixDerivNorm 2 offP57 0 pComp57 pComp57 := by
  rw [compSlot57]
  refine scalarBlockBound57 2 offP57 1 1 (fun x => x^2*(denom57 x)⁻¹)
    ((contDiff_id.pow 2).mul smoothInvDenom57) offP11Formula57 ?_
  rw [derivSquareFactor57 smoothInvDenom57]
  norm_num [denom57,upper57,sep57]

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.offP10Bound57 : 1 ≤ matrixDerivNorm 1 offP57 0 pComp57 pCore57 := by
  have hg : ContDiff ℝ ∞ (fun x => -upper57 x*(denom57 x)⁻¹) :=
    smoothUpper57.neg.mul smoothInvDenom57
  rw [compSlot57,coreSlot57]
  refine scalarBlockBound57 1 offP57 1 0 _ (contDiff_id.mul hg) offP10Formula57 ?_
  simp only [id_eq]
  rw [derivLinearFactor57 hg]
  norm_num [denom57,upper57,sep57]

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.offR00Bound57 : 1 ≤ matrixDerivNorm 2 (R lamOff57 UOff57 0) 0 pCore57 pCore57 := by
  have hg : ContDiff ℝ ∞ (fun x => (denom57 x)⁻¹*(sep57 x)⁻¹) :=
    smoothInvDenom57.mul smoothInvSep57
  rw [coreSlot57]
  refine scalarBlockBound57 2 (R lamOff57 UOff57 0) 0 0 _
    ((contDiff_id.pow 2).mul hg) offR00Formula57 ?_
  simp only [id_eq]
  rw [derivSquareFactor57 hg]
  norm_num [denom57,upper57,sep57]

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.offR10Bound57 : 1 ≤ matrixDerivNorm 1 (R lamOff57 UOff57 0) 0 pComp57 pCore57 := by
  have hg : ContDiff ℝ ∞ (fun x => upper57 x*(denom57 x)⁻¹*(sep57 x)⁻¹) :=
    (smoothUpper57.mul smoothInvDenom57).mul smoothInvSep57
  rw [compSlot57,coreSlot57]
  refine scalarBlockBound57 1 (R lamOff57 UOff57 0) 1 0 _
    (contDiff_id.mul hg) offR10Formula57 ?_
  simp only [id_eq]
  rw [derivLinearFactor57 hg]
  norm_num [denom57,upper57,sep57]

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.chooseSmall57 (K : ℝ) (hK : 0 < K) :
    ∃ v : ℝ, 0 < v ∧ K*v < 1 ∧ K*v^2 < 1 := by
  let v := 1 / (1 + K)
  have he : 0 < 1 + K := by positivity
  have hv : 0 < v := div_pos zero_lt_one he
  have hv1 : v < 1 := (div_lt_iff₀ he).mpr (by linarith)
  have hkv : K*v < 1 := by
    dsimp [v]
    rw [← mul_div_assoc,mul_one]
    exact (div_lt_iff₀ he).mpr (by linarith)
  refine ⟨v,hv,hkv,?_⟩
  calc
    _ ≤ K*v := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hv1.le)]) hK.le
    _ < _ := hkv

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
def TVBetterBound.printedLemma57ProjectionCore : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ K > (0 : ℝ),
    ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z) (lam : Z → Fin n → ℝ) (U : Z → Square n)
      (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ) (L v : ℝ),
      BetterInputs A B C z₀ lam U i part r c L v →
      let P := fun z => projection (U z) (fun j => j = i)
      matrixDerivNorm k P z₀ (P z₀) (P z₀) ≤ K * L ^ k * v ^ k

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.refutePrintedLemma57ProjectionCore : ¬ printedLemma57ProjectionCore := by
  intro h
  obtain ⟨K,hK,hbound⟩ := h 2 (by decide)
  obtain ⟨v,hv,_,hsmall⟩ := chooseSmall57 K hK
  have he := hbound 2 1 a2 off57 0 0 lamOff57 UOff57 0 cut2 (fun _ => 1) (fun _ => 1) 1 v (offInputs57 v hv)
  change matrixDerivNorm 2 offP57 0 (offP57 0) (offP57 0) ≤ _ at he
  have hbase : offP57 0 = pCore57 := offProjectorCore57
  rw [hbase] at he
  exact (not_lt_of_ge (offP00Bound57.trans (by simpa using he))) hsmall

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
def TVBetterBound.printedLemma57ProjectionMixed : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ K > (0 : ℝ),
    ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z) (lam : Z → Fin n → ℝ) (U : Z → Square n)
      (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ) (L v : ℝ),
      BetterInputs A B C z₀ lam U i part r c L v →
      let P := fun z => projection (U z) (fun j => j = i)
      let band := fun α : Fin m => projection (U z₀) (fun j => part j = some α)
      ∀ α, matrixDerivNorm k P z₀ (band α) (P z₀) = matrixDerivNorm k P z₀ (P z₀) (band α) ∧
        matrixDerivNorm k P z₀ (band α) (P z₀) ≤ K * (c α / r α) * L ^ (k - 1) * v ^ k

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.refutePrintedLemma57ProjectionMixed : ¬ printedLemma57ProjectionMixed := by
  intro h
  obtain ⟨K,hK,hbound⟩ := h 1 le_rfl
  obtain ⟨v,hv,hsmall,_⟩ := chooseSmall57 K hK
  have he := (hbound 2 1 a2 off57 0 0 lamOff57 UOff57 0 cut2
    (fun _ => 1) (fun _ => 1) 1 v (offInputs57 v hv) 0).2
  change matrixDerivNorm 1 offP57 0 (projection (UOff57 0) (fun j => cut2 j = some (0:Fin 1)))
    (projection (UOff57 0) (fun j => j=(0:Fin 2))) ≤ _ at he
  rw [offProjectorComp57,offProjectorCore57] at he
  exact (not_lt_of_ge (offP10Bound57.trans (by simpa using he))) hsmall

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
def TVBetterBound.printedLemma57ProjectionComplement : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ K > (0 : ℝ),
    ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z) (lam : Z → Fin n → ℝ) (U : Z → Square n)
      (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ) (L v : ℝ),
      BetterInputs A B C z₀ lam U i part r c L v →
      let P := fun z => projection (U z) (fun j => j = i)
      let band := fun α : Fin m => projection (U z₀) (fun j => part j = some α)
      ∀ α β, matrixDerivNorm k P z₀ (band α) (band β) ≤
        K * (c α * c β / (r α * r β)) * L ^ ((k : ℤ) - 2) * v ^ k

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.refutePrintedLemma57ProjectionComplement : ¬ printedLemma57ProjectionComplement := by
  intro h
  obtain ⟨K,hK,hbound⟩ := h 2 (by decide)
  obtain ⟨v,hv,_,hsmall⟩ := chooseSmall57 K hK
  have he := hbound 2 1 a2 off57 0 0 lamOff57 UOff57 0 cut2
    (fun _ => 1) (fun _ => 1) 1 v (offInputs57 v hv) 0 0
  let B := projection (UOff57 0) (fun j => cut2 j = some (0:Fin 1))
  change matrixDerivNorm 2 offP57 0 B B ≤ _ at he
  have hB : B = pComp57 := offProjectorComp57
  rw [hB] at he
  exact (not_lt_of_ge (offP11Bound57.trans (by simpa using he))) hsmall

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
def TVBetterBound.printedLemma57ResolventCore : Prop :=
  ∀ k : ℕ, ∃ K > (0 : ℝ),
    ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z) (lam : Z → Fin n → ℝ) (U : Z → Square n)
      (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ) (L v : ℝ),
      BetterInputs A B C z₀ lam U i part r c L v →
      let P := projection (U z₀) (fun j => j = i)
      matrixDerivNorm k (R lam U i) z₀ P P ≤ K * L ^ (k + 1) * v ^ k

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.refutePrintedLemma57ResolventCore : ¬ printedLemma57ResolventCore := by
  intro h
  obtain ⟨K,hK,hbound⟩ := h 2
  obtain ⟨v,hv,_,hsmall⟩ := chooseSmall57 K hK
  have he := hbound 2 1 a2 off57 0 0 lamOff57 UOff57 0 cut2
    (fun _ => 1) (fun _ => 1) 1 v (offInputs57 v hv)
  let P := projection (UOff57 0) (fun j => j=(0:Fin 2))
  change matrixDerivNorm 2 (R lamOff57 UOff57 0) 0 P P ≤ _ at he
  have hP : P = pCore57 := offProjectorCore57
  rw [hP] at he
  exact (not_lt_of_ge (offR00Bound57.trans (by simpa using he))) hsmall

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
def TVBetterBound.printedLemma57ResolventMixed : Prop :=
  ∀ k : ℕ, ∃ K > (0 : ℝ),
    ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z) (lam : Z → Fin n → ℝ) (U : Z → Square n)
      (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ) (L v : ℝ),
      BetterInputs A B C z₀ lam U i part r c L v →
      let P := projection (U z₀) (fun j => j = i)
      let band := fun α : Fin m => projection (U z₀) (fun j => part j = some α)
      ∀ α, matrixDerivNorm k (R lam U i) z₀ (band α) P = matrixDerivNorm k (R lam U i) z₀ P (band α) ∧
        matrixDerivNorm k (R lam U i) z₀ (band α) P ≤ K * (c α / r α) * L ^ k * v ^ k

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
theorem TVBetterBound.refutePrintedLemma57ResolventMixed : ¬ printedLemma57ResolventMixed := by
  intro h
  obtain ⟨K,hK,hbound⟩ := h 1
  obtain ⟨v,hv,hsmall,_⟩ := chooseSmall57 K hK
  have he := (hbound 2 1 a2 off57 0 0 lamOff57 UOff57 0 cut2
    (fun _ => 1) (fun _ => 1) 1 v (offInputs57 v hv) 0).2
  change matrixDerivNorm 1 (R lamOff57 UOff57 0) 0
    (projection (UOff57 0) (fun j => cut2 j = some (0:Fin 1)))
    (projection (UOff57 0) (fun j => j=(0:Fin 2))) ≤ _ at he
  rw [offProjectorComp57,offProjectorCore57] at he
  exact (not_lt_of_ge (offR10Bound57.trans (by simpa using he))) hsmall



open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVLeastSingular.painleveBounds (f : ℝ → ℝ) : Prop :=
  ∀ t > (0 : ℝ), IntervalIntegrable (fun x => f x / x) volume 0 t

open TVLeastSingular in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVLeastSingular.painleveODE (f : ℝ → ℝ) : Prop :=
  ∀ t > (0 : ℝ), (t * deriv (deriv f) t) ^ 2 +
    4 * (t * deriv f t - f t) * (t * deriv f t - f t + (deriv f t) ^ 2) = 0

open TVLeastSingular in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVLeastSingular.expansionAtZero (f : ℝ → ℝ) : Prop :=
  ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t : ℝ, 0 < t → t < δ →
    |f t - (-t / Real.pi - t ^ 2 / Real.pi ^ 2 - t ^ 3 / Real.pi ^ 3)| ≤ A * t ^ 4

open TVLeastSingular in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVLeastSingular.printedCDF (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ x in (0 : ℝ)..t, f x / x)

open TVLeastSingular in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVLeastSingular.ExpressesPrintedLimit (cdf : ℕ → ℝ → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, painleveBounds f ∧ painleveODE f ∧ expansionAtZero f ∧
    ∀ t > (0 : ℝ), Tendsto (fun n => cdf n t) atTop (𝓝 (printedCDF f t))

open TVLeastSingular in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
theorem TVLeastSingular.negativeNearZero {f : ℝ → ℝ} (h : expansionAtZero f) :
    ∃ δ > (0 : ℝ), ∀ t : ℝ, 0 < t → t < δ → f t / t ≤ -(1 / (2 * Real.pi)) := by
  obtain ⟨A,hA,d,hd,h4⟩ := h
  let δ := min d (min 1 (1 / (2 * Real.pi * A)))
  refine ⟨δ, lt_min hd (lt_min zero_lt_one (by positivity)), ?_⟩
  intro t ht hδ
  have htd : t < d := hδ.trans_le (min_le_left _ _)
  have ht1 : t ≤ 1 := hδ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsmall : t ≤ 1 / (2 * Real.pi * A) :=
    hδ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb : A * t ≤ 1 / (2 * Real.pi) := by
    have hpos : 0 < 2 * Real.pi * A := by positivity
    have ht' := (le_div_iff₀ hpos).mp hsmall
    apply (le_div_iff₀ (show 0 < 2 * Real.pi by positivity)).mpr
    convert ht' using 1 <;> ring
  have hpow : t ^ 4 ≤ t * t := by
    calc
      t ^ 4 = t * (t * t ^ 2) := by ring
      _ ≤ t * (t * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le ht1) ht.le) ht.le
      _ = t * t := by ring
  have herror := (abs_le.mp (h4 t ht htd)).2
  have hPI := Real.pi_pos
  have h2 := div_nonneg (sq_nonneg t) (sq_nonneg Real.pi)
  have h3 := div_nonneg (pow_nonneg ht.le 3) (pow_nonneg hPI.le 3)
  have hh : A * t ^ 4 ≤ t * (1 / (2 * Real.pi)) := calc
    _ ≤ A * (t * t) := mul_le_mul_of_nonneg_left hpow hA.le
    _ = t * (A * t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb ht.le
  apply (div_le_iff₀ ht).mpr
  have heq : t / Real.pi = 2 * (t * (1 / (2 * Real.pi))) := by
    field_simp
    <;> ring
  rw [neg_div, heq] at herror
  nlinarith only [herror, hh, h2, h3]

open TVLeastSingular in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
theorem TVLeastSingular.notPrintedLimit {cdf : ℕ → ℝ → ℝ}
    (hmono : ∀ n, Monotone (cdf n)) : ¬ ExpressesPrintedLimit cdf := by
  rintro ⟨f,hI,_,hExp,hlim⟩
  obtain ⟨δ,hδ,hneg⟩ := negativeNearZero hExp
  let a := δ / 3
  let b := 2 * δ / 3
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a,b]; linarith
  have hb : b < δ := by dsimp [b]; linarith
  have h0b := hI b (ha.trans hab)
  have h0a := hI a ha
  have habI : IntervalIntegrable (fun x => f x / x) volume a b :=
    h0a.symm.trans h0b
  have hInt := intervalIntegral.integral_mono_on hab.le habI
      (intervalIntegrable_const (c := -(1 / (2 * Real.pi))))
      (fun x hx => hneg x (ha.trans_le hx.1) (hx.2.trans_lt hb))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
  have hnegInt : (∫ x in a..b, f x / x) < 0 :=
    hInt.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hab) (neg_neg_of_pos (by positivity)))
  have hval := intervalIntegral.integral_add_adjacent_intervals h0a habI
  have hgap : printedCDF f b < printedCDF f a := by
    apply Real.exp_lt_exp.mpr
    rw [← hval]
    linarith
  have hlimitOrder : printedCDF f a ≤ printedCDF f b :=
    le_of_tendsto_of_tendsto (hlim a ha) (hlim b (ha.trans hab))
      (Eventually.of_forall (fun n => hmono n hab.le))
  exact (not_lt_of_ge hlimitOrder) hgap

open TVLeastSingular in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
abbrev TVLeastSingular.AtomIndex (n : ℕ) :=
  Sum (Fin n) ({ij : Fin n × Fin n // ij.1 < ij.2} × Bool)

open TVLeastSingular in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVLeastSingular.gaussianMatrixMeasure (n : ℕ) : Measure (AtomIndex n → ℝ) :=
  Measure.pi (fun i => gaussianReal 0 (match i with | .inl _ => 1 | .inr _ => 1/2))

open TVLeastSingular in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVLeastSingular.strictlyUpper {n : ℕ} (ω : AtomIndex n → ℝ)
    (i j : Fin n) (h : i < j) : ℂ :=
  ⟨ω (.inr (⟨(i,j),h⟩,false)), ω (.inr (⟨(i,j),h⟩,true))⟩

open TVLeastSingular in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVLeastSingular.gaussianHermitian {n : ℕ} (ω : AtomIndex n → ℝ) :
    {A : Matrix (Fin n) (Fin n) ℂ // A.IsHermitian} := by
  let A : Matrix (Fin n) (Fin n) ℂ := fun i j =>
    if h : i < j then strictlyUpper ω i j h
    else if h' : j < i then star (strictlyUpper ω j i h')
    else (ω (.inl i) : ℂ)
  refine ⟨A, Matrix.IsHermitian.ext ?_⟩
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [A, h, not_lt_of_ge h.le]
  · simp [A]
  · simp [A, h, not_lt_of_ge h.le]

open TVLeastSingular in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def TVLeastSingular.gaussianCDF (n : ℕ) (t : ℝ) : ℝ := (gaussianMatrixMeasure n).real
  {ω | ∃ i : Fin n, |(gaussianHermitian ω).property.eigenvalues i| ≤
    t / (2 * Real.sqrt n)}

open TVLeastSingular in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVLeastSingular.printedTheorem23 : Prop :=
  ExpressesPrintedLimit gaussianCDF

open TVLeastSingular in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
theorem TVLeastSingular.refutePrintedTheorem23 : ¬ printedTheorem23 := by
  apply notPrintedLimit
  intro n a b hab
  let (i : AtomIndex n) : IsProbabilityMeasure
      (gaussianReal 0 (match i with | .inl _ => 1 | .inr _ => 1/2)) := inferInstance
  let : IsProbabilityMeasure (gaussianMatrixMeasure n) := by
    unfold gaussianMatrixMeasure
    infer_instance
  apply measureReal_mono
  · rintro ω ⟨i,hi⟩
    exact ⟨i, hi.trans (div_le_div_of_nonneg_right hab (by positivity))⟩
  · exact measure_ne_top _ _



open scoped BigOperators in
noncomputable def TVStieltjes.normalizedResolvent {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.IsHermitian) (z : ℂ) : ℂ :=
  ((n : ℂ)⁻¹) * ∑ i, ((hW.eigenvalues i : ℂ) - z)⁻¹

open TVStieltjes in
open scoped BigOperators in
def TVStieltjes.printedImaginaryFormula : Prop :=
  ∀ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (hW : W.IsHermitian),
    0 < n → ∀ (x η : ℝ), 0 < η →
    (normalizedResolvent hW (x + Complex.I * η)).im =
       (n : ℝ)⁻¹ * ∑ i, η / (η ^ 2 + (hW.eigenvalues i - x) ^ 2) ∧
       0 < (normalizedResolvent hW (x + Complex.I * η)).im

open TVStieltjes in
open scoped BigOperators in
theorem TVStieltjes.provePrintedImaginaryFormula : printedImaginaryFormula := by
  intro n W hW hn x η hη
  have hzre : ((x : ℂ) + Complex.I * (η : ℂ)).re = x := by
    simp [Complex.mul_re]
  have hzim : ((x : ℂ) + Complex.I * (η : ℂ)).im = η := by
    simp [Complex.mul_im]
  have hsingle (spectrumValue : ℝ) :
      (((spectrumValue : ℂ) - (x + Complex.I * η))⁻¹).im =
        η / (η ^ 2 + (spectrumValue - x) ^ 2) := by
    rw [Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.sub_im, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      hzre, hzim, zero_sub, neg_neg]
    congr 1
    ring
  have heq : (normalizedResolvent hW (x + Complex.I * η)).im =
      (n : ℝ)⁻¹ * ∑ i, η / (η ^ 2 + (hW.eigenvalues i - x) ^ 2) := by
    unfold normalizedResolvent
    rw [show ((n : ℂ)⁻¹) = ((n : ℝ)⁻¹ : ℝ) by
      simp only [Complex.ofReal_inv, Complex.ofReal_natCast], Complex.mul_im]
    simp [Complex.im_sum, hsingle]
  refine ⟨heq, ?_⟩
  rw [heq]
  apply mul_pos (inv_pos.mpr (by exact_mod_cast hn))
  apply Finset.sum_pos
  · intro i _
    positivity
  · exact ⟨⟨0,hn⟩,Finset.mem_univ _⟩



def TVStieltjesFixedPoint.fixesStieltjes (z s : ℂ) : Prop := s.im > 0 ∧ s + 1 / (s + z) = 0

open TVStieltjesFixedPoint in
theorem TVStieltjesFixedPoint.quad_from_fix {z s : ℂ} (hz : 0 < z.im) (hs : fixesStieltjes z s) :
    s * (s + z) = -1 := by
  have hd : s + z ≠ 0 := by
    intro h
    have hr := congrArg Complex.im h
    change (s+z).im = 0 at hr
    rw [Complex.add_im] at hr
    linarith [hs.1]
  have he := congrArg (fun w : ℂ => w * (s + z)) hs.2
  simp only [add_mul, one_div, inv_mul_cancel₀ hd, zero_mul] at he
  linear_combination he

open TVStieltjesFixedPoint in
theorem TVStieltjesFixedPoint.fix_from_quad {z s : ℂ} (hs : 0 < s.im) (hq : s * (s + z) = -1) :
    fixesStieltjes z s := by
  refine ⟨hs,?_⟩
  have hd : s + z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    norm_num at hq
  field_simp
  linear_combination hq

open TVStieltjesFixedPoint in
theorem TVStieltjesFixedPoint.two_roots (z : ℂ) :
    ∃ r s : ℂ, r + s = -z ∧ r * s = 1 ∧
      r * (r + z) = -1 ∧ s * (s + z) = -1 := by
  let d : ℂ := (z ^ 2 - 4) ^ ((2 : ℂ)⁻¹)
  have hd : d ^ (2 : ℕ) = z ^ 2 - 4 := by
    exact Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)
  refine ⟨(-z + d) / 2, (-z - d) / 2, by ring, ?_, ?_, ?_⟩
  · linear_combination -hd / 4
  · linear_combination hd / 4
  · linear_combination hd / 4

open TVStieltjesFixedPoint in
theorem TVStieltjesFixedPoint.positive_other {r s : ℂ} (h : r * s = 1) (hr : r.im < 0) :
    0 < s.im := by
  have hr0 : r ≠ 0 := by
    intro hc
    rw [hc, zero_mul] at h
    exact zero_ne_one h
  have he : s = r⁻¹ := by
    calc
      s = r⁻¹ * (r * s) := by rw [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
      _ = r⁻¹ := by rw [h, mul_one]
  rw [he, Complex.inv_im]
  exact div_pos (neg_pos.mpr hr) (Complex.normSq_pos.mpr hr0)

open TVStieltjesFixedPoint in
def TVStieltjesFixedPoint.printedUpperSolution : Prop :=
  ∀ z : ℂ, 0 < z.im → ∃! s, fixesStieltjes z s

open TVStieltjesFixedPoint in
theorem TVStieltjesFixedPoint.provePrintedUpperSolution : printedUpperSolution := by
  intro z hz
  obtain ⟨r,s,hSum,hProd,hqr,hqs⟩ := two_roots z
  have hIm := congrArg Complex.im hSum
  rw [Complex.add_im, Complex.neg_im] at hIm
  have he : ∃ s, fixesStieltjes z s := by
    by_cases hr : r.im < 0
    · exact ⟨s, fix_from_quad (positive_other hProd hr) hqs⟩
    · have hs : s.im < 0 := by linarith [le_of_not_gt hr]
      exact ⟨r, fix_from_quad (positive_other (by simpa [mul_comm] using hProd) hs) hqr⟩
  obtain ⟨u,hu⟩ := he
  refine ⟨u,hu,?_⟩
  intro v hv
  have h := quad_from_fix hz hu
  have h' := quad_from_fix hz hv
  have hfact : (v-u) * (v+u+z) = 0 := by linear_combination h' - h
  rcases mul_eq_zero.mp hfact with hf | hf
  · exact sub_eq_zero.mp hf
  · have hi := congrArg Complex.im hf
    rw [Complex.add_im, Complex.add_im, Complex.zero_im] at hi
    linarith [hu.1,hv.1]




open Set MeasureTheory in
open intervalIntegral in
noncomputable def TVSemicircle.density (x : ℝ) : ℝ :=
  if |x| ≤ 2 then Real.sqrt (4 - x ^ 2) / (2 * Real.pi) else 0

open TVSemicircle in
open Set MeasureTheory in
open intervalIntegral in
noncomputable def TVSemicircle.cumulative (x : ℝ) : ℝ :=
  ∫ y in (-2 : ℝ)..x, density y

open TVSemicircle in
open Set MeasureTheory in
open intervalIntegral in
theorem TVSemicircle.densityEq (x : ℝ) :
    density x = Real.sqrt (4 - x ^ 2) / (2 * Real.pi) := by
  by_cases h : |x| ≤ 2
  · simp [density, h]
  · have hes : (2 : ℝ) ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (by norm_num) (le_of_not_ge h) 2
    have hnonpos : 4 - x ^ 2 ≤ 0 := by linarith
    simp [density, h, Real.sqrt_eq_zero_of_nonpos hnonpos]

open TVSemicircle in
open Set MeasureTheory in
open intervalIntegral in
theorem TVSemicircle.continuousDensity : Continuous density := by
  have hh : density = fun x => Real.sqrt (4 - x ^ 2) / (2 * Real.pi) :=
    funext densityEq
  rw [hh]
  fun_prop

open TVSemicircle in
open Set MeasureTheory in
open intervalIntegral in
theorem TVSemicircle.positiveInterior {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) : 0 < density x := by
  rw [densityEq]
  apply div_pos (Real.sqrt_pos.2 ?_) (by positivity)
  obtain ⟨ha,hb⟩ := hx
  have hp := mul_pos (show 0 < 2+x by linarith) (show 0 < 2-x by linarith)
  nlinarith only [hp]

open TVSemicircle in
open Set MeasureTheory in
open intervalIntegral in
def TVSemicircle.printedDensityNormalization : Prop :=
  (∀ x, 0 ≤ density x) ∧ (∀ x ∉ Icc (-2 : ℝ) 2, density x = 0) ∧ cumulative 2 = 1

open TVSemicircle in
open Set MeasureTheory in
open intervalIntegral in
theorem TVSemicircle.provePrintedDensityNormalization : printedDensityNormalization := by
  refine ⟨fun x => by rw [densityEq]; positivity, ?_, ?_⟩
  · intro x hx
    have h : ¬ |x| ≤ 2 := by
      intro h
      exact hx (abs_le.mp h)
    simp [density,h]
  · have hscale := smul_integral_comp_mul_left (a := (-1 : ℝ)) (b := (1 : ℝ))
      density (2 : ℝ)
    have hpoint : (fun x : ℝ => density (2 * x)) =
        (fun x : ℝ => (1 / Real.pi) * Real.sqrt (1 - x ^ 2)) := by
      funext x
      rw [densityEq, show 4 - (2 * x)^2 = 4 * (1 - x^2) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hsqrt]
      ring
    norm_num [hpoint, smul_eq_mul, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq] at hscale
    unfold cumulative
    rw [← hscale]
    field_simp [Real.pi_pos.ne']

open TVSemicircle in
open Set MeasureTheory in
open intervalIntegral in
theorem TVSemicircle.strictCumulative :
    StrictMonoOn cumulative (Icc (-2 : ℝ) 2) := by
  intro a ha b hb hab
  have hi := integral_pos hab continuousDensity.continuousOn
    (fun x _ => provePrintedDensityNormalization.1 x)
    ⟨(a+b)/2, ⟨by linarith,by linarith⟩, positiveInterior
      ⟨by have hh := ha.1; linarith, by have hh := hb.2; linarith⟩⟩
  have hj := integral_add_adjacent_intervals
    (continuousDensity.intervalIntegrable (μ := volume) (-2) a)
    (continuousDensity.intervalIntegrable (μ := volume) a b)
  dsimp [cumulative]
  rw [← hj]
  exact lt_add_of_pos_right _ hi

open TVSemicircle in
open Set MeasureTheory in
open intervalIntegral in
def TVSemicircle.printedQuantileEquation : Prop :=
  ∀ a ∈ Icc (0 : ℝ) 1, ∃! x : ℝ, x ∈ Icc (-2) 2 ∧ cumulative x = a

open TVSemicircle in
open Set MeasureTheory in
open intervalIntegral in
theorem TVSemicircle.provePrintedQuantileEquation : printedQuantileEquation := by
  intro a ha
  have hcont : Continuous cumulative :=
    continuous_primitive (fun x y => continuousDensity.intervalIntegrable x y) (-2)
  have hs := intermediate_value_Icc (show (-2 : ℝ) ≤ 2 by norm_num) hcont.continuousOn
  have hleft : cumulative (-2) = 0 := by simp [cumulative]
  have hright := provePrintedDensityNormalization.2.2
  have hmember : a ∈ Icc (cumulative (-2)) (cumulative 2) := by simpa [hleft, hright] using ha
  obtain ⟨x,hx,hval⟩ := hs hmember
  exact ⟨x, ⟨hx,hval⟩, fun y hy => strictCumulative.injOn hy.1 hx (hy.2.trans hval.symm)⟩



open Matrix in
open scoped Matrix BigOperators ComplexConjugate in
abbrev TVReducedResolvent.Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

open TVReducedResolvent in
open Matrix in
open scoped Matrix BigOperators ComplexConjugate in
noncomputable def TVReducedResolvent.projection {n : ℕ} (U : Square n) (i : Fin n) : Square n :=
  U * diagonal (fun j => if j = i then 1 else 0) * Uᴴ

open TVReducedResolvent in
open Matrix in
open scoped Matrix BigOperators ComplexConjugate in
noncomputable def TVReducedResolvent.resolvent {n : ℕ} (U : Square n) (vals : Fin n → ℝ)
    (i : Fin n) : Square n :=
  U * diagonal (fun j => if j = i then 0 else ((vals j : ℂ) - (vals i : ℂ))⁻¹) * Uᴴ

open TVReducedResolvent in
open Matrix in
open scoped Matrix BigOperators ComplexConjugate in
def TVReducedResolvent.printedResolventIdentity : Prop :=
  ∀ {n : ℕ} (A U : Square n) (vals : Fin n → ℝ) (i : Fin n),
    A.IsHermitian → Monotone vals → Uᴴ * U = 1 → U * Uᴴ = 1 →
    A = U * diagonal (fun j => (vals j : ℂ)) * Uᴴ →
    (∀ j ≠ i, vals j ≠ vals i) →
    resolvent U vals i * (A - (vals i : ℂ) • (1 : Square n)) =
      1 - projection U i

open TVReducedResolvent in
open Matrix in
open scoped Matrix BigOperators ComplexConjugate in
theorem TVReducedResolvent.provePrintedResolventIdentity : printedResolventIdentity := by
  intro n A U vals i _ _ hUnit hUnit' hA hSimple
  classical
  let D := diagonal (fun j => (vals j : ℂ))
  let E := diagonal (fun j => if j = i then (1 : ℂ) else 0)
  let F := diagonal (fun j => if j = i then (0 : ℂ) else ((vals j : ℂ) - (vals i : ℂ))⁻¹)
  have hShift : A - (vals i : ℂ) • (1 : Square n) =
      U * (D - (vals i : ℂ) • (1 : Square n)) * Uᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hUnit', hA]
  have hDiag : F * (D - (vals i : ℂ) • (1 : Square n)) = 1 - E := by
    have hd (g : Fin n → ℂ) : diagonal g - (vals i : ℂ) • (1 : Square n) =
        diagonal (fun j => g j - (vals i : ℂ)) := by
      ext j k
      by_cases hj : j = k
      · subst k
        simp [Matrix.smul_apply]
      · simp [Matrix.diagonal_apply_ne _ hj, Matrix.one_apply_ne hj, Matrix.smul_apply]
    change (diagonal (fun j => if j = i then 0 else ((vals j : ℂ) - (vals i : ℂ))⁻¹)) *
      (diagonal (fun j => (vals j : ℂ)) - (vals i : ℂ) • (1 : Square n)) = 1 - E
    rw [hd, diagonal_mul_diagonal]
    ext j k
    by_cases hjk : j = k
    · subst k
      by_cases hj : j = i
      · simp [E, hj]
      · have hp : ((vals j : ℂ) - (vals i : ℂ)) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast hSimple j hj)
        simp [E, hj, hp]
    · simp [E, Matrix.diagonal_apply_ne _ hjk, Matrix.one_apply_ne hjk]
  rw [hShift]
  change U * F * Uᴴ * (U * (D - (vals i : ℂ) • (1 : Square n)) * Uᴴ) =
    1 - U * E * Uᴴ
  calc
    _ = U * F * (Uᴴ * U) * (D - (vals i : ℂ) • (1 : Square n)) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    _ = U * (F * (D - (vals i : ℂ) • (1 : Square n))) * Uᴴ := by
      rw [hUnit, Matrix.mul_one, Matrix.mul_assoc U F]
    _ = 1 - U * E * Uᴴ := by
      rw [hDiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUnit']



noncomputable def MatrixAudit09060510.increasingEigenvalue {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (i : Fin n) : ℝ :=
  hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev)

open MatrixAudit09060510 in
def MatrixAudit09060510.topMinor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  A.submatrix Fin.castSucc Fin.castSucc

open MatrixAudit09060510 in
def MatrixAudit09060510.printedInterlacing24 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hA : A.IsHermitian) (hMinor : (topMinor A).IsHermitian) (i : Fin n),
    ∃ j : Fin n, j.val = i.val + 1 ∧
      increasingEigenvalue hMinor i ≤ increasingEigenvalue hA i.castSucc ∧
      increasingEigenvalue hA i.castSucc ≤ increasingEigenvalue hMinor j

open MatrixAudit09060510 in
lemma MatrixAudit09060510.increasingEigenvalue_mem_spectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (i : Fin n) : (increasingEigenvalue hA i : ℂ) ∈ spectrum ℂ A := by
  let k := Fin.cast (Fintype.card_fin n).symm i.rev
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  rw [hA.spectrum_eq_image_range]
  refine ⟨hA.eigenvalues (e k), ⟨e k, rfl⟩, ?_⟩
  change (hA.eigenvalues₀ (e.symm (e k)) : ℂ) = _
  rw [e.symm_apply_apply]
  rfl

open MatrixAudit09060510 in
theorem MatrixAudit09060510.refute_printedInterlacing24 : ¬ printedInterlacing24 := by
  classical
  intro printed
  let d : Fin 3 → ℂ := ![1, 1, -1]
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal d
  have hA : A.IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    fin_cases i <;> simp [d, IsSelfAdjoint]
  have hMinorEq : topMinor A = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [topMinor, A, d, Matrix.submatrix_apply]
  have hMinor : (topMinor A).IsHermitian := hMinorEq ▸ Matrix.isHermitian_one
  have hMinorMem := increasingEigenvalue_mem_spectrum hMinor (0 : Fin 2)
  have hMinorOne : increasingEigenvalue hMinor (0 : Fin 2) = 1 := by
    have hMinorDiag : topMinor A = Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ)) := by
      simpa [Matrix.diagonal_one] using hMinorEq
    have h : (increasingEigenvalue hMinor (0 : Fin 2) : ℂ) ∈
        Set.range (fun _ : Fin 2 => (1 : ℂ)) := by
      simpa only [hMinorDiag, spectrum_diagonal] using hMinorMem
    obtain ⟨_, he⟩ := h
    apply Complex.ofReal_injective
    simpa using he.symm
  have hFullMem : (-1 : ℝ) ∈ spectrum ℝ A := by
    apply spectrum.of_algebraMap_mem ℂ
    change (-1 : ℂ) ∈ spectrum ℂ (Matrix.diagonal d)
    rw [spectrum_diagonal]
    exact ⟨2, by simp [d]⟩
  rw [hA.spectrum_real_eq_range_eigenvalues] at hFullMem
  obtain ⟨k, hk⟩ := hFullMem
  let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hMin : increasingEigenvalue hA (0 : Fin 3) ≤ -1 := by
    rw [← hk]
    change hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (0 : Fin 3).rev) ≤
      hA.eigenvalues₀ (e.symm k)
    apply hA.eigenvalues₀_antitone
    change (e.symm k).val ≤ 2
    have hb := (e.symm k).isLt
    simp only [Fintype.card_fin] at hb
    omega
  obtain ⟨_, _, hPrinted, _⟩ := printed 2 A hA hMinor 0
  change increasingEigenvalue hMinor (0 : Fin 2) ≤ increasingEigenvalue hA (0 : Fin 3) at hPrinted
  rw [hMinorOne] at hPrinted
  linarith




open scoped BigOperators Matrix ComplexConjugate in
noncomputable def MatrixAudit09060510Lemma42.shifted {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ := W - z • 1

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
def MatrixAudit09060510Lemma42.minor {n : ℕ} (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) ℂ := W.submatrix k.succAbove k.succAbove

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
noncomputable def MatrixAudit09060510Lemma42.transform {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.IsHermitian) (z : ℂ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i, ((hW.eigenvalues i : ℂ) - z)⁻¹

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
noncomputable def MatrixAudit09060510Lemma42.rhsDenominator {n : ℕ} (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (z : ℂ) (k : Fin (n + 1)) : ℂ :=
  W k k - z - ∑ i : Fin n, ∑ j : Fin n,
    conj (W (k.succAbove i) k) * (shifted (minor W k) z)⁻¹ i j * W (k.succAbove j) k

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
def MatrixAudit09060510Lemma42.printed42 : Prop :=
  ∀ (n : ℕ) (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hW : W.IsHermitian) (z : ℂ), z ∉ spectrum ℂ W →
    (∀ k, IsUnit (shifted (minor W k) z) ∧ rhsDenominator W z k ≠ 0) ∧
    transform hW z = (n + 1 : ℂ)⁻¹ * ∑ k, (rhsDenominator W z k)⁻¹

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
def MatrixAudit09060510Lemma42.equalityWithTotalizedInverse42 : Prop :=
  ∀ (n : ℕ) (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hW : W.IsHermitian) (z : ℂ), z ∉ spectrum ℂ W →
    transform hW z = (n + 1 : ℂ)⁻¹ * ∑ k, (rhsDenominator W z k)⁻¹

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
def MatrixAudit09060510Lemma42.Wex : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 2]

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
theorem MatrixAudit09060510Lemma42.Wex_hermitian : Wex.IsHermitian := by
  change Wexᴴ = Wex
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Wex, Matrix.conjTranspose_apply]

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
theorem MatrixAudit09060510Lemma42.Wex_det : Wex.det = -1 := by
  simp [Wex, Matrix.det_fin_two]

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
theorem MatrixAudit09060510Lemma42.Wex_resolvent_defined : (0 : ℂ) ∉ spectrum ℂ Wex := by
  rw [spectrum.mem_iff, map_zero, zero_sub, Matrix.isUnit_iff_isUnit_det, Matrix.det_neg, Wex_det]
  simp

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
theorem MatrixAudit09060510Lemma42.Wex_minor_zero_zero : minor Wex (1 : Fin 2) = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [minor, Wex, Matrix.submatrix_apply, Fin.succAbove_ne_zero_zero (by decide : (1 : Fin 2) ≠ 0)]

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
theorem MatrixAudit09060510Lemma42.refute_printed42 : ¬ printed42 := by
  intro h
  have hu := (h 1 Wex Wex_hermitian 0 Wex_resolvent_defined).1 1 |>.1
  simp [shifted, Wex_minor_zero_zero] at hu

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
theorem MatrixAudit09060510Lemma42.Wex_transform : transform Wex_hermitian 0 = -1 := by
  let a : ℂ := Wex_hermitian.eigenvalues (0 : Fin 2)
  let b : ℂ := Wex_hermitian.eigenvalues (1 : Fin 2)
  have hprod := Wex_hermitian.det_eq_prod_eigenvalues
  rw [Wex_det, Fin.prod_univ_two] at hprod
  change (-1 : ℂ) = a * b at hprod
  have hsum := Wex_hermitian.trace_eq_sum_eigenvalues
  rw [Fin.sum_univ_two] at hsum
  have htrace : Wex.trace = 2 := by simp [Matrix.trace, Fin.sum_univ_two, Wex]
  rw [htrace] at hsum
  change (2 : ℂ) = a + b at hsum
  have hab : a * b ≠ 0 := by rw [← hprod]; norm_num
  have ha : a ≠ 0 := fun h => hab (by simp [h])
  have hb : b ≠ 0 := fun h => hab (by simp [h])
  simp only [transform, Fin.sum_univ_two, sub_zero]
  change (2 : ℂ)⁻¹ * (a⁻¹ + b⁻¹) = -1
  rw [inv_add_inv ha hb, ← hsum, ← hprod]
  norm_num

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
theorem MatrixAudit09060510Lemma42.Wex_minor_two : minor Wex (0 : Fin 2) = Matrix.diagonal (fun _ : Fin 1 => (2 : ℂ)) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [minor, Wex, Matrix.submatrix_apply]

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
theorem MatrixAudit09060510Lemma42.Wex_denominator_zero : rhsDenominator Wex 0 (0 : Fin 2) = -(1 / 2 : ℂ) := by
  have hinv : (Matrix.diagonal (fun _ : Fin 1 => (2 : ℂ)))⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 => (2 : ℂ)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    norm_num
  simp only [rhsDenominator, shifted, zero_smul, sub_zero, Wex_minor_two, hinv, Fin.sum_univ_one]
  simp [Wex, one_div]

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
theorem MatrixAudit09060510Lemma42.Wex_denominator_one : rhsDenominator Wex 0 (1 : Fin 2) = 2 := by
  simp only [rhsDenominator, shifted, zero_smul, sub_zero, Wex_minor_zero_zero, Fin.sum_univ_one]
  simp [Wex]

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
theorem MatrixAudit09060510Lemma42.refute_equalityWithTotalizedInverse42 : ¬ equalityWithTotalizedInverse42 := by
  intro h
  have value := h 1 Wex Wex_hermitian 0 Wex_resolvent_defined
  rw [Wex_transform, Fin.sum_univ_two, Wex_denominator_zero, Wex_denominator_one] at value
  norm_num at value

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
theorem MatrixAudit09060510Lemma42.nonreal_not_mem_hermitian_spectrum {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.IsHermitian) (z : ℂ) (hz : z.im ≠ 0) : z ∉ spectrum ℂ W := by
  rw [hW.spectrum_eq_image_range]
  rintro ⟨x, _, h⟩
  exact hz (by simpa using (congrArg Complex.im h).symm)





open Matrix in
open scoped BigOperators InnerProductSpace in
noncomputable def MatrixSpectralReadback09060510.spectralIndex {n : ℕ} (i : Fin n) : Fin n :=
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  e (Fin.cast (Fintype.card_fin n).symm i.rev)

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
noncomputable def MatrixSpectralReadback09060510.increasingEigenvalue {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (i : Fin n) : ℝ := hA.eigenvalues (spectralIndex i)

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.spectralIndex_surjective {n : ℕ} :
    Function.Surjective (@spectralIndex n) := by
  classical
  intro i
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨(Fin.cast (Fintype.card_fin n) (e.symm i)).rev, ?_⟩
  simp [spectralIndex, e]

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.mem_range_increasingEigenvalue {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {lam : ℝ} : lam ∈ spectrum ℝ A ↔
      ∃ i, increasingEigenvalue hA i = lam := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := spectralIndex_surjective i
    exact ⟨j, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨spectralIndex i, hi⟩

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
noncomputable def MatrixSpectralReadback09060510.intervalCount {n : ℕ} (a : Fin n → ℝ) (I : Set ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => a i ∈ I).card

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
noncomputable def MatrixSpectralReadback09060510.countInterval {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (I : Set ℝ) : ℕ := intervalCount (increasingEigenvalue hA) I

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.printedLemma39 : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian),
    B.rank = 1 → ∀ I : Set ℝ, I.OrdConnected →
      |(countInterval (hA.add hB) I : ℤ) - (countInterval hA I : ℤ)| ≤ 1

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.nextIndex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.nextIndex_val {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) :
    (nextIndex i).val = i.val + 1 := Nat.mod_eq_of_lt hi

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
theorem MatrixSpectralReadback09060510.interval_count_of_interlacing {n : ℕ} (a b : Fin n → ℝ)
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, a i ≤ b i)
    (hba : ∀ i j, j.val = i.val + 1 → b i ≤ a j) {I : Set ℝ} (hI : I.OrdConnected) :
    |(intervalCount a I : ℤ) - (intervalCount b I : ℤ)| ≤ 1 := by
  classical
  let A := Finset.univ.filter (fun i => a i ∈ I)
  let B := Finset.univ.filter (fun i => b i ∈ I)
  have amem (i : Fin n) : i ∈ A ↔ a i ∈ I := by simp [A]
  have bmem (i : Fin n) : i ∈ B ↔ b i ∈ I := by simp [B]
  have hA : A.card ≤ B.card + 1 := by
    by_cases hpos : A.Nonempty
    · let m := A.max' hpos
      have hm : m ∈ A := A.max'_mem hpos
      have hs : A.erase m ⊆ B := by
        intro i hi
        obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
        have hlt : i < m := lt_of_le_of_ne (A.le_max' i hi) hne
        have hnext : i.val + 1 < n := by have := m.isLt; omega
        have hnm : nextIndex i ≤ m := by
          change (nextIndex i).val ≤ m.val
          rw [nextIndex_val hnext]
          omega
        apply (bmem i).mpr
        exact hI.out ((amem i).mp hi) ((amem m).mp hm)
          ⟨hab i, (hba _ _ (nextIndex_val hnext)).trans (ha hnm)⟩
      rw [← Finset.card_erase_add_one hm]
      exact Nat.add_le_add_right (Finset.card_le_card hs) 1
    · simp [Finset.not_nonempty_iff_eq_empty.mp hpos]
  have hB : B.card ≤ A.card + 1 := by
    by_cases hpos : B.Nonempty
    · let m := B.max' hpos
      have hm : m ∈ B := B.max'_mem hpos
      have hiLt {i : Fin n} (hi : i ∈ B.erase m) : i < m := by
        obtain ⟨hne, him⟩ := Finset.mem_erase.mp hi
        exact lt_of_le_of_ne (B.le_max' i him) hne
      have hiNat {i : Fin n} (hi : i ∈ B.erase m) : i.val + 1 < n := by
        have := hiLt hi
        have := m.isLt
        omega
      have hmap : Set.MapsTo (@nextIndex n) (↑(B.erase m) : Set (Fin n)) (↑A : Set (Fin n)) := by
        intro i hi
        have hnm : nextIndex i ≤ m := by
          change (nextIndex i).val ≤ m.val
          rw [nextIndex_val (hiNat hi)]
          have := hiLt hi
          omega
        apply (amem (nextIndex i)).mpr
        exact hI.out ((bmem i).mp (Finset.mem_of_mem_erase hi)) ((bmem m).mp hm)
          ⟨hba _ _ (nextIndex_val (hiNat hi)), (hab _).trans (hb hnm)⟩
      have hinj : (↑(B.erase m) : Set (Fin n)).InjOn nextIndex := by
        intro i hi j hj heq
        have ev := congrArg Fin.val heq
        rw [nextIndex_val (hiNat hi), nextIndex_val (hiNat hj)] at ev
        exact Fin.ext (by omega)
      rw [← Finset.card_erase_add_one hm]
      exact Nat.add_le_add_right (Finset.card_le_card_of_injOn (s := B.erase m) (t := A) _ hmap hinj) 1
    · simp [Finset.not_nonempty_iff_eq_empty.mp hpos]
  change |(A.card : ℤ) - (B.card : ℤ)| ≤ 1
  rw [abs_le]
  omega


open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.spectralMass {n : ℕ} (x : Fin n → ℂ) : ℝ := ∑ j, Complex.normSq (x j)

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.spectralQuadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) : ℝ := (star x ⬝ᵥ (A *ᵥ x)).re

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
noncomputable def MatrixSpectralReadback09060510.eigenCoordinateIso {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := by
  let U := hA.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℂ := U
  have hl : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
  have hr : V * Vᴴ = 1 := Unitary.coe_mul_star_self U
  exact { toLinearMap := V.mulVecLin
          invFun := Vᴴ.mulVec
          left_inv := fun x => by change Vᴴ.mulVec (V.mulVec x) = x; rw [mulVec_mulVec, hl, one_mulVec]
          right_inv := fun x => by change V.mulVec (Vᴴ.mulVec x) = x; rw [mulVec_mulVec, hr, one_mulVec] }

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.eigenCoordinateForms {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (v : Fin n → ℂ) :
    spectralQuadratic A (eigenCoordinateIso hA v) =
      (∑ j, hA.eigenvalues j * Complex.normSq (v j)) ∧
    spectralMass (eigenCoordinateIso hA v) = spectralMass v := by
  let U := hA.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℂ := U
  have hl : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
  have hd : Vᴴ * A * V = Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  have hdot (y : Fin n → ℂ) : star (V *ᵥ v) ⬝ᵥ y = star v ⬝ᵥ (Vᴴ *ᵥ y) := by
    rw [star_mulVec, dotProduct_mulVec]
  have hmass (x : Fin n → ℂ) : spectralMass x = (star x ⬝ᵥ x).re := by
    simp only [spectralMass, dotProduct, Complex.re_sum, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    simp
  constructor
  · change (star (V *ᵥ v) ⬝ᵥ (A *ᵥ (V *ᵥ v))).re = _
    rw [hdot, mulVec_mulVec, mulVec_mulVec, hd]
    simp only [dotProduct, mulVec_diagonal, Complex.re_sum, Pi.star_apply, ← mul_assoc]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (star (v j)) _, mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    simp
  · change spectralMass (V *ᵥ v) = spectralMass v
    rw [hmass, hmass, hdot, mulVec_mulVec, hl, one_mulVec]

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.supportedCoordinates {n : ℕ} (s : Finset (Fin n)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {x | ∀ j ∉ s, x j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by intro x y hx hy j hj; change x j+y j=0; rw [hx j hj,hy j hj,add_zero]
  smul_mem' := by intro r x hx j hj; change r*x j=0; rw [hx j hj,mul_zero]

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
noncomputable def MatrixSpectralReadback09060510.supportedCoordinatesIso {n : ℕ} (s : Finset (Fin n)) :
    supportedCoordinates s ≃ₗ[ℂ] (s → ℂ) := by
  classical
  refine { toFun := fun f j => f.val j.val
           invFun := fun f => ⟨fun j => if h : j ∈ s then f ⟨j,h⟩ else 0, ?_⟩
           left_inv := ?_
           right_inv := ?_
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl }
  · intro j hj
    exact dite_eq_right hj
  · intro f
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ s
    · exact dite_eq_left hj
    · exact (dite_eq_right hj).trans (f.property j hj).symm
  · intro f
    funext j
    exact dite_eq_left j.property

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.supportedCoordinatesDim {n : ℕ} (s : Finset (Fin n)) :
    Module.finrank ℂ (supportedCoordinates s) = s.card := by
  rw [(supportedCoordinatesIso s).finrank_eq]
  simp

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
noncomputable def MatrixSpectralReadback09060510.ascendingIndex (n : ℕ) : Fin n ≃ Fin n :=
  Fin.revPerm.trans ((Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))))

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.increasingEigenvalue_mono {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : Monotone (increasingEigenvalue hA) := by
  intro i j hij
  have h (k : Fin n) : increasingEigenvalue hA k =
      hA.eigenvalues₀ (Fin.castOrderIso (Fintype.card_fin n).symm k.rev) := by
    simp [increasingEigenvalue, spectralIndex, Matrix.IsHermitian.eigenvalues]
  rw [h i, h j]
  exact hA.eigenvalues₀_antitone
    ((Fin.castOrderIso (Fintype.card_fin n).symm).monotone (Fin.rev_le_rev.mpr hij))

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.eigenvalueBands {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (i : Fin n) :
    ∃ L H : Submodule ℂ (Fin n → ℂ),
      Module.finrank ℂ L = i.val+1 ∧ Module.finrank ℂ H = n-i.val ∧
      (∀ x ∈ L, spectralQuadratic A x ≤ increasingEigenvalue hA i * spectralMass x) ∧
      (∀ x ∈ H, increasingEigenvalue hA i * spectralMass x ≤ spectralQuadratic A x) := by
  classical
  let e := eigenCoordinateIso hA
  let p := ascendingIndex n
  let lo := (Finset.Iic i).map p.toEmbedding
  let hi := (Finset.Ici i).map p.toEmbedding
  refine ⟨(supportedCoordinates lo).map e.toLinearMap, (supportedCoordinates hi).map e.toLinearMap,
    ?_, ?_, ?_, ?_⟩
  · rw [e.finrank_map_eq, supportedCoordinatesDim]; simp [lo, Fin.card_Iic]
  · rw [e.finrank_map_eq, supportedCoordinatesDim]; simp [hi, Fin.card_Ici]
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
    have h := eigenCoordinateForms hA v
    change spectralQuadratic A (eigenCoordinateIso hA v) ≤
      increasingEigenvalue hA i * spectralMass (eigenCoordinateIso hA v)
    rw [h.1, h.2, spectralMass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ lo
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      exact mul_le_mul_of_nonneg_right (increasingEigenvalue_mono hA (Finset.mem_Iic.mp hk))
        (Complex.normSq_nonneg _)
    · simp [hv j hj]
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
    have h := eigenCoordinateForms hA v
    change increasingEigenvalue hA i * spectralMass (eigenCoordinateIso hA v) ≤
      spectralQuadratic A (eigenCoordinateIso hA v)
    rw [h.1, h.2, spectralMass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ hi
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      exact mul_le_mul_of_nonneg_right (increasingEigenvalue_mono hA (Finset.mem_Ici.mp hk))
        (Complex.normSq_nonneg _)
    · simp [hv j hj]

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.spectralMass_pos {n : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0) :
    0 < spectralMass x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi)
    (Finset.single_le_sum (f := fun j => Complex.normSq (x j))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i))

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.subspaceIntersectionDim {n : ℕ} (S T : Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ S + Module.finrank ℂ T ≤ n + Module.finrank ℂ ↥(S ⊓ T) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S T
  have hle : Module.finrank ℂ ↥(S ⊔ T) ≤ n := by simpa using (Submodule.finrank_le (S ⊔ T))
  omega

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.subspaceIntersection {n : ℕ} (S T : Submodule ℂ (Fin n → ℂ))
    (h : n < Module.finrank ℂ S + Module.finrank ℂ T) :
    ∃ x : Fin n → ℂ, x ∈ S ∧ x ∈ T ∧ x ≠ 0 := by
  have hd := subspaceIntersectionDim S T
  have hne : S ⊓ T ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hd
    omega
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x,hx.1,hx.2,h0⟩

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.interlacingOfQuadraticOrder {n : ℕ} {A D : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (K : Submodule ℂ (Fin n → ℂ))
    (hK : n ≤ Module.finrank ℂ K + 1)
    (hOrder : ∀ x, spectralQuadratic A x ≤ spectralQuadratic D x)
    (hEqual : ∀ x ∈ K, spectralQuadratic A x = spectralQuadratic D x) :
    (∀ i, increasingEigenvalue hA i ≤ increasingEigenvalue hD i) ∧
    (∀ i j : Fin n, j.val = i.val + 1 → increasingEigenvalue hD i ≤ increasingEigenvalue hA j) := by
  constructor
  · intro i
    obtain ⟨_, HA, _, hdA, _, hva⟩ := eigenvalueBands hA i
    obtain ⟨LD, _, hdD, _, hvd, _⟩ := eigenvalueBands hD i
    have hd : n < Module.finrank ℂ HA + Module.finrank ℂ LD := by
      rw [hdA, hdD]
      have := i.isLt
      omega
    obtain ⟨x, hxA, hxD, hx0⟩ := subspaceIntersection HA LD hd
    exact le_of_mul_le_mul_right ((hva x hxA).trans ((hOrder x).trans (hvd x hxD)))
      (spectralMass_pos hx0)
  · intro i j hij
    obtain ⟨LA, _, hdA, _, hva, _⟩ := eigenvalueBands hA j
    obtain ⟨_, HD, _, hdD, _, hvd⟩ := eigenvalueBands hD i
    have hs := subspaceIntersectionDim LA K
    have hd : n < Module.finrank ℂ ↥(LA ⊓ K) + Module.finrank ℂ HD := by omega
    obtain ⟨x, hx, hxD, hx0⟩ := subspaceIntersection (LA ⊓ K) HD hd
    exact le_of_mul_le_mul_right ((hvd x hxD).trans ((hEqual x hx.2).symm.le.trans (hva x hx.1)))
      (spectralMass_pos hx0)

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.spectralQuadratic_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    spectralQuadratic (A+B) x = spectralQuadratic A x + spectralQuadratic B x := by
  simp [spectralQuadratic, Matrix.add_mulVec, dotProduct_add]

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.rankOneQuadratic_sign {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsHermitian) (hr : B.rank = 1) :
    (∀ x, 0 ≤ spectralQuadratic B x) ∨ (∀ x, spectralQuadratic B x ≤ 0) := by
  classical
  have hsub : Subsingleton {i // hB.eigenvalues i ≠ 0} :=
    Fintype.card_le_one_iff_subsingleton.mp ((hB.rank_eq_card_non_zero_eigs.symm.trans hr).le)
  by_cases hp : ∀ j, 0 ≤ hB.eigenvalues j
  · left
    intro x
    obtain ⟨v, rfl⟩ := (eigenCoordinateIso hB).surjective x
    rw [(eigenCoordinateForms hB v).1]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (Complex.normSq_nonneg _)
  · push Not at hp
    obtain ⟨j, hj⟩ := hp
    have hn (i : Fin n) : hB.eigenvalues i ≤ 0 := by
      by_contra! hi
      have he := hsub.elim ⟨i, ne_of_gt hi⟩ ⟨j, ne_of_lt hj⟩
      have hij : i = j := congrArg Subtype.val he
      rw [hij] at hi
      linarith
    right
    intro x
    obtain ⟨v, rfl⟩ := (eigenCoordinateIso hB).surjective x
    rw [(eigenCoordinateForms hB v).1]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hn i) (Complex.normSq_nonneg _)

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
theorem MatrixSpectralReadback09060510.prove_printedLemma39 : printedLemma39 := by
  classical
  intro n A B hA hB hr I hI
  let K := LinearMap.ker B.mulVecLin
  have hdim := B.mulVecLin.finrank_range_add_finrank_ker
  have hrank : Module.finrank ℂ (LinearMap.range B.mulVecLin) = 1 := by
    have h := B.rank_eq_finrank_range_toLin (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))
    rw [Matrix.toLin_eq_toLin'] at h
    change B.rank = Module.finrank ℂ (LinearMap.range B.mulVecLin) at h
    exact h.symm.trans hr
  have hdimK : n ≤ Module.finrank ℂ K + 1 := by
    have hn : Module.finrank ℂ (Fin n → ℂ) = n := by simp
    rw [hrank, hn] at hdim
    change n ≤ Module.finrank ℂ (LinearMap.ker B.mulVecLin) + 1
    omega
  have hEq (x : Fin n → ℂ) (hx : x ∈ K) :
      spectralQuadratic A x = spectralQuadratic (A+B) x := by
    have hz : B *ᵥ x = 0 := hx
    rw [spectralQuadratic_add]
    simp [spectralQuadratic, hz]
  rcases rankOneQuadratic_sign hB hr with hpos | hneg
  · have hOrder (x : Fin n → ℂ) : spectralQuadratic A x ≤ spectralQuadratic (A+B) x := by
      rw [spectralQuadratic_add]
      linarith [hpos x]
    have hi := interlacingOfQuadraticOrder hA (hA.add hB) K hdimK hOrder hEq
    simpa only [countInterval, abs_sub_comm] using interval_count_of_interlacing _ _
      (increasingEigenvalue_mono hA) (increasingEigenvalue_mono (hA.add hB)) hi.1 hi.2 hI
  · have hOrder (x : Fin n → ℂ) : spectralQuadratic (A+B) x ≤ spectralQuadratic A x := by
      rw [spectralQuadratic_add]
      linarith [hneg x]
    have hi := interlacingOfQuadraticOrder (hA.add hB) hA K hdimK hOrder (fun x hx => (hEq x hx).symm)
    exact interval_count_of_interlacing _ _
      (increasingEigenvalue_mono (hA.add hB)) (increasingEigenvalue_mono hA) hi.1 hi.2 hI


open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.topMinor {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Matrix (Fin m) (Fin m) ℂ := A.submatrix Fin.castSucc Fin.castSucc

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.truncatedLastCol {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun j => A j.castSucc (Fin.last m))

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
abbrev MatrixSpectralReadback09060510.SpectralBasis (m : ℕ) := OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m))

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.basisEigenvectors {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (u : SpectralBasis m) : Prop :=
  ∀ j, M *ᵥ ⇑(u j) = ((increasingEigenvalue hM j : ℝ) : ℂ) • ⇑(u j)

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.printedLemma40 : Prop :=
  ∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hA : A.IsHermitian)
    (hM : (topMinor A).IsHermitian) (u : SpectralBasis m),
    basisEigenvectors hM u → (∀ j, ⟪u j, truncatedLastCol A⟫_ℂ ≠ 0) → ∀ i : Fin (m + 1),
      (∑ j : Fin m, ‖⟪u j, truncatedLastCol A⟫_ℂ‖^2 /
        (increasingEigenvalue hM j - increasingEigenvalue hA i)) =
      (A (Fin.last m) (Fin.last m)).re - increasingEigenvalue hA i

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.printedLemma40WithDomain : Prop :=
  printedLemma40 ∧
  ∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hA : A.IsHermitian)
    (hM : (topMinor A).IsHermitian) (u : SpectralBasis m),
    basisEigenvectors hM u → (∀ j, ⟪u j, truncatedLastCol A⟫_ℂ ≠ 0) →
    ∀ (i : Fin (m + 1)) (j : Fin m), increasingEigenvalue hM j - increasingEigenvalue hA i ≠ 0

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.frontBlock {m : ℕ} (a : ℝ) (X : EuclideanSpace ℂ (Fin m))
    (M : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Fin.cons (Fin.cons (a : ℂ) (fun j => star (X j)))
    (fun i => Fin.cons (X i) (M i))

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.printedLemma41 : Prop :=
  ∀ (m : ℕ) (a : ℝ) (X : EuclideanSpace ℂ (Fin m)) (M : Matrix (Fin m) (Fin m) ℂ)
    (hM : M.IsHermitian) (hA : (frontBlock a X M).IsHermitian)
    (u : SpectralBasis m), basisEigenvectors hM u →
    ∀ (i : Fin (m + 1)) (x : ℂ) (v : EuclideanSpace ℂ (Fin m)),
      ‖(WithLp.toLp 2 (Fin.cons x (⇑v)) : EuclideanSpace ℂ (Fin (m + 1)))‖ = 1 →
      (frontBlock a X M) *ᵥ Fin.cons x (⇑v) =
        ((increasingEigenvalue hA i : ℝ) : ℂ) • Fin.cons x (⇑v) →
      (∀ j : Fin m, increasingEigenvalue hM j ≠ increasingEigenvalue hA i) →
      ‖x‖^2 = 1 / (1 + ∑ j : Fin m,
        ((increasingEigenvalue hM j - increasingEigenvalue hA i)^2)⁻¹ * ‖⟪u j, X⟫_ℂ‖^2)

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.matrix40 : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,1; 0,0,1; 1,1,1]

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.matrix40_hermitian : matrix40.IsHermitian := by
  change matrix40ᴴ = matrix40
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix40, Matrix.conjTranspose_apply]

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
lemma MatrixSpectralReadback09060510.matrix40_topMinor : topMinor matrix40 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [topMinor, matrix40, Matrix.submatrix_apply]

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
theorem MatrixSpectralReadback09060510.refute_printedLemma40 : ¬ printedLemma40 := by
  intro hp
  have hM : (topMinor matrix40).IsHermitian := matrix40_topMinor ▸ Matrix.isHermitian_zero
  let u := EuclideanSpace.basisFun (Fin 2) ℂ
  have hm : hM.eigenvalues = 0 := hM.eigenvalues_eq_zero_iff.mpr matrix40_topMinor
  have hμ (j : Fin 2) : increasingEigenvalue hM j = 0 := by simp [increasingEigenvalue, hm]
  have hu : basisEigenvectors hM u := by
    intro j
    rw [hμ, matrix40_topMinor]
    simp
  have hc : ∀ j, ⟪u j, truncatedLastCol matrix40⟫_ℂ ≠ 0 := by
    intro j
    fin_cases j <;> simp [u, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_eq_star_dotProduct,
      truncatedLastCol, matrix40, dotProduct, Fin.sum_univ_two, EuclideanSpace.single]
  have hMem : (0 : ℝ) ∈ spectrum ℝ matrix40 := by
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff, ← Matrix.mulVec_injective_iff_isUnit]
    intro hInj
    have hz : matrix40 *ᵥ (![1,-1,0] : Fin 3 → ℂ) = matrix40 *ᵥ 0 := by
      ext j
      fin_cases j <;> simp [matrix40, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h := congrFun (hInj hz) (0 : Fin 3)
    simp at h
  obtain ⟨i, hi⟩ := (mem_range_increasingEigenvalue matrix40_hermitian).mp hMem
  have h := hp 2 matrix40 matrix40_hermitian hM u hu hc i
  simp only [hμ, hi, sub_self, sub_zero, div_zero, Finset.sum_const_zero] at h
  norm_num [matrix40] at h

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
theorem MatrixSpectralReadback09060510.refute_printedLemma40WithDomain : ¬ printedLemma40WithDomain :=
  fun h => refute_printedLemma40 h.1

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
theorem MatrixSpectralReadback09060510.prove_printedLemma41 : printedLemma41 := by
  intro m a X M hM hA u hu i x v hunit heig hgap
  let lam := increasingEigenvalue hA i
  let μ := increasingEigenvalue hM
  let T := M.toEuclideanLin
  have hSym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hTail : x • X + T v = (lam : ℂ) • v := by
    ext j
    change x * X j + (M *ᵥ ⇑v) j = (lam : ℂ) * v j
    have h := congrFun heig j.succ
    simpa [frontBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, lam, mul_comm (X j) x] using h
  let term := fun j : Fin m => ((μ j - lam)^2)⁻¹ * ‖⟪u j, X⟫_ℂ‖^2
  have hCoord (j : Fin m) : ‖⟪u j, v⟫_ℂ‖^2 = ‖x‖^2 * term j := by
    have hTu : T (u j) = (μ j : ℂ) • u j := by
      change WithLp.toLp 2 (M *ᵥ ⇑(u j)) = _
      rw [hu j]
      rfl
    have hEq := congrArg (fun y => ⟪u j, y⟫_ℂ) hTail
    change ⟪u j, x • X + T v⟫_ℂ = ⟪u j, (lam : ℂ) • v⟫_ℂ at hEq
    rw [inner_add_right, inner_smul_right, ← hSym (u j) v, hTu, inner_smul_left,
      inner_smul_right] at hEq
    simp only [Complex.conj_ofReal] at hEq
    have hne : ((μ j - lam : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (hgap j)
    have hDiv : ⟪u j, v⟫_ℂ = -(x * ⟪u j, X⟫_ℂ) / ((μ j - lam : ℝ) : ℂ) := by
      apply (eq_div_iff hne).mpr
      push_cast
      linear_combination hEq
    rw [hDiv, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, div_pow,
      mul_pow, sq_abs, div_eq_mul_inv]
    unfold term
    ring
  have hParseval : ‖v‖^2 = ∑ j : Fin m, ‖⟪u j, v⟫_ℂ‖^2 := by
    calc
      ‖v‖^2 = ‖u.repr v‖^2 := by simp
      _ = _ := by rw [EuclideanSpace.norm_sq_eq]; simp_rw [u.repr_apply_apply]
  have hNorm : ‖x‖^2 + ‖v‖^2 = 1 := by
    have h := congrArg (fun y : ℝ => y^2) hunit
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at h
    change ‖x‖^2 + (∑ j : Fin m, ‖v j‖^2) = (1 : ℝ)^2 at h
    rw [EuclideanSpace.norm_sq_eq]
    simpa using h
  simp_rw [hCoord, ← Finset.mul_sum] at hParseval
  rw [hParseval, ← mul_one_add] at hNorm
  change ‖x‖^2 = 1 / (1 + ∑ j, term j)
  apply (eq_div_iff ?_).mpr hNorm
  exact ne_of_gt (by unfold term; positivity)




open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
open MeasureTheory ProbabilityTheory in
def MatrixSpectralReadback09060510.ProjectionInputs {n : ℕ} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℂ (Fin n)) (K : ℝ) : Prop :=
  Measurable (fun ω j => X ω j) ∧ ProbabilityTheory.iIndepFun (fun j : Fin n => fun ω => X ω j) P ∧
  (∀ᵐ ω ∂P, ∀ j, ‖X ω j‖ ≤ K) ∧ 10 ≤ K ∧
  ∀ j : Fin n, (∫ ω, X ω j ∂P) = 0 ∧ (∫ ω, ‖X ω j‖^2 ∂P) = 1 ∧
    10 * ((∫ ω, ‖X ω j‖^4 ∂P) + 1) ≤ K

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
open MeasureTheory ProbabilityTheory in
noncomputable def MatrixSpectralReadback09060510.projectionDeviation {n : ℕ} (H : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (x : EuclideanSpace ℂ (Fin n)) : ℝ := ‖H.orthogonalProjectionOnto x‖ - Real.sqrt (Module.finrank ℂ H)

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
open MeasureTheory ProbabilityTheory in
def MatrixSpectralReadback09060510.printedLemma43Tail : Prop :=
  ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℂ (Fin n)) (K : ℝ) (H : Submodule ℂ (EuclideanSpace ℂ (Fin n))),
    ProjectionInputs P X K → ∀ t : ℝ, 0 ≤ t →
    P.real {ω | t ≤ |projectionDeviation H (X ω)|} ≤ 10 * Real.exp (-(t^2 / (10 * K^2)))

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
open MeasureTheory ProbabilityTheory in
def MatrixSpectralReadback09060510.printedLemma43Overwhelming : Prop :=
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (X : ∀ n, Ω n → EuclideanSpace ℂ (Fin n))
    (K : ℕ → ℝ) (H : ∀ n, Submodule ℂ (EuclideanSpace ℂ (Fin n))),
    (∀ n, ProjectionInputs (P n) (X n) (K n)) → ∃ B : ℝ, 0 < B ∧
    ∀ C : ℝ, 0 < C → ∃ A : ℝ, 0 < A ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (P n).real {ω | B * K n * Real.log n < |projectionDeviation (H n) (X n ω)|} ≤
      A * (n : ℝ)^(-C)

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
open MeasureTheory ProbabilityTheory in
def MatrixSpectralReadback09060510.printedLemma43 : Prop := printedLemma43Tail.{u} ∧ printedLemma43Overwhelming.{u}

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
open MeasureTheory ProbabilityTheory in
theorem MatrixSpectralReadback09060510.lemma43_overwhelming_of_tail (htail : printedLemma43Tail.{u}) : printedLemma43Overwhelming.{u} := by
  intro Ω ms P prob X K H hX
  refine ⟨1, by norm_num, fun C hC => ⟨10, by norm_num, ?_⟩⟩
  have hlimit : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.mp hlimit) (10*C)
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hn₂ : 2 ≤ n := (le_max_right N₀ 2).trans hn
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 10*C ≤ Real.log n := hN₀ n ((le_max_left N₀ 2).trans hn)
  have hl₀ : 0 ≤ Real.log n := by linarith
  have hK : 10 ≤ K n := (hX n).2.2.2.1
  have hK₀ : K n ≠ 0 := by linarith
  have hs : (K n * Real.log n)^2 / (10 * (K n)^2) = (Real.log n)^2 / 10 := by
    field_simp
  simp only [one_mul]
  calc
    _ ≤ (P n).real {ω | K n * Real.log n ≤ |projectionDeviation (H n) (X n ω)|} :=
      measureReal_mono (fun _ hw => Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hw)))
    _ ≤ 10 * Real.exp (-((K n * Real.log n)^2 / (10 * (K n)^2))) :=
      htail n (Ω n) (P n) (X n) (K n) (H n) (hX n) _ (mul_nonneg (by linarith) hl₀)
    _ ≤ 10 * (n : ℝ)^(-C) := by
      rw [hs, Real.rpow_def_of_pos hnPos]
      gcongr
      have hprod := mul_le_mul_of_nonneg_left hl hl₀
      nlinarith





open MatrixSpectralReadback09060510 in
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexInnerProductSpace BigOperators in
theorem MatrixSpectralReadback09060510.quadratic_bound {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) : |spectralQuadratic B x| ≤ ‖B‖ * spectralMass x := by
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
  let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (B *ᵥ x)
  have he : spectralQuadratic B x = (inner ℂ v w).re := by
    simp [spectralQuadratic, PiLp.inner_apply, v, w, dotProduct, mul_comm]
  have hn : ‖v‖ ^ 2 = spectralMass x := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    simp [spectralMass, v, Complex.sq_norm]
  have hw : ‖w‖ ≤ ‖B‖ * ‖v‖ := B.l2_opNorm_mulVec v
  calc
    |spectralQuadratic B x| = |(inner ℂ v w).re| := congrArg abs he
    _ ≤ ‖inner ℂ v w‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm v w
    _ ≤ ‖v‖ * (‖B‖ * ‖v‖) := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ = ‖B‖ * spectralMass x := by rw [← hn]; ring

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexInnerProductSpace BigOperators in
def MatrixSpectralReadback09060510.printedWeyl : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin n), increasingEigenvalue hA i - ‖B‖ ≤ increasingEigenvalue (hA.add hB) i ∧
      increasingEigenvalue (hA.add hB) i ≤ increasingEigenvalue hA i + ‖B‖

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexInnerProductSpace BigOperators in
theorem MatrixSpectralReadback09060510.provePrintedWeyl : printedWeyl := by
  intro n A B hA hB i
  obtain ⟨LA, HA, lA, uA, lowA, highA⟩ := eigenvalueBands hA i
  obtain ⟨LB, HB, lB, uB, lowB, highB⟩ := eigenvalueBands (hA.add hB) i
  have hi := i.isLt
  have hd₁ : n < Module.finrank ℂ HA + Module.finrank ℂ LB := by rw [uA,lB]; omega
  have hd₂ : n < Module.finrank ℂ LA + Module.finrank ℂ HB := by rw [lA,uB]; omega
  obtain ⟨x, xA, xB, hx⟩ := subspaceIntersection HA LB hd₁
  obtain ⟨y, yA, yB, hy⟩ := subspaceIntersection LA HB hd₂
  have hx1 := highA x xA
  have hx2 := lowB x xB
  have hx3 := (abs_le.mp (quadratic_bound B x)).1
  have hy1 := lowA y yA
  have hy2 := highB y yB
  have hy3 := (abs_le.mp (quadratic_bound B y)).2
  rw [spectralQuadratic_add] at hx2 hy2
  refine ⟨le_of_mul_le_mul_right ?_ (spectralMass_pos hx),
    le_of_mul_le_mul_right ?_ (spectralMass_pos hy)⟩
  · rw [sub_mul]
    linarith only [hx1,hx2,hx3]
  · rw [add_mul]
    linarith only [hy1,hy2,hy3]




open MeasureTheory in
open scoped ENNReal in
noncomputable def TVTruncatedMoments.moment (μ : Measure ℝ) (k : ℕ) : ℝ :=
  ∫ x, x ^ k ∂μ

open TVTruncatedMoments in
open MeasureTheory in
open scoped ENNReal in
def TVTruncatedMoments.HasMoments (μ : Measure ℝ) (a b : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable (fun x : ℝ => x ^ 4) μ ∧
    moment μ 1 = 0 ∧ moment μ 2 = 1 ∧ moment μ 3 = a ∧ moment μ 4 = b

open TVTruncatedMoments in
open MeasureTheory in
open scoped ENNReal in
def TVTruncatedMoments.ExactlyTwoPoints (μ : Measure ℝ) : Prop :=
  ∃ r s : ℝ, r ≠ s ∧ (∀ᵐ x ∂μ, x = r ∨ x = s) ∧ 0 < μ {r} ∧ 0 < μ {s}

open TVTruncatedMoments in
open MeasureTheory in
open scoped ENNReal in
lemma TVTruncatedMoments.lower_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h4 : Integrable (fun x : ℝ => x ^ 4) μ) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun x : ℝ => x ^ k) μ := by
  have hBound : Integrable (fun x : ℝ => (1 : ℝ) + ‖x ^ 4‖) μ :=
    (integrable_const 1).add h4.norm
  apply hBound.mono' (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
  by_cases hx : |x| ≤ 1
  · have h := pow_le_one₀ (abs_nonneg x) hx (n := k)
    exact h.trans (le_add_of_nonneg_right (pow_nonneg (abs_nonneg x) _))
  · have h := pow_le_pow_right₀ (le_of_not_ge hx) hk
    exact h.trans (le_add_of_nonneg_left zero_le_one)

open TVTruncatedMoments in
open MeasureTheory in
open scoped ENNReal in
lemma TVTruncatedMoments.roots (a c : ℝ) (hc : 0 < c) :
    ∃ r s : ℝ, 0 < r ∧ s < 0 ∧ r + s = a ∧ r * s = -c := by
  let d := Real.sqrt (a ^ 2 + 4 * c)
  have hdSq : d ^ 2 = a ^ 2 + 4 * c := Real.sq_sqrt (by positivity)
  have hlt : |a| < d := by
    dsimp [d]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  obtain ⟨hleft, hright⟩ := abs_lt.mp hlt
  refine ⟨(a + d) / 2, (a - d) / 2, by linarith, by linarith, by ring, ?_⟩
  nlinarith only [hdSq]

open TVTruncatedMoments in
open MeasureTheory in
open scoped ENNReal in
lemma TVTruncatedMoments.squared_integral {μ : Measure ℝ} {a b : ℝ} (hm : HasMoments μ a b) :
    Integrable (fun x : ℝ => (x ^ 2 - a * x - 1) ^ 2) μ ∧
      (∫ x, (x ^ 2 - a * x - 1) ^ 2 ∂μ) = b - a ^ 2 - 1 := by
  obtain ⟨hprob, h4, hm1, hm2, hm3, hm4⟩ := hm
  let _ : IsProbabilityMeasure μ := hprob
  have h1 := lower_integrable h4 (k := 1) (by decide)
  have h2 := lower_integrable h4 (k := 2) (by decide)
  have h3 := lower_integrable h4 (k := 3) (by decide)
  have hc := integrable_const (μ := μ) (1 : ℝ)
  have heq : (fun x : ℝ => (x ^ 2 - a * x - 1) ^ 2) =
      fun x => x ^ 4 + (-2 * a) * x ^ 3 + (a ^ 2 - 2) * x ^ 2 + (2 * a) * x ^ 1 + 1 := by
    funext x
    ring
  rw [heq]
  have ht3 := h3.const_mul (-2 * a)
  have ht2 := h2.const_mul (a ^ 2 - 2)
  have ht1 := h1.const_mul (2 * a)
  refine ⟨(((h4.add ht3).add ht2).add ht1).add hc, ?_⟩
  have e0 := integral_add (((h4.add ht3).add ht2).add ht1) hc
  have e1 := integral_add ((h4.add ht3).add ht2) ht1
  have e2 := integral_add (h4.add ht3) ht2
  have e3 := integral_add h4 ht3
  simp only [Pi.add_apply] at e0 e1 e2 e3
  rw [e0, e1, e2, e3]
  have hun : μ.real Set.univ = 1 := by simp
  simp only [integral_const_mul, integral_const, hun, one_smul]
  change moment μ 4 + (-2 * a) * moment μ 3 + (a ^ 2 - 2) * moment μ 2 +
    (2 * a) * moment μ 1 + 1 = _
  rw [hm1, hm2, hm3, hm4]
  ring

open TVTruncatedMoments in
open MeasureTheory in
open scoped ENNReal in
lemma TVTruncatedMoments.not_constant {μ : Measure ℝ} {a b t : ℝ} (hm : HasMoments μ a b) :
    ¬ (∀ᵐ x ∂μ, x = t) := by
  obtain ⟨hprob, _, hm1, hm2, _, _⟩ := hm
  let _ : IsProbabilityMeasure μ := hprob
  intro ht
  have hc (k : ℕ) : moment μ k = t ^ k := by
    unfold moment
    calc
      (∫ x, x ^ k ∂μ) = ∫ _x, t ^ k ∂μ := by
        apply integral_congr_ae
        filter_upwards [ht] with x hx
        rw [hx]
      _ = t ^ k := by simp
  have ht0 : t = 0 := by simpa using (hc 1).symm.trans hm1
  rw [hc 2, ht0] at hm2
  norm_num at hm2

open TVTruncatedMoments in
open MeasureTheory in
open scoped ENNReal in
lemma TVTruncatedMoments.quadratic_of_two_points {μ : Measure ℝ} {a b r s : ℝ}
    (hm : HasMoments μ a b) (hrs : ∀ᵐ x ∂μ, x = r ∨ x = s) :
    r + s = a ∧ r * s = -1 := by
  obtain ⟨hprob, h4, hm1, hm2, hm3, _⟩ := hm
  let _ : IsProbabilityMeasure μ := hprob
  have h1 := lower_integrable h4 (k := 1) (by decide)
  have h2 := lower_integrable h4 (k := 2) (by decide)
  have h3 := lower_integrable h4 (k := 3) (by decide)
  have hq : (fun x : ℝ => x ^ 2 + (-(r + s)) * x ^ 1 + r * s) =ᵐ[μ]
      (fun _ => 0) := by
    filter_upwards [hrs] with x hx
    rcases hx with rfl | rfl <;> ring
  have hq' : (fun x : ℝ => x ^ 3 + (-(r + s)) * x ^ 2 + (r * s) * x ^ 1) =ᵐ[μ]
      (fun _ => 0) := by
    filter_upwards [hrs] with x hx
    rcases hx with rfl | rfl <;> ring
  have hqint := integral_congr_ae hq
  have hqint' := integral_congr_ae hq'
  have ht1 := h1.const_mul (-(r + s))
  have ht2 := h2.const_mul (-(r + s))
  have hlast := h1.const_mul (r * s)
  have e0 := integral_add (h2.add ht1) (integrable_const (r * s))
  have e1 := integral_add h2 ht1
  have e2 := integral_add (h3.add ht2) hlast
  have e3 := integral_add h3 ht2
  simp only [Pi.add_apply] at e0 e2
  rw [e0, e1] at hqint
  rw [e2, e3] at hqint'
  have hun : μ.real Set.univ = 1 := by simp
  simp only [integral_const_mul, integral_const, hun, one_smul] at hqint hqint'
  change moment μ 2 + (-(r + s)) * moment μ 1 + r * s = 0 at hqint
  change moment μ 3 + (-(r + s)) * moment μ 2 + (r * s) * moment μ 1 = 0 at hqint'
  rw [hm2, hm1] at hqint
  rw [hm3, hm2, hm1] at hqint'
  constructor <;> linarith

open TVTruncatedMoments in
open MeasureTheory in
open scoped ENNReal in
lemma TVTruncatedMoments.necessary {μ : Measure ℝ} {a b : ℝ} (hm : HasMoments μ a b) :
    0 ≤ b - a ^ 2 - 1 ∧ (b - a ^ 2 - 1 = 0 ↔ ExactlyTwoPoints μ) := by
  obtain ⟨hInt, hValue⟩ := squared_integral hm
  have hnn : (0 : ℝ → ℝ) ≤ fun x => (x ^ 2 - a * x - 1) ^ 2 :=
    fun x => sq_nonneg _
  have hzero := integral_eq_zero_iff_of_nonneg hnn hInt
  rw [hValue] at hzero
  refine ⟨hValue ▸ integral_nonneg hnn, ?_⟩
  constructor
  · intro h
    obtain ⟨r, s, hr, hs, hsum, hprod⟩ := roots a 1 zero_lt_one
    have hroots : ∀ᵐ x ∂μ, x = r ∨ x = s := by
      filter_upwards [hzero.mp h] with x hx
      change (x ^ 2 - a * x - 1) ^ 2 = 0 at hx
      have hfactor : (x - r) * (x - s) = x ^ 2 - a * x - 1 := by
        calc
          _ = x ^ 2 - (r + s) * x + r * s := by ring
          _ = _ := by rw [hsum, hprod]; ring
      have hp : (x - r) * (x - s) = 0 := by
        rw [hfactor]
        exact sq_eq_zero_iff.mp hx
      simpa only [sub_eq_zero] using mul_eq_zero.mp hp
    have hmass (t v : ℝ) (hpair : ∀ᵐ x ∂μ, x = t ∨ x = v) : 0 < μ {t} := by
      by_contra! hNull
      have hAE : ∀ᵐ x ∂μ, x ≠ t := by
        rw [ae_iff]
        simpa using le_antisymm hNull bot_le
      apply not_constant hm (t := v)
      filter_upwards [hpair, hAE] with x hx hn
      exact hx.resolve_left hn
    refine ⟨r, s, ne_of_gt (hs.trans hr), hroots, hmass r s hroots, ?_⟩
    exact hmass s r (hroots.mono (fun _ hx => hx.symm))
  · rintro ⟨r, s, _, hrs, _, _⟩
    obtain ⟨hsum, hprod⟩ := quadratic_of_two_points hm hrs
    apply hzero.mpr
    filter_upwards [hrs] with x hx
    have hfactor : (x - r) * (x - s) = x ^ 2 - a * x - 1 := by
      calc
        _ = x ^ 2 - (r + s) * x + r * s := by ring
        _ = _ := by rw [hsum, hprod]; ring
    change (x ^ 2 - a * x - 1) ^ 2 = 0
    rw [← hfactor]
    rcases hx with rfl | rfl <;> simp

open TVTruncatedMoments in
open MeasureTheory in
open scoped ENNReal in
noncomputable def TVTruncatedMoments.threePoint (r s u v w : ℝ) : Measure ℝ :=
  ENNReal.ofReal u • Measure.dirac r + ENNReal.ofReal v • Measure.dirac s +
    ENNReal.ofReal w • Measure.dirac 0

open TVTruncatedMoments in
open MeasureTheory in
open scoped ENNReal in
lemma TVTruncatedMoments.three_point_properties {r s u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (htot : u + v + w = 1) :
    IsProbabilityMeasure (threePoint r s u v w) ∧
    (∀ f : ℝ → ℝ, Integrable f (threePoint r s u v w) ∧
      (∫ x, f x ∂(threePoint r s u v w)) = u * f r + v * f s + w * f 0) := by
  constructor
  · constructor
    simp only [threePoint, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hu hv, ← ENNReal.ofReal_add (add_nonneg hu hv) hw, htot,
      ENNReal.ofReal_one]
  · intro f
    have hi (x mass : ℝ) : Integrable f (ENNReal.ofReal mass • Measure.dirac x) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨((hi r u).add_measure (hi s v)).add_measure (hi 0 w), ?_⟩
    unfold threePoint
    rw [integral_add_measure ((hi r u).add_measure (hi s v)) (hi 0 w),
      integral_add_measure (hi r u) (hi s v)]
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hu,
      ENNReal.toReal_ofReal hv, ENNReal.toReal_ofReal hw, smul_eq_mul]

open TVTruncatedMoments in
open MeasureTheory in
open scoped ENNReal in
lemma TVTruncatedMoments.sufficient (a b : ℝ) (h : 0 ≤ b - a ^ 2 - 1) :
    ∃ μ : Measure ℝ, HasMoments μ a b := by
  let c := b - a ^ 2
  have hc : 1 ≤ c := by dsimp [c]; linarith
  have hc' : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨r, s, hr, hs, hsum, hprod⟩ := roots a c hc'
  have hrs : 0 < r - s := by linarith
  let u := (-s) / (r - s) / c
  let v := r / (r - s) / c
  let w := 1 - 1 / c
  have hu : 0 ≤ u := div_nonneg (div_nonneg (neg_nonneg.mpr hs.le) hrs.le) hc'.le
  have hv : 0 ≤ v := div_nonneg (div_nonneg hr.le hrs.le) hc'.le
  have hw : 0 ≤ w := by
    dsimp [w]
    exact sub_nonneg.mpr ((div_le_iff₀ hc').2 (by simpa using hc))
  have hmass : u + v = 1 / c := by
    dsimp [u, v]
    field_simp [hrs.ne', hc'.ne']
    ring
  have htotal : u + v + w = 1 := by dsimp [w]; rw [hmass]; ring
  have h0 : u * r + v * s = 0 := by
    dsimp [u, v]
    field_simp [hrs.ne', hc'.ne']
    ring
  have hqr : r ^ 2 = a * r + c := by
    linear_combination r * hsum - hprod
  have hqs : s ^ 2 = a * s + c := by
    linear_combination s * hsum - hprod
  have hRec (k : ℕ) : u * r ^ (k + 2) + v * s ^ (k + 2) =
      a * (u * r ^ (k + 1) + v * s ^ (k + 1)) + c * (u * r ^ k + v * s ^ k) := by
    rw [pow_add r k 2, pow_add s k 2, pow_add r k 1, pow_add s k 1, hqr, hqs]
    ring
  have h2 : u * r ^ 2 + v * s ^ 2 = 1 := by
    simpa [h0, hmass, hc'.ne'] using hRec 0
  have h3 : u * r ^ 3 + v * s ^ 3 = a := by
    simpa [h2, h0] using hRec 1
  have h4 : u * r ^ 4 + v * s ^ 4 = b := by
    have hv4 := hRec 2
    norm_num at hv4
    rw [hv4, h2, h3]
    dsimp [c]
    ring
  obtain ⟨hprob, hint⟩ := three_point_properties (r := r) (s := s) hu hv hw htotal
  have hEval (k : ℕ) (hk : k ≠ 0) :
      moment (threePoint r s u v w) k = u * r ^ k + v * s ^ k := by
    exact (hint (fun x => x ^ k)).2.trans (by simp [zero_pow hk])
  refine ⟨threePoint r s u v w, hprob, (hint (fun x => x ^ 4)).1, ?_, ?_, ?_, ?_⟩
  · rw [hEval 1 (by decide)]
    simpa using h0
  · rw [hEval 2 (by decide)]
    exact h2
  · rw [hEval 3 (by decide)]
    exact h3
  · rw [hEval 4 (by decide)]
    exact h4


open TVTruncatedMoments in
open MeasureTheory in
open scoped ENNReal in
def TVTruncatedMoments.statement : Prop :=
  (∀ (μ : Measure ℝ) (a b : ℝ), HasMoments μ a b →
    0 ≤ b - a ^ 2 - 1 ∧ (b - a ^ 2 - 1 = 0 ↔ ExactlyTwoPoints μ)) ∧
  (∀ a b : ℝ, 0 ≤ b - a ^ 2 - 1 → ∃ μ : Measure ℝ, HasMoments μ a b)

open TVTruncatedMoments in
open MeasureTheory in
open scoped ENNReal in
theorem TVTruncatedMoments.proved : statement :=
  ⟨fun _ _ _ => necessary, sufficient⟩




open scoped BigOperators Matrix ComplexConjugate ContDiff in
def MatrixAudit09060510DerivativeReadback.starPrintedOrdersCompatible : Prop :=
  ∀ k m l l' : ℕ, m ≤ k → l ≤ k → l+m-k ≤ l' → l' ≤ min l m →
    l.choose l' * (k-l).choose (m-l') ≠ 0 →
    (k-m = l'+(m-l')) ∧ (m = l-l'+(k-m+l'-l))

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
theorem MatrixAudit09060510DerivativeReadback.starPrintedOrdersIncompatible : ¬ starPrintedOrdersCompatible := by
  intro h
  have hf := (h 3 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  norm_num at hf

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
abbrev MatrixAudit09060510DerivativeReadback.Dim (m : ℕ) := m+2
open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
abbrev MatrixAudit09060510DerivativeReadback.M (m : ℕ) := Matrix (Fin (Dim m)) (Fin (Dim m)) ℂ

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
def MatrixAudit09060510DerivativeReadback.ball59 (m : ℕ) (ε : ℝ) (z : ℂ) : Prop := ‖z‖ ≤ (Dim m:ℝ)^(1/2+ε)

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
def MatrixAudit09060510DerivativeReadback.grid59 (m : ℕ) (C : ℝ) (z : ℂ) : Prop :=
  ∃ a b : ℤ, z.re = (a:ℝ)*(Dim m:ℝ)^(-C) ∧ z.im = (b:ℝ)*(Dim m:ℝ)^(-C)

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.euclid59 {m : ℕ} (w : Fin (Dim m) → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin (Dim m)))‖

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.bandProj59 {m : ℕ} (U : M m) (S : Finset (Fin (Dim m))) : M m := by
  classical
  exact U * Matrix.diagonal (fun i => if i ∈ S then 1 else 0) * Uᴴ

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.band59 (m : ℕ) (a : ℝ) : Finset (Fin (Dim m)) := by
  classical
  exact Finset.univ.filter (fun i => (2:ℝ)^a ≤ (i.val:ℝ) ∧ (i.val:ℝ) < (2:ℝ)^(a+1))

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.q59 {m : ℕ} (lam : Fin (Dim m) → ℝ) : ℝ :=
  ∑ i ∈ (Finset.univ : Finset (Fin (Dim m))).erase 0, 1/|lam i-lam 0|^2

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.grad59 (G : ℝ × ℝ → ℝ) (r : ℕ) (x : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin (r+1)) :=
  WithLp.toLp 2 (fun l => iteratedFDeriv ℝ r G x
    (fun j : Fin r => if j.val < l.val then (1,0) else (0,1)))

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
lemma MatrixAudit09060510DerivativeReadback.grad59_zero (G : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ‖grad59 G 0 x‖ = |G x| := by
  simp [grad59,EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs,iteratedFDeriv_zero_apply]

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
def MatrixAudit09060510DerivativeReadback.good59 (m : ℕ) (ε C : ℝ) (A : ℂ → M m) (e f : Fin (Dim m) → ℂ)
    (lam : ℂ → Fin (Dim m) → ℝ) (U : ℂ → M m) : Prop :=
  euclid59 (m := m) e = 1 ∧ euclid59 (m := m) f = 1 ∧
    (∀ z : ℂ, A z = A 0 + z • Matrix.vecMulVec e (fun i => conj (f i)) +
      conj z • Matrix.vecMulVec f (fun i => conj (e i))) ∧
    (∀ z, (A z).IsHermitian) ∧
    (∀ z, ball59 m ε z → StrictMono (lam z) ∧ (U z)ᴴ * U z = 1 ∧ U z * (U z)ᴴ = 1 ∧
      A z = U z * Matrix.diagonal (fun i => (lam z i : ℂ)) * (U z)ᴴ) ∧
    (∀ z, ball59 m ε z → grid59 m C z →
      (∀ i : Fin (Dim m), (Dim m:ℝ)^ε ≤ (i.val:ℝ) →
        (Dim m:ℝ)^(-ε)*(i.val:ℝ) ≤ |lam z i-lam z 0|) ∧
      (euclid59 (m := m) (bandProj59 (U z) {0} *ᵥ e) ≤ (Dim m:ℝ)^(-1/2+ε) ∧
       euclid59 (m := m) (bandProj59 (U z) {0} *ᵥ f) ≤ (Dim m:ℝ)^(-1/2+ε)) ∧
      (∀ a : ℝ, 0 ≤ a →
        euclid59 (m := m) (bandProj59 (U z) (band59 m a) *ᵥ e) ≤ (2:ℝ)^(a/2)*(Dim m:ℝ)^(-1/2+ε) ∧
        euclid59 (m := m) (bandProj59 (U z) (band59 m a) *ᵥ f) ≤ (2:ℝ)^(a/2)*(Dim m:ℝ)^(-1/2+ε)))

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
def MatrixAudit09060510DerivativeReadback.cutoff59 (m : ℕ) (ε : ℝ) (G : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ G ∧ (∀ x, (Dim m:ℝ)^ε < x.2 → G x = 0) ∧
    ∀ r ≤ 5, ∀ x, ‖grad59 G r x‖ ≤ (Dim m:ℝ)^ε


open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
def MatrixAudit09060510DerivativeReadback.fixedIndexZeroOrder59 (ε : ℝ) : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ,
    ∀ m : ℕ, N ≤ Dim m → ∀ A : ℂ → M m, ∀ e f : Fin (Dim m) → ℂ,
      ∀ lam : ℂ → Fin (Dim m) → ℝ, ∀ U : ℂ → M m,
        good59 m ε C₁ A e f lam U → ∀ G : ℝ × ℝ → ℝ, cutoff59 m ε G →
          ∀ z₀, ball59 m ε z₀ → G (lam z₀ 0,q59 (lam z₀)) ≠ 0 →
            ∀ z, ball59 m ε z₀ → ball59 m ε z →
              ‖grad59 (fun x => lam ⟨x.1,x.2⟩ 0) 0 (z.re,z.im)‖ ≤ B

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.lamEx59 (m : ℕ) (z : ℂ) (i : Fin (Dim m)) : ℝ :=
  Dim m + 4*(Dim m:ℝ)^2*i.val + if i = Fin.last (m+1) then 2*z.re else 0

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.AEx59 (m : ℕ) (z : ℂ) : M m :=
  Matrix.diagonal (fun i => (lamEx59 m z i : ℂ))

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
def MatrixAudit09060510DerivativeReadback.eEx59 (m : ℕ) : Fin (Dim m) → ℂ := Pi.single (Fin.last (m+1)) 1

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
lemma MatrixAudit09060510DerivativeReadback.lamEx59_zero (m : ℕ) (z : ℂ) : lamEx59 m z 0 = (Dim m:ℝ) := by
  have hzne : (0:Fin (Dim m)) ≠ Fin.last (m+1) := by
    intro he
    have hh := congrArg Fin.val he
    simp at hh
  simp [lamEx59,hzne]

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
lemma MatrixAudit09060510DerivativeReadback.good59_family (m : ℕ) (ε C : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hε2 : 2 ≤ (Dim m:ℝ)^ε) :
    good59 m ε C (AEx59 m) (eEx59 m) (eEx59 m) (lamEx59 m) (fun _ => 1) := by
  classical
  let I : Fin (Dim m) := Fin.last (m+1)
  have iz : (0:Fin (Dim m)) ≠ I := by
    intro h
    have hh := congrArg Fin.val h
    simp [I] at hh
  have hn : (1:ℝ) ≤ Dim m := by exact_mod_cast (show 1 ≤ Dim m by dsimp [Dim]; omega)
  have hn0 : (0:ℝ) < Dim m := zero_lt_one.trans_le hn
  have hnsq : (1:ℝ) ≤ (Dim m:ℝ)^2 := by nlinarith only [hn,sq_nonneg ((Dim m:ℝ)-1)]
  have hre (z : ℂ) (hz : ball59 m ε z) : |z.re| ≤ (Dim m:ℝ)^2 := by
    have hpow : (Dim m:ℝ)^(1/2+ε) ≤ (Dim m:ℝ)^2 := by
      rw [← Real.rpow_natCast (Dim m:ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith)
    exact (Complex.abs_re_le_norm z).trans (hz.trans hpow)
  have hunit : euclid59 (m := m) (eEx59 m) = 1 := by
    simp [euclid59,eEx59,PiLp.toLp_single,PiLp.norm_single]
  have hproj (S : Finset (Fin (Dim m))) : bandProj59 (1:M m) S *ᵥ eEx59 m =
      (if I ∈ S then eEx59 m else 0) := by
    by_cases h : I ∈ S
    · rw [ite_eq_left h]
      funext i
      by_cases hi : i = I
      · subst i; simp [bandProj59,eEx59,I,h]
      · simp [bandProj59,eEx59,I,hi,Matrix.mulVec_diagonal,Pi.single_eq_of_ne]
    · rw [ite_eq_right h]
      funext i
      by_cases hi : i = I
      · subst i; simp [bandProj59,eEx59,I,h,Matrix.mulVec_diagonal]
      · simp [bandProj59,eEx59,I,hi,Matrix.mulVec_diagonal,Pi.single_eq_of_ne]
  refine ⟨hunit,hunit,?_,?_,?_,?_⟩
  · intro z
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = I
      · subst i
        apply Complex.ext
        · simp [AEx59,lamEx59,eEx59,I,Matrix.vecMulVec_apply]; ring
        · simp [AEx59,lamEx59,eEx59,I,Matrix.vecMulVec_apply]
      · simp [AEx59,lamEx59,eEx59,I,hi,Matrix.vecMulVec_apply,Pi.single_eq_of_ne]
    · by_cases hi : i = I
      · subst i
        have hji : j ≠ I := Ne.symm hij
        simp [AEx59,eEx59,I,hij,hji,Matrix.vecMulVec_apply,Pi.single_eq_of_ne]
      · simp [AEx59,eEx59,I,hij,hi,Matrix.vecMulVec_apply,Pi.single_eq_of_ne]
  · intro z
    exact Matrix.isHermitian_diagonal_iff.mpr (fun i => by simp [isSelfAdjoint_iff])
  · intro z hz
    refine ⟨?_,by simp,by simp,by simp [AEx59]⟩
    intro i j hlt
    have hlast : i ≠ I := by
      intro hh
      have hh' := congrArg Fin.val hh
      simp [I] at hh'
      have hjlt : j.val < m+2 := j.isLt
      change i.val < j.val at hlt
      omega
    have hspace : (1:ℝ) ≤ (j.val:ℝ)-(i.val:ℝ) := by
      have hnj : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith
    have hs := mul_le_mul_of_nonneg_left hspace (show 0 ≤ 4*(Dim m:ℝ)^2 by positivity)
    have hsq : 0 < (Dim m:ℝ)^2 := by positivity
    change ((Dim m:ℝ)+4*(Dim m:ℝ)^2*i.val + (if i = I then 2*z.re else 0)) <
      (Dim m:ℝ)+4*(Dim m:ℝ)^2*j.val + (if j = I then 2*z.re else 0)
    by_cases hj : j = I
    · rw [ite_eq_right hlast, ite_eq_left hj]
      nlinarith only [neg_le_of_abs_le (hre z hz),hs,hsq]
    · rw [ite_eq_right hlast, ite_eq_right hj]
      nlinarith only [hs,hsq]
  · intro z hz _
    have htarget : bandProj59 (1:M m) {0} *ᵥ eEx59 m = 0 := by
      rw [hproj,ite_eq_right (by simpa using iz.symm)]
    have htarget_le : euclid59 (m := m) (bandProj59 (1:M m) {0} *ᵥ eEx59 m) ≤
        (Dim m:ℝ)^(-1/2+ε) := by simp [htarget,euclid59]; positivity
    refine ⟨?_, ⟨htarget_le,htarget_le⟩,?_⟩
    · intro i hi
      have hi1 : (1:ℝ) ≤ i.val := by linarith only [hi,hε2]
      have hf : (Dim m:ℝ)^(-ε) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn (show -ε ≤ 0 by linarith)
      have hg : (i.val:ℝ) ≤ lamEx59 m z i-lamEx59 m z 0 := by
        rw [lamEx59_zero]
        change (i.val:ℝ) ≤ (Dim m:ℝ)+4*(Dim m:ℝ)^2*i.val +
          (if i = I then 2*z.re else 0) - Dim m
        have hp := mul_nonneg (sub_nonneg.mpr hi1) (sub_nonneg.mpr hnsq)
        by_cases hI : i = I
        · rw [ite_eq_left hI]
          nlinarith only [hi1,hnsq,hp,neg_le_of_abs_le (hre z hz)]
        · rw [ite_eq_right hI]
          nlinarith only [hi1,hnsq,hp]
      have hc : (Dim m:ℝ)^(-ε)*(i.val:ℝ) ≤ i.val := by
        simpa using (mul_le_mul_of_nonneg_right hf (show 0 ≤ (i.val:ℝ) by positivity))
      exact hc.trans (hg.trans (le_abs_self _))
    · intro a _
      rw [hproj]
      by_cases hm : I ∈ band59 m a
      · rw [ite_eq_left hm,hunit]
        have hband := ((Finset.mem_filter.mp hm).2.2)
        change (m+1:ℕ) < (2:ℝ)^(a+1) at hband
        have hfour : (Dim m:ℝ) ≤ 4*(2:ℝ)^a := by
          rw [Real.rpow_add (by norm_num : 0 < (2:ℝ)),Real.rpow_one] at hband
          push_cast at hband ⊢
          linarith only [hband, Nat.cast_nonneg (α := ℝ) m]
        have hroot := Real.rpow_le_rpow hn0.le hfour (by norm_num : 0 ≤ (1/2:ℝ))
        rw [Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) (by positivity : 0 ≤ (2:ℝ)^a),
          ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))] at hroot
        have hsqrt4 : (4:ℝ)^(1/2:ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow,show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq_eq_abs]
          norm_num
        rw [hsqrt4,show a*(1/2)=a/2 by ring] at hroot
        have hl : (2:ℝ)^(a/2) > 0 := by positivity
        have hfin : (1:ℝ) ≤ (2:ℝ)^(a/2)*(Dim m:ℝ)^(-1/2+ε) := by
          rw [show -1/2+ε = -(1/2)+ε by ring,Real.rpow_add hn0,Real.rpow_neg hn0.le]
          calc
            1 ≤ ((2:ℝ)^(a/2)*(Dim m:ℝ)^ε)/(Dim m:ℝ)^(1/2:ℝ) := by
              apply (le_div_iff₀ (Real.rpow_pos_of_pos hn0 _)).2
              rw [one_mul]
              exact hroot.trans (by nlinarith only [mul_le_mul_of_nonneg_left hε2 hl.le])
            _ = _ := by rw [div_eq_mul_inv]; ring
        exact ⟨hfin,hfin⟩
      · rw [ite_eq_right hm]
        constructor <;> simp [euclid59] <;> positivity

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
lemma MatrixAudit09060510DerivativeReadback.qEx59_small (m : ℕ) : q59 (m := m) (lamEx59 m 0) ≤ 1 := by
  classical
  have hn : (1:ℝ) ≤ Dim m := by exact_mod_cast (show 1 ≤ Dim m by dsimp [Dim]; omega)
  have hn0 : (0:ℝ) < Dim m := by linarith
  have htotal : (↑((Finset.univ : Finset (Fin (Dim m))).erase 0).card : ℝ) ≤ Dim m := by
    exact_mod_cast (by simp : ((Finset.univ : Finset (Fin (Dim m))).erase 0).card ≤ Dim m)
  unfold q59
  calc
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin (Dim m))).erase 0, 1/(Dim m:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      have hi1 : (1:ℝ) ≤ i.val := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (fun hh => hi0 (Fin.ext hh)))
      have hla : lamEx59 m 0 i - lamEx59 m 0 0 = 4*(Dim m:ℝ)^2*i.val := by
        rw [lamEx59_zero]
        simp [lamEx59]
      rw [hla,abs_of_nonneg (by positivity)]
      have he : (Dim m:ℝ) ≤ 4*(Dim m:ℝ)^2*(i.val:ℝ) := by
        have hsq : (Dim m:ℝ) ≤ (Dim m:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hn) hn0.le]
        nlinarith only [mul_le_mul_of_nonneg_left hi1 (show 0 ≤ 4*(Dim m:ℝ)^2 by positivity),hsq,hn]
      have he1 : (1:ℝ) ≤ 4*(Dim m:ℝ)^2*(i.val:ℝ) := hn.trans he
      have hnn : 0 ≤ 4*(Dim m:ℝ)^2*(i.val:ℝ) := by positivity
      exact one_div_le_one_div_of_le hn0
        (he.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr he1) hnn]))
    _ = (↑((Finset.univ : Finset (Fin (Dim m))).erase 0).card:ℝ)*(1/(Dim m:ℝ)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (Dim m:ℝ)*(1/(Dim m:ℝ)) := mul_le_mul_of_nonneg_right htotal (by positivity)
    _ = 1 := by field_simp

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.qBump59 : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.GEx59 (x : ℝ × ℝ) : ℝ := qBump59 x.2

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
lemma MatrixAudit09060510DerivativeReadback.cutoffEx59 : ∃ D : ℝ, ∀ (m : ℕ) (ε : ℝ), D ≤ (Dim m:ℝ)^ε → cutoff59 m ε GEx59 := by
  classical
  have hs : ContDiff ℝ ∞ (qBump59 : ℝ → ℝ) := qBump59.contDiff
  obtain ⟨C,hC,hb⟩ := qBump59.hasCompactSupport.exists_bound_iteratedFDeriv hs 5
  let p := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hG : (GEx59 : ℝ × ℝ → ℝ) = (qBump59 : ℝ → ℝ) ∘ p := rfl
  refine ⟨max 2 (6*C),fun m ε hm => ⟨hG.symm ▸ hs.comp p.contDiff, ?_, ?_⟩⟩
  · intro x hx
    have h₂ : (2:ℝ) ≤ (Dim m:ℝ)^ε := (le_max_left (2:ℝ) _).trans hm
    exact qBump59.zero_of_le_dist (by
      rw [Real.dist_eq,sub_zero]; exact h₂.trans (hx.le.trans (le_abs_self _)))
  · intro r hr x
    have hcont : ‖iteratedFDeriv ℝ r GEx59 x‖ ≤ C := by
      rw [hG,p.iteratedFDeriv_comp_right hs x (by simp)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simpa [p] using hb r hr x.2
    have hcomp (l : Fin (r+1)) : ‖(grad59 GEx59 r x) l‖ ≤ C := by
      change ‖iteratedFDeriv ℝ r GEx59 x (fun j : Fin r => if j.val < l.val then (1,0) else (0,1))‖ ≤ C
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      have hprod : (∏ j : Fin r, ‖(if j.val < l.val then (1,0) else (0,1) : ℝ×ℝ)‖) = 1 := by
        apply Finset.prod_eq_one
        intro j _
        split_ifs <;> simp [Prod.norm_def]
      rwa [hprod,mul_one]
    have hsquare : ‖grad59 GEx59 r x‖^2 ≤ (6*C)^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        _ ≤ ∑ _ : Fin (r+1), C^2 := Finset.sum_le_sum (fun l _ => pow_le_pow_left₀ (norm_nonneg _) (hcomp l) _)
        _ ≤ _ := by
          simp [mul_comm]
          have hr' : (r:ℝ) ≤ 5 := by exact_mod_cast hr
          nlinarith only [mul_nonneg (show 0 ≤ 5-(r:ℝ) by linarith) (sq_nonneg C),sq_nonneg C]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsquare).trans
      ((le_max_right _ _).trans hm)

open MatrixAudit09060510DerivativeReadback in
open scoped BigOperators Matrix ComplexConjugate ContDiff in
theorem MatrixAudit09060510DerivativeReadback.refute_fixedIndexZeroOrder59 (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ¬ fixedIndexZeroOrder59 ε := by
  intro h
  obtain ⟨C₁,_,B,_,N,hN⟩ := h
  obtain ⟨D,hD⟩ := cutoffEx59
  let T := max 2 D
  have hT : 0 ≤ T := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left (2:ℝ) D)
  obtain ⟨t,ht⟩ := exists_nat_gt (max B (T^ε⁻¹))
  let m := max N t
  have hm : t ≤ Dim m := by dsimp [Dim,m]; omega
  have hmN : N ≤ Dim m := by dsimp [Dim,m]; omega
  have hTL : T^ε⁻¹ ≤ (Dim m:ℝ) := (le_max_right _ _).trans ht.le |>.trans (by exact_mod_cast hm)
  have hTR := Real.rpow_le_rpow (show 0 ≤ T^ε⁻¹ by positivity) hTL hε.le
  rw [← Real.rpow_mul hT,inv_mul_cancel₀ hε.ne',Real.rpow_one] at hTR
  have hmD : D ≤ (Dim m:ℝ)^ε := (le_max_right _ _).trans hTR
  have hε2 : 2 ≤ (Dim m:ℝ)^ε := (le_max_left _ _).trans hTR
  have hmB : B < (Dim m:ℝ) := (le_max_left _ _).trans_lt ht |>.trans_le (by exact_mod_cast hm)
  have hz : ball59 m ε 0 := by simp [ball59]; positivity
  have hQ0 : 0 ≤ q59 (m := m) (lamEx59 m 0) := by dsimp [q59]; positivity
  have hF : GEx59 (lamEx59 m 0 0,q59 (m := m) (lamEx59 m 0)) = 1 := by
    apply qBump59.one_of_mem_closedBall
    simpa [qBump59,Real.dist_eq,abs_of_nonneg hQ0] using qEx59_small m
  have hbad := hN m hmN (AEx59 m) (eEx59 m) (eEx59 m) (lamEx59 m) (fun _ => 1)
    (good59_family m ε C₁ hε hε1 hε2) GEx59 (hD m ε hmD) 0 hz (by rw [hF]; norm_num) 0 hz hz
  rw [grad59_zero] at hbad
  change |lamEx59 m 0 0| ≤ B at hbad
  rw [lamEx59_zero,abs_of_nonneg (Nat.cast_nonneg _)] at hbad
  exact (not_lt_of_ge hbad) hmB



open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
abbrev TVMomentMatching.Mat (n : ℕ) := Fin n → Fin n → ℂ

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
abbrev TVMomentMatching.Upper (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≤ ij.2}

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
abbrev TVMomentMatching.StrictUpper (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
def TVMomentMatching.re {n : ℕ} (i j : Fin n) (A : Mat n) : ℝ := (A i j).re

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
def TVMomentMatching.im {n : ℕ} (i j : Fin n) (A : Mat n) : ℝ := (A i j).im

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
def TVMomentMatching.offComponent {n : ℕ} (a : StrictUpper n × Bool) (A : Mat n) : ℝ :=
  if a.2 then re a.1.1.1 a.1.1.2 A else im a.1.1.1 a.1.1.2 A

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
def TVMomentMatching.HermitianLaw {n : ℕ} (μ : Measure (Mat n)) : Prop :=
  ∀ᵐ A ∂μ, ∀ i j, A j i = star (A i j)

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
def TVMomentMatching.C0 {n : ℕ} (μ : Measure (Mat n)) : Prop :=
  IsProbabilityMeasure μ ∧ HermitianLaw μ ∧
  iIndepFun (fun a : Upper n => fun A : Mat n => A a.1.1 a.1.2) μ ∧
  (∀ (a : Upper n),
    (∫ A, re a.1.1 a.1.2 A ∂μ) = 0 ∧
    (∫ A, im a.1.1 a.1.2 A ∂μ) = 0 ∧
    (∫ A, ‖A a.1.1 a.1.2‖ ^ 2 ∂μ) = 1) ∧
  (∃ C C' : ℝ, ∀ t : ℝ, C' ≤ t → ∀ i j,
    μ {A : Mat n | t ^ C ≤ ‖A i j‖} ≤ ENNReal.ofReal (Real.exp (-t)))

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
def TVMomentMatching.Wigner {n : ℕ} (μ : Measure (Mat n)) : Prop :=
  IsProbabilityMeasure μ ∧ HermitianLaw μ ∧ iIndepFun offComponent μ ∧
  iIndepFun (fun i : Fin n => re i i) μ ∧
  ∃ ξ ξdiag : Measure ℝ,
    IsProbabilityMeasure ξ ∧ IsProbabilityMeasure ξdiag ∧
    (∫ x, x ∂ξ) = 0 ∧ (∫ x, x ^ 2 ∂ξ) = 1 / 2 ∧
    (∫ x, x ∂ξdiag) = 0 ∧ (∫ x, x ^ 2 ∂ξdiag) = 1 ∧
    (∀ a : StrictUpper n × Bool, μ.map (offComponent a) = ξ) ∧
    (∀ i : Fin n, μ.map (re i i) = ξdiag) ∧
    ∃ C C' : ℝ, ∀ t : ℝ, C' ≤ t →
      ξ {x : ℝ | t ^ C ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
      ξdiag {x : ℝ | t ^ C ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-t))

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
def TVMomentMatching.Symmetric {n : ℕ} (μ : Measure (Mat n)) : Prop :=
  μ.map (fun A => -A) = μ

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
def TVMomentMatching.monomial {n : ℕ} (i j : Fin n) (p q : ℕ) (A : Mat n) : ℝ :=
  re i j A ^ p * im i j A ^ q

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
noncomputable def TVMomentMatching.mixedMoment {n : ℕ} (μ : Measure (Mat n))
    (i j : Fin n) (p q : ℕ) : ℝ :=
  ∫ A, monomial i j p q A ∂μ

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
def TVMomentMatching.Matches {n : ℕ} (μ ν : Measure (Mat n)) (k : ℕ) : Prop :=
  ∀ (i j : Fin n) (p q : ℕ), p + q ≤ k → mixedMoment μ i j p q = mixedMoment ν i j p q

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
theorem TVMomentMatching.measurable_entry {n : ℕ} (i j : Fin n) :
    Measurable (fun A : Mat n => A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
theorem TVMomentMatching.measurable_re {n : ℕ} (i j : Fin n) : Measurable (re i j) :=
  Complex.continuous_re.measurable.comp (measurable_entry i j)

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
theorem TVMomentMatching.measurable_im {n : ℕ} (i j : Fin n) : Measurable (im i j) :=
  Complex.continuous_im.measurable.comp (measurable_entry i j)

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
theorem TVMomentMatching.measurable_monomial {n : ℕ} (i j : Fin n) (p q : ℕ) :
    Measurable (monomial i j p q) :=
  ((measurable_re i j).pow_const p).mul ((measurable_im i j).pow_const q)

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
lemma TVMomentMatching.integrable_power_of_exp_tail {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Y : α → ℝ} (hY : Measurable Y) (hYpos : ∀ x, 0 ≤ Y x) {T a : ℝ} (ha : 0 < a)
    (hTail : ∀ t > 0, μ {x | t ≤ Y x} ≤ ENNReal.ofReal (Real.exp T * Real.exp (-t))) :
    Integrable (fun x => Y x ^ a) μ := by
  have ha' : -1 < a - 1 := by linarith
  have hPos : ∀ᵐ x ∂μ, 0 ≤ Y x ^ a :=
    Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (hYpos x) a)
  have hMeas := (Real.continuous_rpow_const ha.le).measurable.comp hY
  apply (lintegral_ofReal_ne_top_iff_integrable hMeas.aestronglyMeasurable hPos).mp
  change (∫⁻ x, ENNReal.ofReal (Y x ^ a) ∂μ) ≠ ∞
  have hInner (y : ℝ) : (∫ t in 0..y, a * t ^ (a - 1)) = y ^ a := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl ha'),
      sub_add_cancel, Real.zero_rpow ha.ne', sub_zero, mul_div_cancel₀ _ ha.ne']
  have hWeight (t : ℝ) (ht : 0 < t) : 0 ≤ a * t ^ (a - 1) :=
    mul_nonneg ha.le (Real.rpow_nonneg ht.le _)
  have hWeightAE : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ a * t ^ (a - 1) :=
    (ae_restrict_mem measurableSet_Ioi).mono hWeight
  have hLayer := lintegral_comp_eq_lintegral_meas_le_mul μ
    (Filter.Eventually.of_forall hYpos) hY.aemeasurable
    (fun t _ => (intervalIntegral.intervalIntegrable_rpow' ha').const_mul a) hWeightAE
  simp only [hInner] at hLayer
  rw [hLayer]
  let dom : ℝ → ℝ := fun t => (Real.exp T * Real.exp (-t)) * (a * t ^ (a - 1))
  have hDomBase : Integrable (fun t : ℝ => t ^ (a - 1) * Real.exp (-t))
      (volume.restrict (Set.Ioi 0)) := by
    simpa only [IntegrableOn, Real.rpow_one] using integrableOn_rpow_mul_exp_neg_rpow ha'
      (show (0 : ℝ) < 1 by norm_num)
  have hDom : Integrable dom (volume.restrict (Set.Ioi 0)) := by
    dsimp [dom]
    convert hDomBase.const_mul (Real.exp T * a) using 1
    funext t
    ring
  have hDomNN : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ dom t :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun t ht =>
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (hWeight t ht))
  have hFin := (lintegral_ofReal_ne_top_iff_integrable hDom.aestronglyMeasurable hDomNN).2 hDom
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.2 hFin)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  change μ {x | t ≤ Y x} * ENNReal.ofReal (a * t ^ (a - 1)) ≤ ENNReal.ofReal (dom t)
  rw [show ENNReal.ofReal (dom t) =
      ENNReal.ofReal (Real.exp T * Real.exp (-t)) * ENNReal.ofReal (a * t ^ (a - 1)) from
    ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hTail t ht) zero_le

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
theorem TVMomentMatching.integrable_entry_norm_power_of_C0 {n : ℕ} {μ : Measure (Mat n)} (h : C0 μ)
    (i j : Fin n) (k : ℕ) : Integrable (fun A : Mat n => ‖A i j‖ ^ k) μ := by
  let _ : IsProbabilityMeasure μ := h.1
  by_cases hk : k = 0
  · subst k
    simpa only [pow_zero] using integrable_const (μ := μ) (1 : ℝ)
  obtain ⟨C, C', hTail⟩ := h.2.2.2.2
  let d := max C 1
  let T := max C' 1
  have hd : 0 < d := zero_lt_one.trans_le (le_max_right _ _)
  let Y := fun A : Mat n => ‖A i j‖ ^ d⁻¹
  have hY : Measurable Y :=
    (Real.continuous_rpow_const (inv_pos.mpr hd).le).measurable.comp (measurable_entry i j).norm
  have hYpos (A : Mat n) : 0 ≤ Y A := Real.rpow_nonneg (norm_nonneg _) _
  have hYpow (A : Mat n) : Y A ^ d = ‖A i j‖ :=
    Real.rpow_inv_rpow (norm_nonneg _) hd.ne'
  have hYtail (t : ℝ) (ht : 0 < t) :
      μ {A | t ≤ Y A} ≤ ENNReal.ofReal (Real.exp T * Real.exp (-t)) := by
    rw [← Real.exp_add]
    by_cases hT : T ≤ t
    · have he : μ {A | t ≤ Y A} ≤ μ {A : Mat n | t ^ C ≤ ‖A i j‖} := by
        apply measure_mono
        intro A hA
        have hA' := Real.rpow_le_rpow ht.le hA hd.le
        rw [hYpow A] at hA'
        have ht1 : 1 ≤ t := (le_max_right _ _).trans hT
        exact (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left _ _)).trans hA'
      exact he.trans ((hTail t ((le_max_left _ _).trans hT) i j).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_monotone (by
          have hTnn : 0 ≤ T := zero_le_one.trans (le_max_right _ _)
          linarith))))
    · calc
        μ {A | t ≤ Y A} ≤ 1 := by
          have hMass : μ {A | t ≤ Y A} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
          simpa using hMass
        _ ≤ ENNReal.ofReal (Real.exp (T + -t)) := by
          rw [← ENNReal.ofReal_one, ← Real.exp_zero]
          exact ENNReal.ofReal_le_ofReal (Real.exp_monotone (by linarith))
  have ha : 0 < d * (k : ℝ) := mul_pos hd (by exact_mod_cast Nat.pos_of_ne_zero hk)
  have hInt := integrable_power_of_exp_tail hY hYpos ha hYtail
  have heq : (fun A : Mat n => Y A ^ (d * (k : ℝ))) = (fun A => ‖A i j‖ ^ k) := by
    funext A
    rw [Real.rpow_mul_natCast (hYpos A), hYpow A]
  exact heq ▸ hInt

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
theorem TVMomentMatching.integrable_monomial_of_C0 {n : ℕ} {μ : Measure (Mat n)} (h : C0 μ)
    (i j : Fin n) (p q : ℕ) : Integrable (monomial i j p q) μ := by
  apply (integrable_entry_norm_power_of_C0 h i j (p + q)).mono'
    (measurable_monomial i j p q).aestronglyMeasurable
  filter_upwards with A
  rw [Real.norm_eq_abs, monomial, abs_mul, abs_pow, abs_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _)
    (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _)
    (pow_nonneg (abs_nonneg _) _) (pow_nonneg (norm_nonneg _) _)

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
lemma TVMomentMatching.lower_re {n : ℕ} {μ : Measure (Mat n)} (h : HermitianLaw μ)
    (i j : Fin n) : ∀ᵐ A ∂μ, re j i A = re i j A := by
  filter_upwards [h] with A hA
  simp [re, hA i j]

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
lemma TVMomentMatching.lower_im {n : ℕ} {μ : Measure (Mat n)} (h : HermitianLaw μ)
    (i j : Fin n) : ∀ᵐ A ∂μ, im j i A = -(im i j A) := by
  filter_upwards [h] with A hA
  simp [im, hA i j]

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
lemma TVMomentMatching.diag_im {n : ℕ} {μ : Measure (Mat n)} (h : HermitianLaw μ)
    (i : Fin n) : ∀ᵐ A ∂μ, im i i A = 0 := by
  filter_upwards [lower_im h i i] with A hA
  linarith

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
lemma TVMomentMatching.mixed_eq {n : ℕ} {μ : Measure (Mat n)} (h : HermitianLaw μ)
    (i j : Fin n) (p q : ℕ) :
    mixedMoment μ j i p q = ∫ A, re i j A ^ p * (-(im i j A)) ^ q ∂μ := by
  apply integral_congr_ae
  filter_upwards [lower_re h i j, lower_im h i j] with A hre him
  simp only [monomial, hre, him]

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
lemma TVMomentMatching.means {n : ℕ} {μ : Measure (Mat n)} (h : C0 μ)
    (i j : Fin n) : mixedMoment μ i j 1 0 = 0 ∧ mixedMoment μ i j 0 1 = 0 := by
  by_cases hij : i ≤ j
  · have hm := h.2.2.2.1 ⟨(i,j), hij⟩
    simpa [mixedMoment, monomial] using And.intro hm.1 hm.2.1
  · have hm := h.2.2.2.1 ⟨(j,i), (lt_of_not_ge hij).le⟩
    constructor
    · rw [mixed_eq h.2.1 j i 1 0]
      simpa using hm.1
    · rw [mixed_eq h.2.1 j i 0 1]
      have hUpper : (∫ A, im j i A ∂μ) = 0 := hm.2.1
      simp only [pow_zero, pow_one, one_mul]
      change (∫ A, (-(im j i)) A ∂μ) = 0
      rw [integral_neg', hUpper, neg_zero]

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
lemma TVMomentMatching.first {n : ℕ} {μ ν : Measure (Mat n)} (hμ : C0 μ) (hν : C0 ν) :
    Matches μ ν 1 := by
  intro i j p q hpq
  have hCases : (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by omega
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hCases
  · let _ : IsProbabilityMeasure μ := hμ.1
    let _ : IsProbabilityMeasure ν := hν.1
    simp [mixedMoment, monomial]
  · exact (means hμ i j).1.trans (means hν i j).1.symm
  · exact (means hμ i j).2.trans (means hν i j).2.symm

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
lemma TVMomentMatching.map_second {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ν : Measure ℝ} {f : α → ℝ} (hf : Measurable f) (hmap : μ.map f = ν) :
    (∫ x, f x ^ 2 ∂μ) = ∫ y, y ^ 2 ∂ν := by
  rw [← hmap]
  exact (integral_map hf.aemeasurable
    ((measurable_id.pow_const 2).aestronglyMeasurable)).symm

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
lemma TVMomentMatching.upper_second {n : ℕ} {μ : Measure (Mat n)} (h : Wigner μ)
    {i j : Fin n} (hij : i < j) :
    mixedMoment μ i j 2 0 = 1 / 2 ∧ mixedMoment μ i j 0 2 = 1 / 2 ∧
      mixedMoment μ i j 1 1 = 0 := by
  obtain ⟨_, _, hIndep, _, ξ, _, _, _, hMean, h2, _, _, hLaw, _, _⟩ := h
  let a : StrictUpper n := ⟨(i, j), hij⟩
  have hre : μ.map (re i j) = ξ := hLaw (a, true)
  have him : μ.map (im i j) = ξ := hLaw (a, false)
  have hRe := (map_second (measurable_re i j) hre).trans h2
  have hIm := (map_second (measurable_im i j) him).trans h2
  refine ⟨by simpa [mixedMoment, monomial] using hRe,
    by simpa [mixedMoment, monomial] using hIm, ?_⟩
  have hd : (a, true) ≠ (a, false) := by simp
  have hInd : IndepFun (re i j) (im i j) μ := hIndep.indepFun hd
  have hr0 : (∫ A, re i j A ∂μ) = 0 := by
    rw [← hMean, ← hre]
    exact (integral_map (measurable_re i j).aemeasurable
      measurable_id.aestronglyMeasurable).symm
  simpa [mixedMoment, monomial, hr0] using
    hInd.integral_fun_mul_eq_mul_integral (measurable_re i j).aestronglyMeasurable
      (measurable_im i j).aestronglyMeasurable

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
lemma TVMomentMatching.second_values {n : ℕ} {μ : Measure (Mat n)} (h : Wigner μ)
    (i j : Fin n) :
    mixedMoment μ i j 2 0 = (if i = j then 1 else 1 / 2) ∧
      mixedMoment μ i j 0 2 = (if i = j then 0 else 1 / 2) ∧
      mixedMoment μ i j 1 1 = 0 := by
  obtain hij | rfl | hji := lt_trichotomy i j
  · simpa [hij.ne] using upper_second h hij
  · obtain ⟨_, hHermitian, _, _, _, ξdiag, _, _, _, _, _, h2, _, hLaw, _⟩ := h
    have hRe := (map_second (measurable_re i i) (hLaw i)).trans h2
    simp only [eq_self, ite_true]
    refine ⟨by simpa [mixedMoment, monomial] using hRe, ?_, ?_⟩
    · rw [mixedMoment]
      calc
        _ = ∫ _A, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [diag_im hHermitian i] with A hA
          simp [monomial, hA]
        _ = 0 := by simp
    · rw [mixedMoment]
      calc
        _ = ∫ _A, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [diag_im hHermitian i] with A hA
          simp [monomial, hA]
        _ = 0 := by simp
  · obtain ⟨hRe, hIm, hCross⟩ := upper_second h hji
    have hHermitian := h.2.1
    simp only [hji.ne', ite_false]
    constructor
    · rw [mixed_eq hHermitian j i 2 0]
      simpa [mixedMoment, monomial] using hRe
    constructor
    · rw [mixed_eq hHermitian j i 0 2]
      simpa [mixedMoment, monomial, neg_sq] using hIm
    · rw [mixed_eq hHermitian j i 1 1]
      have heq (A : Mat n) : re j i A ^ 1 * (-(im j i A)) ^ 1 =
          -(monomial j i 1 1 A) := by simp [monomial]
      simp only [heq, integral_neg]
      change -mixedMoment μ j i 1 1 = 0
      rw [hCross, neg_zero]

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
lemma TVMomentMatching.second {n : ℕ} {μ ν : Measure (Mat n)} (hμ : C0 μ) (hν : C0 ν)
    (hWμ : Wigner μ) (hWν : Wigner ν) : Matches μ ν 2 := by
  intro i j p q hpq
  by_cases h : p + q ≤ 1
  · exact first hμ hν i j p q h
  · have hCases : (p = 2 ∧ q = 0) ∨ (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) := by omega
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hCases
    · exact (second_values hWμ i j).1.trans (second_values hWν i j).1.symm
    · exact (second_values hWμ i j).2.1.trans (second_values hWν i j).2.1.symm
    · exact (second_values hWμ i j).2.2.trans (second_values hWν i j).2.2.symm

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
theorem TVMomentMatching.measurable_neg_matrix (n : ℕ) : Measurable (fun A : Mat n => -A) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (measurable_entry i j).neg

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
theorem TVMomentMatching.symmetric_cubic_zero {n : ℕ} {μ : Measure (Mat n)} (hSym : Symmetric μ)
    (i j : Fin n) {p q : ℕ} (hpq : p + q = 3) : mixedMoment μ i j p q = 0 := by
  have hOdd (A : Mat n) : monomial i j p q (-A) = -(monomial i j p q A) := by
    have hCases : (p = 3 ∧ q = 0) ∨ (p = 2 ∧ q = 1) ∨
        (p = 1 ∧ q = 2) ∨ (p = 0 ∧ q = 3) := by omega
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hCases <;>
      simp only [monomial, re, im, Pi.neg_apply, Complex.neg_re, Complex.neg_im] <;> ring
  have hEq : mixedMoment μ i j p q = -mixedMoment μ i j p q := by
    unfold mixedMoment
    conv_lhs => rw [← hSym]
    rw [integral_map (measurable_neg_matrix n).aemeasurable
      (measurable_monomial i j p q).aestronglyMeasurable]
    simp only [hOdd, integral_neg]
  linarith


open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
def TVMomentMatching.statement : Prop :=
  ∀ (n : ℕ) (μ ν : Measure (Mat n)), C0 μ → C0 ν →
    Matches μ ν 1 ∧ (Wigner μ → Wigner ν →
      Matches μ ν 2 ∧ (Symmetric μ → Symmetric ν → Matches μ ν 3))

open TVMomentMatching in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
theorem TVMomentMatching.proved : statement := by
  intro n μ ν hμ hν
  refine ⟨first hμ hν, ?_⟩
  intro hWμ hWν
  have hs := second hμ hν hWμ hWν
  refine ⟨hs, ?_⟩
  intro hSμ hSν i j p q hpq
  by_cases h : p + q ≤ 2
  · exact hs i j p q h
  · have he : p + q = 3 := by omega
    exact (symmetric_cubic_zero hSμ i j he).trans (symmetric_cubic_zero hSν i j he).symm




open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
noncomputable def TVMatchingConvolution.G : Measure ℝ := gaussianReal 0 1

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
def TVMatchingConvolution.UnitCentered (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable (fun x : ℝ => x) μ ∧
    Integrable (fun x : ℝ => x ^ 2) μ ∧
    TVTruncatedMoments.moment μ 1 = 0 ∧ TVTruncatedMoments.moment μ 2 = 1

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
def TVMatchingConvolution.AtLeastThree (μ : Measure ℝ) : Prop :=
  ∀ r s : ℝ, ¬ (∀ᵐ x ∂μ, x = r ∨ x = s)

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
noncomputable def TVMatchingConvolution.combination (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  a * z.1 + b * z.2

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
noncomputable def TVMatchingConvolution.smoothed (μ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  (μ.prod G).map (combination (Real.sqrt (1 - t)) (Real.sqrt t))

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
def TVMatchingConvolution.MatchesFour (μ ν : Measure ℝ) : Prop :=
  ∀ k : ℕ, k ≤ 4 → Integrable (fun x : ℝ => x ^ k) μ ∧
    Integrable (fun x : ℝ => x ^ k) ν ∧
      TVTruncatedMoments.moment μ k = TVTruncatedMoments.moment ν k

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
def TVMatchingConvolution.CanMatch (μ : Measure ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ ν : Measure ℝ,
    UnitCentered ν ∧ UnitCentered G ∧ IndepFun Prod.fst Prod.snd (ν.prod G) ∧
      MatchesFour μ (smoothed ν t)

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.unit_centered {μ : Measure ℝ} {a b : ℝ} (h : HasMoments μ a b) :
    UnitCentered μ := by
  obtain ⟨hP, h4, h1, h2, _, _⟩ := h
  let _ : IsProbabilityMeasure μ := hP
  refine ⟨hP, ?_, TVTruncatedMoments.lower_integrable h4 (by decide), h1, h2⟩
  simpa using TVTruncatedMoments.lower_integrable h4 (k := 1) (by decide)

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
noncomputable def TVMatchingConvolution.expSquare (x : ℝ) : ℝ := Real.exp (x ^ 2 / 2)

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.expSquare_diff (x : ℝ) :
    HasDerivAt expSquare (x * expSquare x) x := by
  have hg : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
    have hm : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hd := hm.div_const (2 : ℝ)
    have he : 2 * x / 2 = x := by ring
    rw [he] at hd
    exact hd
  have h := hg.exp
  change HasDerivAt expSquare (expSquare x * x) x at h
  rwa [mul_comm] at h

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.dExp (p dp : ℝ → ℝ) (hp : ∀ x, HasDerivAt p (dp x) x) :
    deriv (fun x => p x * expSquare x) = fun x => (dp x + x * p x) * expSquare x := by
  funext x
  change deriv (p * expSquare) x = _
  rw [((hp x).mul (expSquare_diff x)).deriv]
  ring

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.expSquare_derivs :
    deriv expSquare = (fun x => x * expSquare x) ∧
    deriv (fun x => x * expSquare x) = (fun x => (x ^ 2 + 1) * expSquare x) ∧
    deriv (fun x => (x ^ 2 + 1) * expSquare x) = (fun x => (x ^ 3 + 3 * x) * expSquare x) ∧
    deriv (fun x => (x ^ 3 + 3 * x) * expSquare x) =
      (fun x => (x ^ 4 + 6 * x ^ 2 + 3) * expSquare x) := by
  refine ⟨funext (fun x => (expSquare_diff x).deriv), ?_, ?_, ?_⟩
  · rw [dExp (fun x => x) (fun _ => 1) (fun x => hasDerivAt_id x)]
    funext x
    ring
  · have h (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).add_const 1
    rw [dExp _ _ h]
    funext x
    ring
  · have h (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 3 + 3 * y) (3 * x ^ 2 + 3) x := by
      have hp : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      have hm : HasDerivAt (fun y : ℝ => 3 * y) 3 x := by
        simpa using (hasDerivAt_id x).const_mul 3
      exact hp.add hm
    rw [dExp _ _ h]
    funext x
    ring

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.moment_G (k : ℕ) :
    TVTruncatedMoments.moment G k = iteratedDeriv k expSquare 0 := by
  have he : mgf (fun x : ℝ => x) G = expSquare := by
    unfold G
    rw [mgf_fun_id_gaussianReal]
    simp
    rfl
  rw [← he]
  exact (iteratedDeriv_mgf_zero (by simp [G]) k).symm

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.moments_G : HasMoments G 0 3 := by
  let _ : IsProbabilityMeasure G := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  have hLp : MemLp (fun x : ℝ => x) (4 : ℕ) G := memLp_id_gaussianReal' _ (by simp)
  have hNorm : Integrable (fun x : ℝ => ‖x‖ ^ 4) G := hLp.integrable_norm_pow'
  have hInt : Integrable (fun x : ℝ => x ^ 4) G := by
    apply hNorm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs]
  obtain ⟨h1, h2, h3, h4⟩ := expSquare_derivs
  have d2 : iteratedDeriv (1 + 1) expSquare = fun x => (x ^ 2 + 1) * expSquare x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]
  have d3 : iteratedDeriv ((1 + 1) + 1) expSquare = fun x => (x ^ 3 + 3 * x) * expSquare x := by
    rw [iteratedDeriv_succ, d2, h3]
  have d4 : iteratedDeriv (((1 + 1) + 1) + 1) expSquare =
      fun x => (x ^ 4 + 6 * x ^ 2 + 3) * expSquare x := by
    rw [iteratedDeriv_succ, d3, h4]
  refine ⟨inferInstance, hInt, ?_, ?_, ?_, ?_⟩
  · rw [moment_G, iteratedDeriv_one, h1]
    simp
  · rw [moment_G, d2]
    simp [expSquare]
  · rw [moment_G, d3]
    simp
  · rw [moment_G, d4]
    simp [expSquare]

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.moment_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    TVTruncatedMoments.moment μ 0 = 1 := by
  simp [TVTruncatedMoments.moment]

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.moment_sum {ν : Measure ℝ} {a b : ℝ} (hν : HasMoments ν a b)
    (v w : ℝ) (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun x : ℝ => x ^ k) ((ν.prod G).map (combination v w)) ∧
    TVTruncatedMoments.moment ((ν.prod G).map (combination v w)) k =
      ∑ i ∈ Finset.range (k + 1),
        (v ^ i * w ^ (k - i) * (k.choose i : ℝ)) *
          (TVTruncatedMoments.moment ν i * TVTruncatedMoments.moment G (k - i)) := by
  let _ : IsProbabilityMeasure ν := hν.1
  let _ : IsProbabilityMeasure G := moments_G.1
  have hm : Measurable (combination v w) := by unfold combination; fun_prop
  let term (i : ℕ) (z : ℝ × ℝ) : ℝ :=
    (v ^ i * w ^ (k - i) * (k.choose i : ℝ)) * (z.1 ^ i * z.2 ^ (k - i))
  have hEach (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      Integrable (term i) (ν.prod G) := by
    have hi' := Finset.mem_range.mp hi
    exact ((TVTruncatedMoments.lower_integrable hν.2.1 (k := i) (by omega)).mul_prod
      (TVTruncatedMoments.lower_integrable moments_G.2.1 (k := k - i) (by omega))).const_mul _
  have hEq : (fun z : ℝ × ℝ => combination v w z ^ k) =
      (fun z => ∑ i ∈ Finset.range (k + 1), term i z) := by
    funext z
    rw [combination, add_pow]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [term]
    rw [mul_pow, mul_pow]
    ring
  have hPower : Integrable (fun z : ℝ × ℝ => combination v w z ^ k) (ν.prod G) := by
    rw [hEq]
    exact integrable_finsetSum _ hEach
  have hMeas : Measurable (fun x : ℝ => x ^ k) := by fun_prop
  refine ⟨(integrable_map_measure hMeas.aestronglyMeasurable hm.aemeasurable).2 hPower, ?_⟩
  unfold TVTruncatedMoments.moment
  rw [integral_map hm.aemeasurable hMeas.aestronglyMeasurable]
  have he0 := integral_finsetSum (Finset.range (k + 1)) hEach
  have he1 := congrArg (fun f : ℝ × ℝ → ℝ => ∫ z, f z ∂(ν.prod G)) hEq
  rw [he1, he0]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [term]
  rw [integral_const_mul, integral_prod_mul (fun x : ℝ => x ^ i) (fun y : ℝ => y ^ (k - i))]

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.combination_moments {ν : Measure ℝ} {a b : ℝ} (hν : HasMoments ν a b)
    (v w : ℝ) :
    let σ := (ν.prod G).map (combination v w)
    TVTruncatedMoments.moment σ 0 = 1 ∧ TVTruncatedMoments.moment σ 1 = 0 ∧
      TVTruncatedMoments.moment σ 2 = v ^ 2 + w ^ 2 ∧
      TVTruncatedMoments.moment σ 3 = v ^ 3 * a ∧
      TVTruncatedMoments.moment σ 4 = v ^ 4 * b + 6 * v ^ 2 * w ^ 2 + 3 * w ^ 4 := by
  let _ : IsProbabilityMeasure ν := hν.1
  let _ : IsProbabilityMeasure G := moments_G.1
  have h0 := moment_zero (μ := ν)
  have h0G := moment_zero (μ := G)
  have hMom := hν
  obtain ⟨_, _, h1, h2, h3, h4⟩ := hν
  obtain ⟨_, _, h1G, h2G, h3G, h4G⟩ := moments_G
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [(moment_sum hMom v w _ (by decide)).2]
    norm_num [Finset.sum_range_succ, h0, h0G, h1, h2, h3, h4, h1G, h2G, h3G, h4G,
      show Nat.choose 4 2 = 6 from rfl]
  all_goals ring

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
noncomputable def TVMatchingConvolution.thirdTarget (a t : ℝ) : ℝ := a / Real.sqrt (1 - t) ^ 3

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
noncomputable def TVMatchingConvolution.fourthTarget (b t : ℝ) : ℝ :=
  (b - (6 * (1 - t) * t + 3 * t ^ 2)) / (1 - t) ^ 2

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.strict_targets {a b : ℝ} (h : 0 < b - a ^ 2 - 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 0 < fourthTarget b t - thirdTarget a t ^ 2 - 1 := by
  let F := fun t : ℝ => fourthTarget b t - thirdTarget a t ^ 2 - 1
  have hThird : ContinuousAt (thirdTarget a) 0 := by
    unfold thirdTarget
    have hDen : Continuous (fun t : ℝ => Real.sqrt (1 - t) ^ 3) :=
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).pow 3
    refine continuousAt_const.div hDen.continuousAt ?_
    change Real.sqrt (1 - (0 : ℝ)) ^ 3 ≠ 0
    exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hFourth : ContinuousAt (fourthTarget b) 0 := by
    unfold fourthTarget
    have hNum : Continuous (fun t : ℝ => b - (6 * (1 - t) * t + 3 * t ^ 2)) := by fun_prop
    have hDen : Continuous (fun t : ℝ => (1 - t) ^ 2) := by fun_prop
    refine hNum.continuousAt.div hDen.continuousAt ?_
    norm_num
  have hCont : ContinuousAt F 0 := (hFourth.sub (hThird.pow 2)).sub continuousAt_const
  have hF : 0 < F 0 := by simpa [F, fourthTarget, thirdTarget] using h
  have hNear : ∀ᶠ t in nhds (0 : ℝ), 0 < F t := hCont (lt_mem_nhds hF)
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.mp hNear
  let t := min (ε / 2) (1 / 2)
  have hpos : 0 < t := lt_min (by positivity) (by norm_num)
  have hlt : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hd : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact (min_le_left _ _).trans_lt (by linarith)
  exact ⟨t, hpos, hlt, hεb hd⟩

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.moment_targets {a b t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let v := Real.sqrt (1 - t)
    let w := Real.sqrt t
    v ^ 2 + w ^ 2 = 1 ∧ v ^ 3 * thirdTarget a t = a ∧
      v ^ 4 * fourthTarget b t + 6 * v ^ 2 * w ^ 2 + 3 * w ^ 4 = b := by
  dsimp
  have hV := Real.sq_sqrt (sub_nonneg.mpr ht'.le)
  have hW := Real.sq_sqrt ht.le
  have hVpos := Real.sqrt_pos.mpr (sub_pos.mpr ht')
  refine ⟨by rw [hV, hW]; ring, ?_, ?_⟩
  · unfold thirdTarget
    exact mul_div_cancel₀ _ (pow_ne_zero _ hVpos.ne')
  · unfold fourthTarget
    have hV4 : Real.sqrt (1 - t) ^ 4 = (1 - t) ^ 2 := calc
      _ = ((Real.sqrt (1 - t)) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hV]
    have hW4 : Real.sqrt t ^ 4 = t ^ 2 := calc
      _ = ((Real.sqrt t) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hW]
    rw [hV4, hW4, hV, hW]
    field_simp [sub_ne_zero.mpr ht'.ne']
    ring


open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
def TVMatchingConvolution.statement : Prop :=
  ∀ μ : Measure ℝ, UnitCentered μ → AtLeastThree μ →
    Integrable (fun x : ℝ => x ^ 4) μ → CanMatch μ

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
theorem TVMatchingConvolution.proved : statement := by
  intro μ hUnit hSupp h4
  obtain ⟨hP, _, _, hm1, hm2⟩ := hUnit
  let _ : IsProbabilityMeasure μ := hP
  let a := TVTruncatedMoments.moment μ 3
  let b := TVTruncatedMoments.moment μ 4
  have hm : HasMoments μ a b := ⟨hP, h4, hm1, hm2, rfl, rfl⟩
  have h28 := TVTruncatedMoments.proved
  obtain ⟨hn, he⟩ := h28.1 μ a b hm
  have hs : 0 < b - a ^ 2 - 1 := by
    apply lt_of_le_of_ne hn
    intro hZero
    obtain ⟨r, s, _, hrs, _, _⟩ := he.mp hZero.symm
    exact hSupp r s hrs
  obtain ⟨t, ht, ht', hTargets⟩ := strict_targets hs
  obtain ⟨ν, hν⟩ := h28.2 (thirdTarget a t) (fourthTarget b t) hTargets.le
  let _ : IsProbabilityMeasure ν := hν.1
  let _ : IsProbabilityMeasure G := moments_G.1
  have hInd : IndepFun Prod.fst Prod.snd (ν.prod G) :=
    indepFun_prod (measurable_id : Measurable (fun x : ℝ => x)) measurable_id
  refine ⟨t, ht, ht', ν, unit_centered hν, unit_centered moments_G, hInd, ?_⟩
  intro k hk
  have hkm := (moment_sum hν (Real.sqrt (1 - t)) (Real.sqrt t) k hk).1
  refine ⟨TVTruncatedMoments.lower_integrable h4 hk, hkm, ?_⟩
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ :=
    combination_moments hν (Real.sqrt (1 - t)) (Real.sqrt t)
  obtain ⟨hg2, hg3, hg4⟩ := moment_targets (a := a) (b := b) ht ht'
  change TVTruncatedMoments.moment μ k =
    TVTruncatedMoments.moment ((ν.prod G).map (combination (Real.sqrt (1 - t)) (Real.sqrt t))) k
  have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  obtain rfl | rfl | rfl | rfl | rfl := hkCases
  · exact moment_zero.trans hc0.symm
  · exact hm1.trans hc1.symm
  · exact hm2.trans (hc2.trans hg2).symm
  · exact (hc3.trans hg3).symm
  · exact (hc4.trans hg4).symm

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
noncomputable def TVMatchingConvolution.U : Measure ℝ := volume.restrict (Set.Ioo 0 1)

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
theorem TVMatchingConvolution.uniform_probability : IsProbabilityMeasure U := by
  constructor
  simp [U, Real.volume_Ioo]

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
noncomputable def TVMatchingConvolution.rootSample (u : ℝ) : ℝ := (u ^ (1 / 4 : ℝ))⁻¹

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
noncomputable def TVMatchingConvolution.heavySample (u : ℝ) : ℝ :=
  (3 * rootSample u - 4) / Real.sqrt 2

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
noncomputable def TVMatchingConvolution.heavyLaw : Measure ℝ := U.map heavySample

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
theorem TVMatchingConvolution.root_measurable : Measurable rootSample :=
  (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).measurable.inv

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
theorem TVMatchingConvolution.heavy_measurable : Measurable heavySample :=
  ((measurable_const.mul root_measurable).sub measurable_const).div_const _

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.uniform_range : ∀ᵐ u ∂U, u ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.root_power {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    rootSample u ^ k = u ^ ((-(1 : ℝ) / 4) * (k : ℝ)) := by
  rw [rootSample, show -(1 : ℝ) / 4 = -(1 / 4) by ring, Real.rpow_mul_natCast hu,
    Real.rpow_neg hu]

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.uniform_power {s : ℝ} (hs : -1 < s) :
    Integrable (fun u : ℝ => u ^ s) U ∧ (∫ u, u ^ s ∂U) = 1 / (s + 1) := by
  constructor
  · exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 hs
  · unfold U
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hs), Real.one_rpow, Real.zero_rpow (by linarith : s + 1 ≠ 0),
      sub_zero]

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.uniform_root (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun u : ℝ => rootSample u ^ k) U ∧
      (∫ u, rootSample u ^ k ∂U) = 1 / (-(1 : ℝ) / 4 * (k : ℝ) + 1) := by
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  obtain ⟨hint, hval⟩ := uniform_power (s := -(1 : ℝ) / 4 * (k : ℝ)) (by linarith)
  have hEq : (fun u : ℝ => rootSample u ^ k) =ᵐ[U] (fun u => u ^ (-(1 : ℝ) / 4 * (k : ℝ))) :=
    uniform_range.mono (fun _ hu => root_power hu.1.le k)
  exact ⟨hint.congr hEq.symm, (integral_congr_ae hEq).trans hval⟩

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.heavy_centered : UnitCentered heavyLaw := by
  let _ : IsProbabilityMeasure U := uniform_probability
  have hP : IsProbabilityMeasure heavyLaw := by
    constructor
    rw [heavyLaw, Measure.map_apply heavy_measurable MeasurableSet.univ]
    simp
  obtain ⟨hRoot1, hMean1⟩ := uniform_root 1 (by decide)
  obtain ⟨hRoot2, hMean2⟩ := uniform_root 2 (by decide)
  simp only [pow_one] at hRoot1 hMean1
  have hMean1' : (∫ u, rootSample u ∂U) = 4 / 3 := by
    convert hMean1 using 1
    norm_num
  have hMean2' : (∫ u, rootSample u ^ 2 ∂U) = 2 := by
    convert hMean2 using 1
    norm_num
  have hA : heavySample = fun u => (1 / Real.sqrt 2) * (3 * rootSample u + (-4)) := by
    funext u
    rw [heavySample, div_eq_mul_inv, one_div]
    ring
  have hB : (fun u => heavySample u ^ 2) = fun u =>
      (9 / 2) * rootSample u ^ 2 + (-12) * rootSample u + 8 := by
    funext u
    rw [heavySample, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hL1 : Integrable heavySample U := by
    rw [hA]
    exact ((hRoot1.const_mul 3).add (integrable_const (-4))).const_mul _
  have hL2 : Integrable (fun u => heavySample u ^ 2) U := by
    rw [hB]
    exact ((hRoot2.const_mul (9 / 2)).add (hRoot1.const_mul (-12))).add (integrable_const 8)
  have hr1 : (∫ u, heavySample u ∂U) = 0 := by
    have e := integral_add (hRoot1.const_mul 3) (integrable_const (-4 : ℝ))
    rw [hA, integral_const_mul, e]
    simp [integral_const_mul, hMean1']
    ring
  have hr2 : (∫ u, heavySample u ^ 2 ∂U) = 1 := by
    have e1 := integral_add (hRoot2.const_mul (9 / 2)) (hRoot1.const_mul (-12))
    have e2 := integral_add ((hRoot2.const_mul (9 / 2)).add (hRoot1.const_mul (-12)))
      (integrable_const (8 : ℝ))
    simp only [Pi.add_apply] at e2
    rw [hB, e2, e1]
    simp only [integral_const_mul, hMean1', hMean2', integral_const]
    norm_num
  have hSq : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  refine ⟨hP, (integrable_map_measure measurable_id.aestronglyMeasurable
    heavy_measurable.aemeasurable).2 hL1,
    (integrable_map_measure hSq.aestronglyMeasurable heavy_measurable.aemeasurable).2 hL2, ?_, ?_⟩
  · unfold TVTruncatedMoments.moment heavyLaw
    simp only [pow_one]
    exact (integral_map (μ := U) heavy_measurable.aemeasurable
      measurable_id.aestronglyMeasurable).trans hr1
  · unfold TVTruncatedMoments.moment heavyLaw
    rw [integral_map heavy_measurable.aemeasurable hSq.aestronglyMeasurable]
    exact hr2

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.heavy_singleton (a : ℝ) : heavyLaw {a} = 0 := by
  rw [heavyLaw, Measure.map_apply heavy_measurable (measurableSet_singleton a), U,
    Measure.restrict_apply (heavy_measurable (measurableSet_singleton a))]
  let S := heavySample ⁻¹' {a} ∩ Set.Ioo 0 1
  change volume S = 0
  by_cases hS : S.Nonempty
  · obtain ⟨u, hu⟩ := hS
    have hSub : S ⊆ {u} := by
      intro v hv
      change v = u
      change heavySample u = a ∧ u ∈ Set.Ioo (0 : ℝ) 1 at hu
      change heavySample v = a ∧ v ∈ Set.Ioo (0 : ℝ) 1 at hv
      have hEq := hv.1.trans hu.1.symm
      unfold heavySample at hEq
      have hh : rootSample v = rootSample u := by
        have hDen : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
        have he := (div_left_inj₀ hDen).mp hEq
        linarith
      rw [← pow_one (rootSample v), ← pow_one (rootSample u),
        root_power hv.2.1.le, root_power hu.2.1.le] at hh
      exact (Real.rpow_left_inj hv.2.1.le hu.2.1.le (by norm_num)).mp hh
    exact le_antisymm ((measure_mono hSub).trans_eq (measure_singleton u)) bot_le
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, measure_empty]

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.heavy_at_least_three : AtLeastThree heavyLaw := by
  let _ : IsProbabilityMeasure heavyLaw := heavy_centered.1
  intro r s hrs
  have hnot (a : ℝ) : ∀ᵐ u ∂heavyLaw, u ≠ a := by
    rw [ae_iff]
    simpa using heavy_singleton a
  have he : ∀ᵐ _x ∂heavyLaw, False := by
    filter_upwards [hrs, hnot r, hnot s] with x hx hr hs
    exact hx.elim hr hs
  have hZero : heavyLaw = 0 := by simpa using he
  have hMass : heavyLaw Set.univ = 1 := measure_univ
  rw [hZero] at hMass
  simp at hMass

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
lemma TVMatchingConvolution.heavy_no_fourth : ¬ Integrable (fun x : ℝ => x ^ 4) heavyLaw := by
  let _ : IsProbabilityMeasure U := uniform_probability
  intro h4
  have hm : Measurable (fun x : ℝ => x ^ 4) := by fun_prop
  have h4sample := (integrable_map_measure hm.aestronglyMeasurable
    heavy_measurable.aemeasurable).1 h4
  change Integrable (fun u => heavySample u ^ 4) U at h4sample
  have hNorm : Integrable (fun u => ‖heavySample u‖ ^ (4 : ℝ)) U := by
    have hEq (u : ℝ) : ‖heavySample u‖ ^ (4 : ℝ) = heavySample u ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = (↑(4 : ℕ) : ℝ) from rfl, Real.rpow_natCast, Real.norm_eq_abs,
        ← abs_pow, abs_of_nonneg ((even_two.mul_left 2).pow_nonneg _)]
    simpa only [hEq] using h4sample
  have hLp : MemLp heavySample 4 U :=
    (integrable_norm_rpow_iff heavy_measurable.aestronglyMeasurable
      (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp)).1 (by simpa using hNorm)
  have hBack : MemLp (fun u : ℝ => (1 / 3) * (Real.sqrt 2 * heavySample u + 4)) 4 U :=
    ((hLp.const_mul (Real.sqrt 2)).add (memLp_const (4 : ℝ))).const_mul (1 / 3)
  have hEq : (fun u : ℝ => (1 / 3) * (Real.sqrt 2 * heavySample u + 4)) = rootSample := by
    funext u
    unfold heavySample
    field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
    ring
  rw [hEq] at hBack
  have hn := hBack.integrable_norm_pow (p := 4) (by decide)
  have hLin : IntegrableOn (fun u : ℝ => u ^ (-(1 : ℝ))) (Set.Ioo 0 1) := by
    apply hn.congr
    filter_upwards [uniform_range] with u hu
    have hn0 : 0 ≤ rootSample u := inv_nonneg.mpr (Real.rpow_nonneg hu.1.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn0, root_power hu.1.le]
    norm_num
  have hDiv := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hLin
  exact (lt_irrefl (-1 : ℝ)) hDiv


open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
def TVMatchingConvolution.printedStatement : Prop :=
  ∀ μ : Measure ℝ, UnitCentered μ → AtLeastThree μ → CanMatch μ

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
theorem TVMatchingConvolution.printed_counterexample : ¬ printedStatement := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, hMatching⟩ := h heavyLaw heavy_centered heavy_at_least_three
  exact heavy_no_fourth (hMatching 4 (by decide)).1





open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.Overwhelming (failure : ℕ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, failure n ≤ B * (n : ℝ)^(-a)

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.UniformExpTail (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → Fin n → Fin n → ℂ)
    (C cut : ℝ) : Prop :=
  ∀ n (i j : Fin n) (t : ℝ), cut ≤ t →
    (P n).real {ω | t^C ≤ ‖Z n ω i j‖} ≤ Real.exp (-t)

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.before27 : Prop :=
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (Z : ∀ n, Ω n → Fin n → Fin n → ℂ)
    (C cut : ℝ), 0 < C → 0 < cut → UniformExpTail Ω P Z C cut →
    Overwhelming (fun n => (P n).real {ω | ∀ i j, ‖Z n ω i j‖ ≤ (Real.log n)^(C+1)}ᶜ)

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
theorem MatrixESDReadback09060510.prove_before27 : before27.{u} := by
  intro Ω mΩ P hP Z C cut hC hcut ht a ha
  let b := a+2
  have hb : 0 < b := by dsimp [b]; linarith
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.mp hlog) (max (b^C) (max 1 (cut/b)))
  refine ⟨1, by norm_num, max 1 N₁, fun n hn => ?_⟩
  have hn₀ : (0 : ℝ) < n := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
  have hL := hN₁ n ((le_max_right _ _).trans hn)
  have hL₀ : 0 < Real.log n := zero_lt_one.trans_le
    ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  let t := b * Real.log n
  have htcut : cut ≤ t := by
    have hd : cut/b ≤ Real.log n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hL)
    simpa [t, mul_comm] using (div_le_iff₀ hb).mp hd
  have hpow : t^C ≤ (Real.log n)^(C+1) := by
    change (b * Real.log n)^C ≤ _
    rw [Real.mul_rpow hb.le hL₀.le, Real.rpow_add_one hL₀.ne']
    rw [mul_comm ((Real.log n)^C) (Real.log n)]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hL) (Real.rpow_nonneg hL₀.le _)
  let E := fun e : Fin n × Fin n => {ω : Ω n | t^C ≤ ‖Z n ω e.1 e.2‖}
  have hsub : {ω : Ω n | ∀ i j, ‖Z n ω i j‖ ≤ (Real.log n)^(C+1)}ᶜ ⊆ ⋃ e, E e := by
    intro ω hω
    have hnot : ¬ ∀ i j, ‖Z n ω i j‖ ≤ (Real.log n)^(C+1) := hω
    push Not at hnot
    obtain ⟨i,j,hij⟩ := hnot
    exact Set.mem_iUnion.mpr ⟨(i,j), hpow.trans hij.le⟩
  calc
    _ ≤ (P n).real (⋃ e, E e) := measureReal_mono hsub
    _ ≤ ∑ e, (P n).real (E e) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _ : Fin n × Fin n, Real.exp (-t) :=
      Finset.sum_le_sum (fun e _ => ht n e.1 e.2 t htcut)
    _ = (n : ℝ)^2 * Real.exp (-t) := by simp [Fintype.card_prod, pow_two]
    _ = 1 * (n : ℝ)^(-a) := by
      rw [one_mul, ← Real.rpow_natCast]
      simp_rw [Real.rpow_def_of_pos hn₀]
      rw [← Real.exp_add]
      congr 1
      dsimp [t,b]
      ring


open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
abbrev MatrixESDReadback09060510.HMatrix (n : ℕ) := {A : Matrix (Fin n) (Fin n) ℂ // A.IsHermitian}
open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
abbrev MatrixESDReadback09060510.Upper (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
noncomputable def MatrixESDReadback09060510.increasingEigenvalue {n : ℕ} (M : HMatrix n) (i : Fin n) : ℝ :=
  M.property.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev)

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
noncomputable def MatrixESDReadback09060510.coarseScale {n : ℕ} (M : HMatrix n) : HMatrix n :=
  ⟨((Real.sqrt n)⁻¹ : ℝ) • M.val, M.property.smul (isSelfAdjoint_iff.mpr (star_trivial _))⟩

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.BoundedHermitianLaw {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → HMatrix n) (K : ℝ) : Prop :=
  (∀ i j, Measurable (fun ω => (M ω).val i j)) ∧
  iIndepFun (fun (p : Upper n) ω => (M ω).val p.val.1 p.val.2) P ∧
  (∀ p : Upper n, (∫ ω, (M ω).val p.val.1 p.val.2 ∂P) = 0 ∧
    (∫ ω, ‖(M ω).val p.val.1 p.val.2‖^2 ∂P) = 1) ∧
  ∀ᵐ ω ∂P, ∀ i j, ‖(M ω).val i j‖ ≤ K

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.SizeBound (eps K : ℝ) (n : ℕ) : Prop :=
  1 ≤ K ∧ K ≤ (n : ℝ) ^ ((1/2 : ℝ)-eps)

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.bulk (eps : ℝ) : Set ℝ := Set.Icc (-2+eps) (2-eps)

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
noncomputable def MatrixESDReadback09060510.semicircleDensity (x : ℝ) : ℝ :=
  if |x| ≤ 2 then Real.sqrt (4-x^2)/(2*Real.pi) else 0

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
noncomputable def MatrixESDReadback09060510.eigenvalueCount {n : ℕ} (M : HMatrix n) (I : Set ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => increasingEigenvalue M i ∈ I)).card

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.AllowedInterval (eps K : ℝ) (n : ℕ) (I : Set ℝ) : Prop :=
  I.OrdConnected ∧ I ⊆ bulk eps ∧ K^2 * (Real.log n)^20 / n ≤ volume.real I

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.ConcentrationEvent {n : ℕ} {Ω : Type u} (M : Ω → HMatrix n)
    (I : Set ℝ) (delta : ℝ) : Set Ω :=
  {ω | |(eigenvalueCount (coarseScale (M ω)) I : ℝ) - (n : ℝ) * (∫ x in I, semicircleDensity x)| ≤
    delta * n * volume.real I}

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.DensityEvent {n : ℕ} {Ω : Type u} (M : Ω → HMatrix n)
    (I : Set ℝ) (L U : ℝ) : Set Ω :=
  {ω | L*n*volume.real I ≤ (eigenvalueCount (coarseScale (M ω)) I : ℝ) ∧
    (eigenvalueCount (coarseScale (M ω)) I : ℝ) ≤ U*n*volume.real I}

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.DelocalizationEvent {n : ℕ} {Ω : Type u} (M : Ω → HMatrix n)
    (eps K D : ℝ) : Set Ω :=
  {ω | ∀ (i : Fin n), increasingEigenvalue (coarseScale (M ω)) i ∈ bulk eps →
    ∀ (v : EuclideanSpace ℂ (Fin n)), ‖v‖ = 1 →
      (coarseScale (M ω)).val *ᵥ ⇑v =
        (increasingEigenvalue (coarseScale (M ω)) i : ℂ) • ⇑v →
      ∀ j : Fin n, ‖v j‖ ≤ D * (K^2 * (Real.log n)^20 / (n : ℝ)^((1/2 : ℝ)))}

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.UniformConcentration {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (M : ∀ n, Ω n → HMatrix n) (eps : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ delta : ℝ, 0 < delta → ∀ a : ℝ, 0 < a → ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
    SizeBound eps (K n) n → ∀ I : Set ℝ, AllowedInterval eps (K n) n I →
      (P n).real (ConcentrationEvent (M n) I delta)ᶜ ≤ B * (n : ℝ)^(-a)

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.UniformDensity {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (M : ∀ n, Ω n → HMatrix n) (eps : ℝ) (K : ℕ → ℝ)
    (L U : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
    SizeBound eps (K n) n → ∀ I : Set ℝ, AllowedInterval eps (K n) n I →
      (P n).real (DensityEvent (M n) I L U)ᶜ ≤ B * (n : ℝ)^(-a)

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.UniformDelocalization {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (M : ∀ n, Ω n → HMatrix n) (eps : ℝ) (K : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, SizeBound eps (K n) n →
    (P n).real (DelocalizationEvent (M n) eps (K n) D)ᶜ ≤ B * (n : ℝ)^(-a)

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
noncomputable def MatrixESDReadback09060510.densityFloor (eps : ℝ) : ℝ := Real.sqrt (min eps 1) / (2*Real.pi)

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
noncomputable def MatrixESDReadback09060510.densityCeiling : ℝ := 2 / (2*Real.pi)

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
lemma MatrixESDReadback09060510.densityFloor_pos {eps : ℝ} (he : 0 < eps) : 0 < densityFloor eps := by
  exact div_pos (Real.sqrt_pos_of_pos (lt_min he zero_lt_one)) (by positivity)

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
lemma MatrixESDReadback09060510.densityCeiling_pos : 0 < densityCeiling := by unfold densityCeiling; positivity

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
lemma MatrixESDReadback09060510.semicircleDensity_continuous : Continuous semicircleDensity := by
  have hEq : semicircleDensity = fun x => Real.sqrt (4-x^2)/(2*Real.pi) := by
    funext x
    by_cases hx : |x| ≤ 2
    · simp [semicircleDensity,hx]
    · have h : 4-x^2 ≤ 0 := by
        have hx' := lt_of_not_ge hx
        nlinarith [sq_abs x, sq_nonneg (|x|-2)]
      simp [semicircleDensity,hx, Real.sqrt_eq_zero_of_nonpos h]
  rw [hEq]
  exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).div_const _

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
lemma MatrixESDReadback09060510.semicircleDensity_on_bulk {eps x : ℝ} (he : 0 < eps) (hx : x ∈ bulk eps) :
    densityFloor eps ≤ semicircleDensity x ∧ semicircleDensity x ≤ densityCeiling := by
  have hE : min eps 1 ≤ eps := min_le_left _ _
  have hd1 : min eps 1 ≤ 1 := min_le_right _ _
  have hd0 : 0 ≤ min eps 1 := le_of_lt (lt_min he zero_lt_one)
  have hab : |x| ≤ 2 - min eps 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx2 : |x| ≤ 2 := by linarith
  have hpr := mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ 2 - min eps 1 + |x| by linarith [abs_nonneg x])
  have h := mul_nonneg hd0 (sub_nonneg.mpr hd1)
  have hsq : min eps 1 ≤ 4-x^2 := by nlinarith [sq_abs x]
  have h4 : 4-x^2 ≤ 4 := by nlinarith [sq_nonneg x]
  simp only [semicircleDensity, hx2, ite_true, densityFloor, densityCeiling]
  constructor
  · exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hsq) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      Real.sqrt (4-x^2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h4
      _ = 2 := by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
lemma MatrixESDReadback09060510.semicircleIntegral_on_bulk {eps : ℝ} (he : 0 < eps) {I : Set ℝ}
    (hI : I.OrdConnected) (hS : I ⊆ bulk eps) :
    densityFloor eps * volume.real I ≤ (∫ x in I, semicircleDensity x) ∧
    (∫ x in I, semicircleDensity x) ≤ densityCeiling * volume.real I := by
  have hIvol : volume I < ⊤ := (measure_mono hS).trans_lt measure_Icc_lt_top
  let _ : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using hIvol⟩
  have hρ : Integrable semicircleDensity (volume.restrict I) :=
    (semicircleDensity_continuous.integrableOn_Icc (μ := volume)).mono_set hS
  have hLower := integral_mono_ae (integrable_const (densityFloor eps)) hρ
    ((ae_restrict_mem hI.measurableSet).mono (fun _ hx => (semicircleDensity_on_bulk he (hS hx)).1))
  have hUpper := integral_mono_ae hρ (integrable_const densityCeiling)
    ((ae_restrict_mem hI.measurableSet).mono (fun _ hx => (semicircleDensity_on_bulk he (hS hx)).2))
  simp only [setIntegral_const, smul_eq_mul] at hLower hUpper
  exact ⟨by linarith only [hLower, mul_comm (densityFloor eps) (volume.real I)],
    by linarith only [hUpper, mul_comm densityCeiling (volume.real I)]⟩

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
theorem MatrixESDReadback09060510.density_of_concentration {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (M : ∀ n, Ω n → HMatrix n) {eps : ℝ} (he : 0 < eps) (K : ℕ → ℝ)
    (h : UniformConcentration P M eps K) :
    UniformDensity P M eps K (densityFloor eps/2) (densityCeiling+densityFloor eps/2) := by
  have hδ : 0 < densityFloor eps/2 := by positivity [densityFloor_pos he]
  intro a ha
  obtain ⟨B,hB,N₀,hN₀⟩ := h _ hδ a ha
  refine ⟨B,hB,N₀,fun n hn hK I hI => le_trans (measureReal_mono ?_) (hN₀ n hn hK I hI)⟩
  apply Set.compl_subset_compl.mpr
  intro ω hω
  change |(eigenvalueCount (coarseScale (M n ω)) I : ℝ) -
    (n : ℝ) * (∫ x in I, semicircleDensity x)| ≤
      (densityFloor eps/2) * n * volume.real I at hω
  have hmass := semicircleIntegral_on_bulk he hI.1 hI.2.1
  have hlow := mul_le_mul_of_nonneg_left hmass.1 (Nat.cast_nonneg (α := ℝ) n)
  have hhigh := mul_le_mul_of_nonneg_left hmass.2 (Nat.cast_nonneg (α := ℝ) n)
  have hside := abs_le.mp hω
  change densityFloor eps/2*n*volume.real I ≤
    (eigenvalueCount (coarseScale (M n ω)) I : ℝ) ∧
    (eigenvalueCount (coarseScale (M n ω)) I : ℝ) ≤
    (densityCeiling+densityFloor eps/2)*n*volume.real I
  exact ⟨by nlinarith only [hlow,hside.1], by nlinarith only [hhigh,hside.2]⟩


open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.printedTheorem60 : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ L U : ℝ, 0 < L ∧ 0 < U ∧
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (M : ∀ n, Ω n → HMatrix n) (K : ℕ → ℝ),
    (∀ n, SizeBound eps (K n) n → BoundedHermitianLaw (P n) (M n) (K n)) →
    UniformConcentration P M eps K ∧ UniformDensity P M eps K L U

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.theorem60ConcentrationOnly : Prop :=
  ∀ eps : ℝ, 0 < eps →
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (M : ∀ n, Ω n → HMatrix n) (K : ℕ → ℝ),
    (∀ n, SizeBound eps (K n) n → BoundedHermitianLaw (P n) (M n) (K n)) →
    UniformConcentration P M eps K

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
theorem MatrixESDReadback09060510.theorem60_of_concentration (h : theorem60ConcentrationOnly.{u}) : printedTheorem60.{u} := by
  intro eps he
  have hLower := densityFloor_pos he
  have hUpper := densityCeiling_pos
  refine ⟨densityFloor eps/2,densityCeiling+densityFloor eps/2,by positivity,by positivity,?_⟩
  intro Ω ms P hP M K hM
  have hConc := h eps he Ω P M K hM
  exact ⟨hConc,density_of_concentration P M he K hConc⟩


open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.printedProposition62 : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (M : ∀ n, Ω n → HMatrix n) (K : ℕ → ℝ),
    (∀ n, SizeBound eps (K n) n → BoundedHermitianLaw (P n) (M n) (K n)) →
    UniformDelocalization P M eps K D

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
theorem MatrixESDReadback09060510.coordinateBound_of_bandProjection {m : ℕ} (mu : Fin m → ℝ) (lam R : ℝ)
    (x : ℂ) (y b : Fin m → ℂ) (J : Finset (Fin m))
    (hNorm : (∑ j, ‖y j‖^2) ≤ 1)
    (hBand : ∀ j ∈ J, |mu j - lam| ≤ R)
    (hCoord : ∀ j, ((mu j - lam : ℝ) : ℂ) * y j = -(x * b j)) :
    ‖x‖^2 * (∑ j ∈ J, ‖b j‖^2) ≤ R^2 := by
  classical
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ J, R^2 * ‖y j‖^2 := by
      apply Finset.sum_le_sum
      intro j hj
      have he := congrArg (fun z : ℂ => ‖z‖^2) (hCoord j)
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow] at he
      rw [← he]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hBand j hj) 2) (sq_nonneg _)
    _ = R^2 * (∑ j ∈ J, ‖y j‖^2) := (Finset.mul_sum ..).symm
    _ ≤ R^2 * (∑ j, ‖y j‖^2) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg _))
      (sq_nonneg _)
    _ ≤ R^2 := by simpa using mul_le_mul_of_nonneg_left hNorm (sq_nonneg R)


open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
inductive MatrixESDReadback09060510.SingleReplacement (n : ℕ)
  | diagonal (p : Fin n) (value : ℝ)
  | offDiagonal (p q : Fin n) (distinct : p ≠ q) (value : ℂ)

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
noncomputable def MatrixESDReadback09060510.SingleReplacement.magnitude {n : ℕ} : SingleReplacement n → ℝ
  | .diagonal _ x => |x|
  | .offDiagonal _ _ _ z => ‖z‖

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.diagonalUpdate {n : ℕ} (M : HMatrix n) (p : Fin n) (x : ℝ) : HMatrix n :=
  ⟨fun i j => if i = p ∧ j = p then (x : ℂ) else M.val i j, by
    classical
    ext i j
    have h := congrFun (congrFun M.property.eq i) j
    change star (if j = p ∧ i = p then (x : ℂ) else M.val j i) =
      if i = p ∧ j = p then (x : ℂ) else M.val i j
    by_cases hp : i = p ∧ j = p
    · simp [hp]
    · have hrev : ¬ (j = p ∧ i = p) := fun h => hp ⟨h.2,h.1⟩
      simpa [hp,hrev] using h⟩

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.offDiagonalUpdate {n : ℕ} (M : HMatrix n) (p q : Fin n) (hpq : p ≠ q) (z : ℂ) : HMatrix n :=
  ⟨fun i j => if i = p ∧ j = q then z else if i = q ∧ j = p then star z else M.val i j, by
    classical
    ext i j
    have h := congrFun (congrFun M.property.eq i) j
    change star (if j = p ∧ i = q then z else if j = q ∧ i = p then star z else M.val j i) =
      if i = p ∧ j = q then z else if i = q ∧ j = p then star z else M.val i j
    by_cases h₁ : i = p ∧ j = q
    · simp [h₁,hpq]
    · by_cases h₂ : i = q ∧ j = p
      · simp [h₂,hpq,hpq.symm]
      · have h₁' : ¬ (j = q ∧ i = p) := fun h => h₁ ⟨h.2,h.1⟩
        have h₂' : ¬ (j = p ∧ i = q) := fun h => h₂ ⟨h.2,h.1⟩
        simpa [h₁,h₂,h₁',h₂'] using h⟩

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.amend {n : ℕ} (M : HMatrix n) : Option (SingleReplacement n) → HMatrix n
  | none => M
  | some (.diagonal p x) => diagonalUpdate M p x
  | some (.offDiagonal p q hd z) => offDiagonalUpdate M p q hd z

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
def MatrixESDReadback09060510.printedCorollary63 : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ L U D : ℝ, 0 < L ∧ 0 < U ∧ 0 < D ∧
  ∀ R : ℝ, 0 < R →
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (M : ∀ n, Ω n → HMatrix n) (K : ℕ → ℝ)
    (r : ∀ n, Option (SingleReplacement n)),
    (∀ n, SizeBound eps (K n) n → BoundedHermitianLaw (P n) (M n) (K n)) →
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ c, r n = some c ∧ c.magnitude ≤ R*K n) →
    let altered := fun n ω => amend (M n ω) (r n)
    UniformConcentration P altered eps K ∧ UniformDensity P altered eps K L U ∧
      UniformDelocalization P altered eps K D



open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
abbrev MatrixAudit09060510BerryReadback.I (N : ℕ) := Fin N ⊕ Fin N
open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
abbrev MatrixAudit09060510BerryReadback.E (N : ℕ) := EuclideanSpace ℝ (I N)
open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
abbrev MatrixAudit09060510BerryReadback.V (N : ℕ) := EuclideanSpace ℂ (Fin N)
open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
abbrev MatrixAudit09060510BerryReadback.Mat (N : ℕ) := Matrix (I N) (I N) ℝ

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
def MatrixAudit09060510BerryReadback.realify71 {N : ℕ} (v : V N) : E N :=
  WithLp.toLp 2 (Sum.elim (fun j => (v j).re) (fun j => (v j).im))

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.inner_realify71 {N : ℕ} (u x : V N) :
    ⟪realify71 u, realify71 x⟫ = (∑ j, star (u j) * x j).re := by
  change _ = Complex.reAddGroupHom (∑ j, star (u j) * x j)
  rw [map_sum]
  simp [PiLp.inner_apply,realify71,Fintype.sum_sum_type,Complex.mul_re,
    ← Finset.sum_add_distrib, mul_comm]

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
def MatrixAudit09060510BerryReadback.sum71 {N n : ℕ} {Ω : Type*} (v : Fin n → V N) (ζ : Fin n → Ω → ℂ)
    (ω : Ω) : E N :=
  realify71 (WithLp.toLp 2 (fun j => ∑ i, v i j * ζ i ω))

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
def MatrixAudit09060510BerryReadback.input71 {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ζ : Fin n → Ω → ℂ) (C : ℝ) : Prop :=
  1 ≤ C ∧ iIndepFun ζ μ ∧ ∀ j, Measurable (ζ j) ∧ Integrable (ζ j) μ ∧
    (∫ ω, ζ j ω ∂μ) = 0 ∧ Integrable (fun ω => ‖ζ j ω‖ ^ 2) μ ∧
    (∫ ω, ‖ζ j ω‖ ^ 2 ∂μ) = 1 ∧ Integrable (fun ω => ‖ζ j ω‖ ^ 3) μ ∧
    (∫ ω, ‖ζ j ω‖ ^ 3 ∂μ) ≤ C

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
def MatrixAudit09060510BerryReadback.quad71 {N : ℕ} (M : Mat N) (u : E N) : ℝ := u ⬝ᵥ M *ᵥ u

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
def MatrixAudit09060510BerryReadback.covariance71 {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → E N) (M : Mat N) : Prop :=
  M.IsSymm ∧ ∀ u : E N, quad71 M u = ∫ ω, |⟪u, S ω⟫| ^ 2 ∂μ

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
noncomputable def MatrixAudit09060510BerryReadback.gauss71 {N : ℕ} (M : Mat N) : Measure (E N) := multivariateGaussian 0 M

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.gauss71_quadratic {N : ℕ} {M : Mat N} (hM : M.PosSemidef) (u : E N) :
    quad71 M u = ∫ x, |⟪u, x⟫| ^ 2 ∂gauss71 M := by
  unfold quad71 gauss71
  rw [← covarianceBilin_multivariateGaussian hM (μ := (0 : E N)) u u,
    covarianceBilin_apply IsGaussian.memLp_two_id, integral_id_multivariateGaussian']
  simp [pow_two, abs_mul_abs_self]


open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
def MatrixAudit09060510BerryReadback.printedCovarianceMatched71 (n : ℕ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Fin n → V n) (ζ : Fin n → Ω → ℂ) (C : ℝ),
    input71 μ ζ C → ∀ M : Mat n, M.PosSemidef → covariance71 μ (sum71 v ζ) M →
      ∀ u : E n, (quad71 M u = ∫ x, |⟪u, x⟫| ^ 2 ∂gauss71 M) ∧
        (∫ x, |⟪u, x⟫| ^ 2 ∂gauss71 M) = ∫ ω, |⟪u, sum71 v ζ ω⟫| ∂μ

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
noncomputable def MatrixAudit09060510BerryReadback.half71 : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
noncomputable def MatrixAudit09060510BerryReadback.rademacher71 : Measure ℂ := bernoulliMeasure 1 (-1) half71

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
instance : IsProbabilityMeasure rademacher71 := by
  unfold rademacher71
  infer_instance

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.rademacherIntegral71 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ℂ → F) :
    (∫ z, f z ∂rademacher71) = (1/2:ℝ) • f 1 + (1/2:ℝ) • f (-1) := by
  rw [rademacher71, integral_bernoulliMeasure]
  norm_num [half71]

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
def MatrixAudit09060510BerryReadback.zetaEx71 : Fin 1 → ℂ → ℂ := fun _ z => z
open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
def MatrixAudit09060510BerryReadback.vEx71 : Fin 1 → V 1 := fun _ => WithLp.toLp 2 (fun _ => 2)
open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
def MatrixAudit09060510BerryReadback.MEx71 : Mat 1 := Matrix.diagonal (Sum.elim (fun _ => 4) (fun _ => 0))
open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
def MatrixAudit09060510BerryReadback.uEx71 : E 1 := WithLp.toLp 2 (Sum.elim (fun _ => 1) (fun _ => 0))

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.inputEx71 : input71 rademacher71 zetaEx71 1 := by
  have hi {F : Type} [NormedAddCommGroup F] (f : ℂ → F) : Integrable f rademacher71 :=
    integrable_bernoulliMeasure 1 (-1) half71 f
  refine ⟨le_rfl,iIndepFun.of_subsingleton,fun _ => ⟨measurable_id,hi _,?_,hi _,?_,hi _,?_⟩⟩
  · rw [rademacherIntegral71]
    simp [zetaEx71,smul_neg]
  · rw [rademacherIntegral71]
    norm_num [zetaEx71,smul_eq_mul]
  · rw [rademacherIntegral71]
    norm_num [zetaEx71,smul_eq_mul]

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.psdEx71 : MEx71.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro j
  cases j <;> simp

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.dotEx71 (u : E 1) (z : ℂ) :
    ⟪u, sum71 vEx71 zetaEx71 z⟫ = u (Sum.inl 0) * (2*z.re) + u (Sum.inr 0) * (2*z.im) := by
  simp [sum71, realify71, zetaEx71, vEx71, PiLp.inner_apply, Fintype.sum_sum_type,
    Complex.mul_re, Complex.mul_im]
  ring

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.quadEx71 (u : E 1) : quad71 MEx71 u = 4*(u (Sum.inl 0))^2 := by
  simp [quad71, MEx71, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type]
  ring

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.covarianceEx71 : covariance71 rademacher71 (sum71 vEx71 zetaEx71) MEx71 := by
  refine ⟨?_,fun u => ?_⟩
  · simp [MEx71,Matrix.IsSymm]
  · rw [quadEx71,rademacherIntegral71]
    simp [dotEx71,smul_eq_mul,abs_mul]
    ring_nf
    rw [sq_abs]

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.gaussianSecondEx71 : (∫ x, |⟪uEx71, x⟫| ^ 2 ∂gauss71 MEx71) = 4 := by
  rw [← gauss71_quadratic psdEx71, quadEx71]
  norm_num [uEx71]

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.rademacherAbsEx71 : (∫ ω, |⟪uEx71, sum71 vEx71 zetaEx71 ω⟫| ∂rademacher71) = 2 := by
  rw [rademacherIntegral71]
  norm_num [uEx71,dotEx71,smul_eq_mul]

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.refute_printedCovarianceOne71 : ¬ printedCovarianceMatched71 1 := by
  intro h
  have h' := h ℂ rademacher71 vEx71 zetaEx71 1 inputEx71 MEx71 psdEx71 covarianceEx71 uEx71
  have he := h'.2
  rw [gaussianSecondEx71,rademacherAbsEx71] at he
  norm_num at he

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.refute_printedCovarianceMatched71 : ¬ (∀ n, 1 ≤ n → printedCovarianceMatched71 n) :=
  fun h => refute_printedCovarianceOne71 (h 1 le_rfl)


open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.printedDensityMass71 :
    (∫ x : ℝ × ℝ, (1/(2*Real.pi)^2) * Real.exp (-(x.1^2+x.2^2)/2)
        ∂((volume : Measure ℝ).prod volume)) = (2*Real.pi)⁻¹ := by
  have hsep (x : ℝ × ℝ) : Real.exp (-(x.1^2+x.2^2)/2) =
      Real.exp (-(1/2)*x.1^2) * Real.exp (-(1/2)*x.2^2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hsep]
  rw [integral_const_mul,integral_prod_mul (fun x : ℝ => Real.exp (-(1/2)*x^2))
    (fun x : ℝ => Real.exp (-(1/2)*x^2))]
  simp_rw [integral_gaussian]
  rw [show Real.pi / (1/2) = 2*Real.pi by ring,Real.mul_self_sqrt (by positivity)]
  field_simp

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.printedDensityNotNormalized71 :
    (∫ x : ℝ × ℝ, (1/(2*Real.pi)^2) * Real.exp (-(x.1^2+x.2^2)/2)
        ∂((volume : Measure ℝ).prod volume)) ≠ 1 := by
  rw [printedDensityMass71,inv_ne_one]
  linarith [Real.pi_gt_three]

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
noncomputable def MatrixAudit09060510BerryReadback.shell71 {N : ℕ} (ε : ℝ) (Ω : Set (E N)) : Set (E N) :=
  {x | Metric.infEDist (WithLp.ofLp x) (WithLp.ofLp '' frontier Ω) ≤ ENNReal.ofReal ε}

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.isClosed_shell71 {N : ℕ} (ε : ℝ) (A : Set (E N)) : IsClosed (shell71 ε A) := by
  exact isClosed_Iic.preimage (Metric.continuous_infEDist.comp (PiLp.continuous_ofLp 2 _))


open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
theorem MatrixAudit09060510BerryReadback.lowerFromUpper71 {N : ℕ} (μ ν : Measure (E N)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (ε err : ℝ)
    (h : ∀ A : Set (E N), MeasurableSet A → μ.real A ≤ ν.real (A ∪ shell71 ε A) + err) :
    ∀ A : Set (E N), MeasurableSet A → ν.real (A \ shell71 ε A) - err ≤ μ.real A := by
  intro A hA
  have hB : MeasurableSet (A \ shell71 ε A) := hA.diff (isClosed_shell71 ε A).measurableSet
  have hc : Aᶜ ∪ shell71 ε Aᶜ = (A \ shell71 ε A)ᶜ := by
    simp only [shell71,frontier_compl]
    rw [Set.compl_sdiff,Set.union_comm]
  have hu := h Aᶜ hA.compl
  rw [hc] at hu
  have hμ := measureReal_add_measureReal_compl (μ := μ) hA
  have hν := measureReal_add_measureReal_compl (μ := ν) hB
  simp at hμ hν
  linarith

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
noncomputable def MatrixAudit09060510BerryReadback.error71 {N n : ℕ} (C ε : ℝ) (v : Fin n → V N) : ℝ :=
  C * (N:ℝ)^(3/2:ℝ) * ε^(-3:ℤ) * (∑ j, ‖v j‖^3)



open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
def MatrixAudit09060510BerryReadback.probabilityBoundsFrom71 (n₀ : ℕ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n → n₀ ≤ n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : Fin n → V N) (ζ : Fin n → Ω → ℂ) (C : ℝ),
      input71 μ ζ C → ∀ M : Mat N, M.PosSemidef → covariance71 μ (sum71 v ζ) M →
        ∀ (ε : ℝ), 0 < ε → ∀ A : Set (E N), MeasurableSet A →
          μ.real ((sum71 v ζ) ⁻¹' A) ≤ (gauss71 M).real (A ∪ shell71 ε A) + K * error71 C ε v ∧
          (gauss71 M).real (A \ shell71 ε A) - K * error71 C ε v ≤ μ.real ((sum71 v ζ) ⁻¹' A)

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
def MatrixAudit09060510BerryReadback.probabilityBounds71 : Prop := probabilityBoundsFrom71.{u} 1


open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal in
def MatrixAudit09060510BerryReadback.asymptoticProbabilityBounds71 : Prop := ∃ n₀, probabilityBoundsFrom71.{u} n₀



open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
def MatrixAudit09060510LeastSingularReadback.profile23 (f : ℝ → ℝ) : Prop :=
  (∀ t > (0:ℝ), IntervalIntegrable (fun x => f x/x) volume 0 t ∧
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
    (t*deriv (deriv f) t)^2 + 4*(t*deriv f t-f t)*(t*deriv f t-f t+(deriv f t)^2) = 0) ∧
  (∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ t : ℝ, 0 < |t| → |t| < δ →
    |f t - (-t/Real.pi - t^2/Real.pi^2 - t^3/Real.pi^3)| ≤ C*|t|^4)

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
noncomputable def MatrixAudit09060510LeastSingularReadback.gap23 (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ x in (0:ℝ)..t, f x/x)

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
def MatrixAudit09060510LeastSingularReadback.printedLimit23 (F : ℕ → ℝ → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, profile23 f ∧ ∀ t > (0:ℝ),
    Tendsto (fun n => F n t) atTop (𝓝 (gap23 f t))

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.nearZero23 {f : ℝ → ℝ} (hf : profile23 f) :
    ∃ D > (0:ℝ), ∃ δ > (0:ℝ), ∀ x ∈ Ioc 0 δ,
      |f x/x| ≤ D ∧ f x/x ≤ -(1/(2*Real.pi)) := by
  obtain ⟨C,hC,r,hr,herr⟩ := hf.2
  let B := 1 / Real.pi^2 + 1 / Real.pi^3 + C
  have hB : 0 < B := by dsimp [B]; positivity
  let δ := min (r/2) (min 1 (1/(2*Real.pi*B)))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  refine ⟨B+1/Real.pi,by positivity,δ,hδ,?_⟩
  intro x hx
  have hx0 := hx.1
  have hxδ := hx.2
  have hxr : x < r := hxδ.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hx1 : x ≤ 1 := hxδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxsmall : x ≤ 1/(2*Real.pi*B) :=
    hxδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp := Real.pi_pos
  have he := herr x (by rwa [abs_of_pos hx0]) (by rwa [abs_of_pos hx0])
  rw [abs_of_pos hx0] at he
  have he' : |(f x - (-x/Real.pi-x^2/Real.pi^2-x^3/Real.pi^3))/x| ≤ C*x^4/x := by
    simpa only [abs_div,abs_of_pos hx0] using div_le_div_of_nonneg_right he hx0.le
  have hquot : (f x - (-x/Real.pi-x^2/Real.pi^2-x^3/Real.pi^3))/x =
      f x/x + 1/Real.pi + (x/Real.pi^2 + x^2/Real.pi^3) := by
    field_simp
    ring
  rw [hquot,show C*x^4/x = C*x^3 by field_simp] at he'
  have hpoly : 0 ≤ x/Real.pi^2+x^2/Real.pi^3 := by positivity
  have hbound : |f x/x+1/Real.pi| ≤ B*x := by
    calc
      |f x/x+1/Real.pi| = |(f x/x+1/Real.pi+(x/Real.pi^2+x^2/Real.pi^3)) -
          (x/Real.pi^2+x^2/Real.pi^3)| := by ring_nf
      _ ≤ |f x/x+1/Real.pi+(x/Real.pi^2+x^2/Real.pi^3)| + |x/Real.pi^2+x^2/Real.pi^3| :=
        abs_sub _ _
      _ ≤ C*x^3+(x/Real.pi^2+x^2/Real.pi^3) := by rw [abs_of_nonneg hpoly]; gcongr
      _ ≤ B*x := by
        have hx2 : x^2 ≤ x := by nlinarith only [mul_nonneg hx0.le (sub_nonneg.mpr hx1)]
        have hx3 : x^3 ≤ x := calc
          x^3 = x*x^2 := by ring
          _ ≤ x*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le hx1) hx0.le
          _ = x := mul_one _
        dsimp [B]
        have ht₃ := div_le_div_of_nonneg_right hx2 (by positivity : 0 ≤ Real.pi^3)
        have htC := mul_le_mul_of_nonneg_left hx3 hC.le
        linarith only [ht₃, htC, show (1/Real.pi^2)*x = x/Real.pi^2 by ring,
          show (1/Real.pi^3)*x = x/Real.pi^3 by ring]
  have hb : B*x ≤ 1/(2*Real.pi) := by
    have ht := (le_div_iff₀ (show 0 < 2*Real.pi*B by positivity)).mp hxsmall
    apply (le_div_iff₀ (show 0 < 2*Real.pi by positivity)).mpr
    convert ht using 1
    ring
  constructor
  · calc
      |f x/x| = |(f x/x+1/Real.pi)-1/Real.pi| := by ring_nf
      _ ≤ |f x/x+1/Real.pi| + |1/Real.pi| := abs_sub _ _
      _ ≤ B+1/Real.pi := by
        rw [abs_of_nonneg (by positivity : 0 ≤ 1/Real.pi)]
        linarith only [hbound,mul_le_of_le_one_right hB.le hx1]
  · have heq : 1/Real.pi = 2*(1/(2*Real.pi)) := by field_simp
    have hu := (abs_le.mp hbound).2
    linarith only [heq,hu,hb]

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.gapLocal23 {f : ℝ → ℝ} (hf : profile23 f) :
    Tendsto (gap23 f) (𝓝[>] (0:ℝ)) (𝓝 1) ∧ ∃ δ > (0:ℝ),
      ∀ t ∈ Ioc 0 δ, gap23 f t < 1 := by
  obtain ⟨D,hD,δ,hδ,hlocal⟩ := nearZero23 hf
  refine ⟨?_,δ,hδ,?_⟩
  · have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 δ := by
      have hright : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0 := self_mem_nhdsWithin
      have hleft : ∀ᶠ t in 𝓝[>] (0:ℝ), t < δ :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
      filter_upwards [hright,hleft] with t htr htl using ⟨htr,htl.le⟩
    have hs : ∀ᶠ t in 𝓝[>] (0:ℝ),
        ‖∫ x in (0:ℝ)..t, f x/x‖ ≤ D*|t| := by
      filter_upwards [ht] with t ht
      have hz : 0 ≤ t := ht.1.le
      simpa using (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := t) (C := D) (f := fun x => f x/x) (fun x hx => by
          rw [uIoc_of_le hz] at hx
          simpa only [Real.norm_eq_abs] using (hlocal x ⟨hx.1,hx.2.trans ht.2⟩).1))
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlinear : Tendsto (fun t : ℝ => D*|t|) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hid.abs
    have hintegral : Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..t, f x/x) (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero_norm' hs hlinear
    have hexp : Tendsto Real.exp (𝓝 0) (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt
    change Tendsto (fun t => Real.exp (∫ x in (0:ℝ)..t, f x/x)) (𝓝[>] 0) (𝓝 1)
    rw [← Real.exp_zero]
    exact hexp.comp hintegral
  · intro t ht
    have hInt := intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le (hf.1 t ht.1).1
      (intervalIntegrable_const (c := -(1/(2*Real.pi))))
      (fun x hx => (hlocal x ⟨hx.1,hx.2.le.trans ht.2⟩).2)
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hInt
    have hlt := hInt.trans_lt (mul_neg_of_pos_of_neg ht.1 (neg_neg_of_pos (by positivity)))
    simpa [gap23] using Real.exp_lt_exp.mpr hlt

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.impossiblePrinted23 {F : ℕ → ℝ → ℝ} (hmono : ∀ n, Monotone (F n)) :
    ¬ printedLimit23 F := by
  rintro ⟨f,hf,hlim⟩
  obtain ⟨hzero,δ,hδ,hlt⟩ := gapLocal23 hf
  let b := δ/2
  have hb : b ∈ Ioc 0 δ := ⟨by dsimp [b]; positivity,by dsimp [b]; linarith⟩
  have hcmp : ∀ᶠ t in 𝓝[>] (0:ℝ), gap23 f t ≤ gap23 f b := by
    have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0 := self_mem_nhdsWithin
    have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), t < b := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb.1)
    filter_upwards [hp,hsmall] with t ht htb
    exact le_of_tendsto_of_tendsto (hlim t ht) (hlim b hb.1)
      (Eventually.of_forall (fun n => hmono n htb.le))
  have hone := le_of_tendsto hzero hcmp
  exact (not_lt_of_ge hone) (hlt b hb)

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
abbrev MatrixAudit09060510LeastSingularReadback.AtomIndex24 (n : ℕ) := Fin n ⊕ ({ij : Fin n × Fin n // ij.1 < ij.2} × Bool)

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
def MatrixAudit09060510LeastSingularReadback.upper24 {n : ℕ} (ω : AtomIndex24 n → ℝ) (i j : Fin n) (h : i < j) : ℂ :=
  ⟨ω (.inr (⟨(i,j),h⟩,false)),ω (.inr (⟨(i,j),h⟩,true))⟩

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
noncomputable def MatrixAudit09060510LeastSingularReadback.matrix24 {n : ℕ} (ω : AtomIndex24 n → ℝ) :
    {A : Matrix (Fin n) (Fin n) ℂ // A.IsHermitian} := by
  let A : Matrix (Fin n) (Fin n) ℂ := fun i j =>
    if h : i < j then upper24 ω i j h
    else if h' : j < i then star (upper24 ω j i h') else (ω (.inl i):ℂ)
  refine ⟨A,Matrix.IsHermitian.ext ?_⟩
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [A,h,not_lt_of_ge h.le]
  · simp [A]
  · simp [A,h,not_lt_of_ge h.le]

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
noncomputable def MatrixAudit09060510LeastSingularReadback.law24 (diag atom : Measure ℝ) (n : ℕ) : Measure (AtomIndex24 n → ℝ) :=
  Measure.pi (fun i => match i with | .inl _ => diag | .inr _ => atom)

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
instance (diag atom : Measure ℝ) [IsProbabilityMeasure diag] [IsProbabilityMeasure atom]
    (n : ℕ) : IsProbabilityMeasure (law24 diag atom n) := by
  unfold law24
  let (i : AtomIndex24 n) : IsProbabilityMeasure (match i with | .inl _ => diag | .inr _ => atom) := by
    cases i <;> infer_instance
  infer_instance

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.lawIndependent24 (diag atom : Measure ℝ) [IsProbabilityMeasure diag]
    [IsProbabilityMeasure atom] (n : ℕ) :
    iIndepFun (fun i (ω : AtomIndex24 n → ℝ) => ω i) (law24 diag atom n) := by
  unfold law24
  let (i : AtomIndex24 n) : IsProbabilityMeasure (match i with | .inl _ => diag | .inr _ => atom) := by
    cases i <;> infer_instance
  exact iIndepFun_pi (fun _ => aemeasurable_id)

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.marginal24 (diag atom : Measure ℝ) [IsProbabilityMeasure diag]
    [IsProbabilityMeasure atom] {n : ℕ} (i : AtomIndex24 n) :
    (law24 diag atom n).map (fun ω => ω i) = (match i with | .inl _ => diag | .inr _ => atom) := by
  unfold law24
  let (j : AtomIndex24 n) : IsProbabilityMeasure (match j with | .inl _ => diag | .inr _ => atom) := by
    cases j <;> infer_instance
  exact (measurePreserving_eval _ i).map_eq

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
noncomputable def MatrixAudit09060510LeastSingularReadback.event24 (n : ℕ) (t : ℝ) : Set (AtomIndex24 n → ℝ) :=
  {ω | ∃ i : Fin n, |(matrix24 ω).property.eigenvalues i| ≤ t/(2*Real.sqrt n)}

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
noncomputable def MatrixAudit09060510LeastSingularReadback.cdf24 (diag atom : Measure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (law24 diag atom n).real (event24 n t)

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.cdfMono24 (diag atom : Measure ℝ) [IsProbabilityMeasure diag] [IsProbabilityMeasure atom]
    (n : ℕ) : Monotone (cdf24 diag atom n) := by
  intro a b hab
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨i,hi⟩
  exact ⟨i,hi.trans (div_le_div_of_nonneg_right hab (by positivity))⟩

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
def MatrixAudit09060510LeastSingularReadback.printedTheorem23 : Prop := printedLimit23 (cdf24 (gaussianReal 0 1) (gaussianReal 0 (1/2)))

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.refutePrintedTheorem23 : ¬ printedTheorem23 :=
  impossiblePrinted23 (cdfMono24 (gaussianReal 0 1) (gaussianReal 0 (1/2)))

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
def MatrixAudit09060510LeastSingularReadback.wignerAtoms24 (diag atom : Measure ℝ) : Prop :=
  Integrable id diag ∧ (∫ x, x ∂diag) = 0 ∧ Integrable (fun x => x^2) diag ∧
  (∫ x, x^2 ∂diag) = 1 ∧ Integrable id atom ∧ (∫ x, x ∂atom) = 0 ∧
  Integrable (fun x => x^2) atom ∧ (∫ x, x^2 ∂atom) = 1/2 ∧
  (∃ C > (0:ℝ), ∃ C' > (0:ℝ), ∀ t ≥ C',
    diag {x | |x| ≥ t^C} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
    atom {x | |x| ≥ t^C} ≤ ENNReal.ofReal (Real.exp (-t)))

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
def MatrixAudit09060510LeastSingularReadback.moments24 (atom : Measure ℝ) : Prop :=
  Integrable (fun x => x^3) atom ∧ (∫ x, x^3 ∂atom) = 0 ∧
  Integrable (fun x => x^4) atom ∧ (∫ x, x^4 ∂atom) = 3/4

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
noncomputable def MatrixAudit09060510LeastSingularReadback.threeRadius24 : ℝ := Real.sqrt (3/2)
open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
noncomputable def MatrixAudit09060510LeastSingularReadback.threeAtom24 : Measure ℝ :=
  (2/3:ℝ≥0) • Measure.dirac 0 + (1/6:ℝ≥0) • Measure.dirac threeRadius24 +
    (1/6:ℝ≥0) • Measure.dirac (-threeRadius24)

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
noncomputable def MatrixAudit09060510LeastSingularReadback.diagonal24 : Measure ℝ :=
  bernoulliMeasure 1 (-1) (⟨1/2,by norm_num,by norm_num⟩ : unitInterval)

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
instance : IsProbabilityMeasure threeAtom24 where
  measure_univ := by
    simp only [threeAtom24,add_apply,smul_apply,Measure.dirac_apply_of_mem (mem_univ _)]
    change (↑(2/3:ℝ≥0):ℝ≥0∞)*1+(↑(1/6:ℝ≥0):ℝ≥0∞)*1+(↑(1/6:ℝ≥0):ℝ≥0∞)*1 = 1
    simp only [mul_one]
    rw [← ENNReal.coe_add,← ENNReal.coe_add,← ENNReal.coe_one]
    congr 1
    norm_num

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
instance : IsProbabilityMeasure diagonal24 := by
  unfold diagonal24
  infer_instance

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.diracIntegrable24 (a : ℝ) (w : ℝ≥0) (f : ℝ → ℝ) :
    Integrable f (w • Measure.dirac a) := (integrable_dirac (by simp)).smul_measure_nnreal

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.threeIntegrable24 (f : ℝ → ℝ) : Integrable f threeAtom24 :=
  ((diracIntegrable24 _ _ f).add_measure (diracIntegrable24 _ _ f)).add_measure (diracIntegrable24 _ _ f)

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.threeIntegral24 (f : ℝ → ℝ) : (∫ x, f x ∂threeAtom24) =
    (2/3:ℝ)*f 0+(1/6:ℝ)*f threeRadius24+(1/6:ℝ)*f (-threeRadius24) := by
  unfold threeAtom24
  rw [integral_add_measure ((diracIntegrable24 _ _ f).add_measure (diracIntegrable24 _ _ f))
      (diracIntegrable24 _ _ f),integral_add_measure (diracIntegrable24 _ _ f) (diracIntegrable24 _ _ f)]
  simp only [integral_smul_nnreal_measure,integral_dirac]
  change (↑(2/3:ℝ≥0):ℝ)*f 0+(↑(1/6:ℝ≥0):ℝ)*f threeRadius24+
    (↑(1/6:ℝ≥0):ℝ)*f (-threeRadius24) = _
  norm_num

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.diagonalIntegral24 (f : ℝ → ℝ) : (∫ x, f x ∂diagonal24) =
    (1/2:ℝ)*f 1+(1/2:ℝ)*f (-1) := by
  rw [diagonal24,integral_bernoulliMeasure]
  norm_num [smul_eq_mul]

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.threeMoments24 : moments24 threeAtom24 := by
  have hsq : threeRadius24^2 = 3/2 := Real.sq_sqrt (by norm_num)
  refine ⟨threeIntegrable24 _,?_,threeIntegrable24 _,?_⟩
  · rw [threeIntegral24]
    ring
  · rw [threeIntegral24,show threeRadius24^4 = (threeRadius24^2)^2 by ring,
      show (-threeRadius24)^4 = (threeRadius24^2)^2 by ring,hsq]
    norm_num

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.threeModel24 : wignerAtoms24 diagonal24 threeAtom24 := by
  have hi (f : ℝ → ℝ) : Integrable f diagonal24 := integrable_bernoulliMeasure _ _ _ f
  have hsq : threeRadius24^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ threeRadius24 := Real.sqrt_nonneg _
  have hlt : threeRadius24 < 2 := by nlinarith only [hsq,hnonneg,sq_nonneg (threeRadius24-2)]
  refine ⟨hi _,?_,hi _,?_,threeIntegrable24 _,?_,threeIntegrable24 _,?_,1,zero_lt_one,2,by norm_num,?_⟩
  · rw [diagonalIntegral24]; norm_num
  · rw [diagonalIntegral24]; norm_num
  · rw [threeIntegral24]; ring
  · rw [threeIntegral24,neg_sq,hsq]; norm_num
  · intro t ht
    have ht1 : (1:ℝ) < t := (by norm_num : (1:ℝ)<2).trans_le ht
    have ht0 := zero_lt_one.trans ht1
    have htr := hlt.trans_le ht
    have hs : MeasurableSet {x : ℝ | |x| ≥ t ^ (1:ℝ)} := isClosed_le continuous_const continuous_abs |>.measurableSet
    rw [Real.rpow_one] at hs ⊢
    constructor
    · simp [diagonal24,bernoulliMeasure_def,hs,not_le_of_gt ht1]
    · simp [threeAtom24,hs,not_le_of_gt ht0,not_le_of_gt htr,abs_of_nonneg hnonneg]

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.nonGaussianDiagonal24 : diagonal24 ≠ gaussianReal 0 1 := by
  have hz : gaussianReal 0 1 {(1:ℝ)} = 0 := by
    apply gaussianReal_absolutelyContinuous 0 (by norm_num : (1:ℝ≥0) ≠ 0)
    simp
  have hp : diagonal24 {(1:ℝ)} ≠ 0 := by
    rw [diagonal24,bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by norm_num : (-1:ℝ) ∉ ({1}:Set ℝ))]
    change (↑(1/2:ℝ≥0):ℝ≥0∞) ≠ 0
    exact_mod_cast (show (1/2:ℝ≥0) ≠ 0 by norm_num)
  intro h
  exact hp (h ▸ hz)


open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
def MatrixAudit09060510LeastSingularReadback.printedCorollary24 : Prop :=
  ∀ (diag atom : Measure ℝ) [IsProbabilityMeasure diag] [IsProbabilityMeasure atom],
    wignerAtoms24 diag atom → moments24 atom →
      (diag ≠ gaussianReal 0 1 ∨ atom ≠ gaussianReal 0 (1/2)) → printedLimit23 (cdf24 diag atom)

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.refutePrintedCorollary24 : ¬ printedCorollary24 := by
  intro h
  exact impossiblePrinted23 (cdfMono24 diagonal24 threeAtom24)
    (h diagonal24 threeAtom24 threeModel24 threeMoments24 (Or.inl nonGaussianDiagonal24))


open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.remark25FromCorrectedCDF {cdf : ℕ → ℝ → ℝ} {singular : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : profile23 f) (hbound : ∀ n t, 0 < t → singular n ≤ cdf n t)
    (hnonneg : ∀ n, 0 ≤ singular n) (hcdf : ∀ t > (0:ℝ),
      Tendsto (fun n => cdf n t) atTop (𝓝 (1-gap23 f t))) :
    Tendsto (fun n => 1-singular n) atTop (𝓝 1) := by
  have hf0 : Tendsto (fun t => 1-gap23 f t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hone : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
    simpa only [sub_self] using hone.sub (gapLocal23 hf).1
  have hsing : Tendsto singular atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall := Metric.tendsto_nhds.mp hf0 (ε/2) (by positivity)
    have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0 := self_mem_nhdsWithin
    obtain ⟨t,ht,htε⟩ := (hpos.and hsmall).exists
    have hclose := Metric.tendsto_nhds.mp (hcdf t ht) (ε/2) (by positivity)
    filter_upwards [hclose] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hnonneg n)]
    have ha := (abs_lt.mp (by simpa [Real.dist_eq] using htε)).2
    have hb := (abs_lt.mp (by simpa [Real.dist_eq] using hn)).2
    linarith only [ha,hb,hbound n t ht]
  have hone : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [sub_zero] using hone.sub hsing

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.matrixContinuous24 (n : ℕ) :
    Continuous (fun ω : AtomIndex24 n → ℝ => (matrix24 ω).1) := by
  have hupper (i j : Fin n) (h : i < j) : Continuous (fun ω => upper24 ω i j h) := by
    have eq : (fun ω => upper24 ω i j h) =
        fun ω => (ω (.inr (⟨(i,j),h⟩,false)):ℂ) + (ω (.inr (⟨(i,j),h⟩,true)):ℂ)*Complex.I := by
      funext ω
      apply Complex.ext <;> simp [upper24,Complex.mul_re,Complex.mul_im]
    rw [eq]
    fun_prop
  apply continuous_matrix
  intro i j
  simp only [matrix24]
  split_ifs with h h'
  · exact hupper i j h
  · exact Complex.continuous_conj.comp (hupper j i h')
  · exact Complex.continuous_ofReal.comp (continuous_apply _)

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.zeroEvent24 (n : ℕ) :
    event24 n 0 = {ω | (matrix24 ω).1.det = 0} := by
  ext ω
  simp only [mem_ofPred_eq,(matrix24 ω).property.det_eq_prod_eigenvalues,Finset.prod_eq_zero_iff,
    Finset.mem_univ,true_and]
  simp [event24,abs_nonpos_iff]

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
theorem MatrixAudit09060510LeastSingularReadback.remark25Invertible24 (diag atom : Measure ℝ) [IsProbabilityMeasure diag]
    [IsProbabilityMeasure atom] {f : ℝ → ℝ} (hf : profile23 f)
    (hCorrected : ∀ t > (0:ℝ), Tendsto (fun n => cdf24 diag atom n t) atTop (𝓝 (1-gap23 f t))) :
    Tendsto (fun n => (law24 diag atom n).real {ω | IsUnit (matrix24 ω).1}) atTop (𝓝 1) := by
  refine (remark25FromCorrectedCDF hf (fun n t ht => cdfMono24 diag atom n ht.le)
    (fun _ => measureReal_nonneg) hCorrected).congr' (Eventually.of_forall (fun n => ?_))
  have hinv : {ω | IsUnit (matrix24 ω).1} = (event24 n 0)ᶜ := by
    rw [zeroEvent24]
    ext ω
    simp [Matrix.isUnit_iff_isUnit_det]
  have hMeas : MeasurableSet (event24 n 0) := by
    rw [zeroEvent24]
    exact (measurableSet_singleton 0).preimage (matrixContinuous24 n).matrix_det.measurable
  change 1-cdf24 diag atom n 0 = (law24 diag atom n).real {ω | IsUnit (matrix24 ω).1}
  rw [hinv,measureReal_compl hMeas,probReal_univ]
  rfl




open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
abbrev MatrixGapCorrelationReadback09060510.Coordinates (n : ℕ) := Fin n → ℝ

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.PrintedNeighborDomain (n : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ j : Fin n, j.val + 1 = i + 1

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.printedGapEndpointImpossible {n : ℕ} (hn : 0 < n) : ¬ PrintedNeighborDomain n := by
  intro h
  obtain ⟨j,hj⟩ := h n hn le_rfl
  have := j.isLt
  omega

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.printedGapDomainsNotEventually : ¬ (∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n) := by
  intro h
  obtain ⟨n₀,h₀⟩ := Filter.eventually_atTop.mp h
  exact printedGapEndpointImpossible (Nat.zero_lt_succ _) (h₀ (n₀+1) (by omega))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.PrintedEdgeDimension (k : ℕ) : Prop :=
  Nonempty (Fin (k+1) ≃ Fin k)

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.printedEdgeDimensionImpossible (k : ℕ) : ¬ PrintedEdgeDimension k := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e
  simp at h

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.sineKernel (x y : ℝ) : ℝ :=
  Real.sinc (Real.pi * (x-y))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedEquation6 : Prop :=
  Continuous (fun z : ℝ × ℝ => sineKernel z.1 z.2) ∧
    (∀ x y : ℝ, x ≠ y → sineKernel x y = Real.sin (Real.pi*(x-y))/(Real.pi*(x-y))) ∧
    ∀ x, sineKernel x x = 1

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.prove_printedEquation6 : printedEquation6 := by
  refine ⟨Real.continuous_sinc.comp (continuous_const.mul (continuous_fst.sub continuous_snd)), ?_, ?_⟩
  · intro x y hxy
    simp [sineKernel, Real.sinc, Real.pi_ne_zero, sub_ne_zero.mpr hxy]
  · intro x
    simp [sineKernel, Real.sinc]

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.sineDeterminant {k : ℕ} (x : Coordinates k) : ℝ :=
  Matrix.det (fun i j => sineKernel (x i) (x j))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.sineFredholm (s : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ)^m / (m.factorial : ℝ) *
    ∫ x : Coordinates m in Set.pi Set.univ (fun _ => Set.Ioo 0 s), sineDeterminant x

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.gaudinDensity : ℝ → ℝ := deriv (deriv sineFredholm)

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.gaudinDistribution (s : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, gaudinDensity x

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.adjacentCount {n : ℕ} (x : Coordinates n) (ok : ℝ → ℝ → Prop) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter (fun i =>
    ∃ j : Fin n, j.val = i.val+1 ∧ ok (x i) (x j))).card

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.globalGapWithValidEndpoint {n : ℕ} (s : ℝ) (x : Coordinates n) : ℝ :=
  (adjacentCount x (fun a b => b-a ≤ s) : ℝ) / n

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.localGapWithValidEndpoint {n : ℕ} (s u width : ℝ) (x : Coordinates n) : ℝ :=
  (adjacentCount x (fun a b => b-a ≤ s / semicircle u ∧
    |a - n*u| ≤ width / semicircle u) : ℝ) / width

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.johanssonGapCount {n : ℕ} (s u width : ℝ) (x : Coordinates n) : ℝ :=
  (adjacentCount x (fun a b => b-a ≤ s / semicircle u ∧
    |a - n*u| ≤ width / semicircle u) : ℝ) / (2*width)

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.localGapFactor {n : ℕ} (s u width : ℝ) (x : Coordinates n) :
    localGapWithValidEndpoint s u width x = 2 * johanssonGapCount s u width x := by
  unfold localGapWithValidEndpoint johanssonGapCount
  by_cases h : width = 0
  · simp [h]
  · field_simp

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.localGapExpectedFactor {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (X : Ω → Coordinates n) (s u width : ℝ) :
    (∫ ω, localGapWithValidEndpoint s u width (X ω) ∂P) =
      2 * (∫ ω, johanssonGapCount s u width (X ω) ∂P) := by
  simp_rw [localGapFactor, integral_const_mul]

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.gaudinWindowInCoarseCoordinates (n : ℕ) (hn : 0 < n) (s rho width u x y : ℝ) :
    ((n : ℝ)*y-n*x ≤ s/rho ∧ |(n : ℝ)*x-n*u| ≤ width/rho) ↔
      (y-x ≤ s/((n : ℝ)*rho) ∧ |x-u| ≤ width/((n : ℝ)*rho)) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : (n : ℝ)*y-n*x = (y-x)*n := by ring
  have hc : |(n : ℝ)*x-n*u| = |x-u| * n := by
    rw [← mul_sub, abs_mul, abs_of_pos hp, mul_comm]
  rw [hg, hc, ← le_div_iff₀ hp, ← le_div_iff₀ hp]
  simp only [div_div, mul_comm rho (n : ℝ)]

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.vanishingLastEndpointTerm (l e : ℕ → ℝ) (hl : Tendsto l atTop atTop)
    (he : ∀ n, 0 ≤ e n ∧ e n ≤ 1) : Tendsto (fun n => e n/l n) atTop (𝓝 0) := by
  have hl₀ : ∀ᶠ n in atTop, (0 : ℝ) ≤ l n := hl.eventually_ge_atTop 0
  apply squeeze_zero' _ _ hl.inv_tendsto_atTop
  · filter_upwards [hl₀] with n hn using div_nonneg (he n).1 hn
  · filter_upwards [hl₀] with n hn
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (he n).2 (inv_nonneg.mpr hn)

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.localGapFactorIncompatibleAtPositiveLimit {q : ℕ → ℝ} {G : ℝ} (hG : 0 < G)
    (h : Tendsto q atTop (𝓝 G)) : ¬ Tendsto (fun n => 2*q n) atTop (𝓝 G) := by
  intro h'
  have he := tendsto_nhds_unique h' (tendsto_const_nhds.mul h)
  linarith

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.sortedEigenvalues {n : ℕ} (A : HMatrix n) : Coordinates n :=
  fun i => TVRandomMatrices.eigenvalue A i

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.WidthSequence (l : ℕ → ℝ) : Prop :=
  Tendsto l atTop atTop ∧ Tendsto (fun n => l n / n) atTop (𝓝 0)

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
lemma MatrixGapCorrelationReadback09060510.squareRootWidth : WidthSequence (fun n => (n : ℝ)^((1/2 : ℝ))) := by
  have hpos : (0 : ℝ) < 1/2 := by norm_num
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨(tendsto_rpow_atTop hpos).comp hcast, ?_⟩
  have hneg := (tendsto_rpow_neg_atTop hpos).comp hcast
  apply hneg.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  change (n : ℝ)^(-(1/2 : ℝ)) = (n : ℝ)^((1/2 : ℝ)) / (n : ℝ)
  calc
    _ = (n : ℝ)^((1/2 : ℝ)-1) := by norm_num
    _ = (n : ℝ)^((1/2 : ℝ)) / (n : ℝ)^(1 : ℝ) := Real.rpow_sub hn' _ _
    _ = _ := by rw [Real.rpow_one]

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.equation5AfterEndpoint {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ∀ n, Ω → HMatrix n) : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    Tendsto (fun n => ∫ ω, globalGapWithValidEndpoint s (sortedEigenvalues (fine (M n ω))) ∂P)
      atTop (𝓝 (gaudinDistribution s))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.equation8AfterEndpoint {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ∀ n, Ω → HMatrix n) : Prop :=
  ∀ (u s : ℝ) (l : ℕ → ℝ), -2 < u → u < 2 → 0 ≤ s → WidthSequence l →
    Tendsto (fun n => ∫ ω, localGapWithValidEndpoint s u (l n)
        (sortedEigenvalues (fine (M n ω))) ∂P) atTop (𝓝 (gaudinDistribution s))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.CitedLocalGapLimit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ∀ n, Ω → HMatrix n) (u s : ℝ) (l : ℕ → ℝ) : Prop :=
  Tendsto (fun n => ∫ ω, johanssonGapCount s u (l n)
      (sortedEigenvalues (fine (M n ω))) ∂P) atTop (𝓝 (gaudinDistribution s))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.equation8IncompatibleWithCitedLimit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ∀ n, Ω → HMatrix n) (u s : ℝ) (l : ℕ → ℝ) (hu₁ : -2 < u) (hu₂ : u < 2)
    (hs : 0 ≤ s) (hl : WidthSequence l) (hG : 0 < gaudinDistribution s)
    (hcited : CitedLocalGapLimit P M u s l) : ¬ equation8AfterEndpoint P M := by
  intro h
  have hf := h u s l hu₁ hu₂ hs hl
  simp_rw [localGapExpectedFactor] at hf
  exact localGapFactorIncompatibleAtPositiveLimit hG hcited hf

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedEquation5 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n),
    (∀ n, GUE P (M n)) →
    (∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n) ∧ equation5AfterEndpoint P M

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedEquation7 : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (x : Coordinates n), StrictMono x →
    ∀ (s u : ℝ) (l : ℕ → ℝ), WidthSequence l →
    PrintedNeighborDomain n ∧
      localGapWithValidEndpoint s u (l n) x =
        (adjacentCount x (fun a b => b-a ≤ s / semicircle u ∧
          |a-n*u| ≤ l n / semicircle u) : ℝ) / l n

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.refute_printedEquation7 : ¬ printedEquation7 := by
  intro h
  let x : Coordinates 2 := fun j => j.val
  have hx : StrictMono x := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from hij)
  have hspec := h 2 (by decide) x hx 1 0 _ squareRootWidth
  exact printedGapEndpointImpossible (by decide : 0 < 2) hspec.1

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedEquation8 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n),
    (∀ n, GUE P (M n)) →
    (∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n) ∧ equation8AfterEndpoint P M

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.printedEquations5and8IncompatibleWithSpectrum
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n)
    (hG : ∀ n, GUE P (M n)) : ¬ printedEquation5 ∧ ¬ printedEquation8 :=
  ⟨fun h => printedGapDomainsNotEventually (h Ω P M hG).1,
    fun h => printedGapDomainsNotEventually (h Ω P M hG).1⟩

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.SymmetricAtom (μ : Measure ℝ) : Prop := Measure.map (fun x : ℝ => -x) μ = μ

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.ThreeSupportPoints (μ : Measure ℝ) : Prop :=
  ∃ a b c : ℝ, a ∈ μ.support ∧ b ∈ μ.support ∧ c ∈ μ.support ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.ThirdMomentZero (μ : Measure ℝ) : Prop := (∫ x : ℝ, x^3 ∂μ) = 0

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.upperEdge {n : ℕ} (k : ℕ) (A : HMatrix n) : Coordinates (k+1) :=
  fun i => if hn : k < n then
    (TVRandomMatrices.eigenvalue (coarse A) ⟨n-1-i.val, by omega⟩ - 2) *
      (n : ℝ)^((2/3 : ℝ)) else 0

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.lowerEdge {n : ℕ} (k : ℕ) (A : HMatrix n) : Coordinates k :=
  fun i => if hn : k ≤ n then
    (-TVRandomMatrices.eigenvalue (coarse A) ⟨i.val, by omega⟩ - 2) *
      (n : ℝ)^((2/3 : ℝ)) else 0

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.SameWeakLimit {k : ℕ} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) (X : ℕ → Ω → Coordinates k) (Y : ℕ → Ξ → Coordinates k) : Prop :=
  ∃ limit : Measure (Coordinates k), IsProbabilityMeasure limit ∧
  ∀ f : Coordinates k → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
    Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (𝓝 (∫ x, f x ∂limit)) ∧
    Tendsto (fun n => ∫ ξ, f (Y n ξ) ∂Q) atTop (𝓝 (∫ x, f x ∂limit))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.theorem7ListedWeakLaws : Prop :=
  ∀ (k : ℕ), 0 < k →
  ∀ (Ω Ξ : Type) [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : Measure Ω) (Q : Measure Ξ)
    (M : ∀ n, Ω → HMatrix n) (G : ∀ n, Ξ → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner P (M n) off diag) → (∀ n, GUE Q (G n)) → SymmetricAtom off →
    SameWeakLimit P Q (fun n ω => upperEdge k (M n ω)) (fun n ξ => upperEdge k (G n ξ)) ∧
    SameWeakLimit P Q (fun n ω => lowerEdge k (M n ω)) (fun n ξ => lowerEdge k (G n ξ))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedTheorem7 : Prop :=
  (∀ k : ℕ, 0 < k → PrintedEdgeDimension k) ∧ theorem7ListedWeakLaws

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.refute_printedTheorem7Dimension : ¬ printedTheorem7 := by
  intro h
  exact printedEdgeDimensionImpossible 1 (h.1 1 (by decide))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.vandermondeSquared {n : ℕ} (x : Coordinates n) : ℝ := by
  classical
  exact ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), |x i-x j|^2

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.ginibreFormula {n : ℕ} (Z : ℝ) (x : Coordinates n) : ℝ :=
  (n : ℝ)^(-(n : ℝ)/2)/Z * vandermondeSquared x *
    Real.exp (-(∑ i, (x i)^2)/(2*n))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.SymmetricSpectralDensity {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → HMatrix n) (rho : Coordinates n → ℝ) : Prop :=
  Measurable rho ∧ (∀ x, 0 ≤ rho x) ∧
  (∀ (x : Coordinates n) (e : Equiv.Perm (Fin n)), rho (fun j => x (e j)) = rho x) ∧
  Measure.map (fun ω => sortedEigenvalues (fine (M ω))) P =
    (volume.withDensity (fun x => ENNReal.ofReal ((n.factorial : ℝ) * rho x))).restrict
      {x | Monotone x}

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedEquation9 : Prop :=
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → HMatrix n),
    GUE P M → ∃ Z : ℝ, 0 < Z ∧ SymmetricSpectralDensity P M (ginibreFormula Z)

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.mergeCoords {k n : ℕ} (hk : k ≤ n) (x : Coordinates k) (y : Coordinates (n-k)) : Coordinates n :=
  fun j => if hj : j.val < k then x ⟨j.val,hj⟩ else y ⟨j.val-k,by omega⟩

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.correlationDensity {k n : ℕ} (rho : Coordinates n → ℝ)
    (x : Coordinates k) : ℝ :=
  if hk : k ≤ n then (n.factorial : ℝ)/((n-k).factorial : ℝ) *
    ∫ y : Coordinates (n-k), rho (mergeCoords hk x y)
  else 0

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.HermiteNormalization (h : ℕ → Polynomial ℝ) : Prop :=
  (∀ j, (h j).natDegree = j) ∧
  ∀ i j : ℕ,
    (∫ x : ℝ, (h i).eval x * (h j).eval x * Real.exp (-x^2)) = if i = j then 1 else 0

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.hermiteKernel (n : ℕ) (h : ℕ → Polynomial ℝ) (x y : ℝ) : ℝ :=
  (Real.sqrt (2*n))⁻¹ * Real.exp (-(x^2+y^2)/(4*n)) *
    ∑ j ∈ Finset.range n, (h j).eval (x/Real.sqrt (2*n)) * (h j).eval (y/Real.sqrt (2*n))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedEquation10 : Prop :=
  ∀ (n k : ℕ) (_ : 0 < k) (_ : k ≤ n) (Z : ℝ) (h : ℕ → Polynomial ℝ),
    0 < Z → (∫ x : Coordinates n, ginibreFormula Z x) = 1 → HermiteNormalization h →
    ∀ x : Coordinates k, correlationDensity (ginibreFormula (n := n) Z) x =
      Matrix.det (fun i j => hermiteKernel n h (x i) (x j))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.GinibrePartition (Z : ℕ → ℝ) : Prop :=
  ∀ n, 0 < Z n ∧ (∫ x : Coordinates n, ginibreFormula (Z n) x) = 1

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedEquation11 : Prop :=
  ∀ Z : ℕ → ℝ, GinibrePartition Z →
    ∀ (k : ℕ) (u : ℝ) (x : Coordinates k), 0 < k → -2 < u → u < 2 →
    Tendsto (fun n => (semicircle u ^ k)⁻¹ *
      correlationDensity (ginibreFormula (n := n) (Z n)) (fun j => n*u+x j/semicircle u))
      atTop (𝓝 (sineDeterminant x))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedEquation12 (rho : ∀ n, Coordinates n → ℝ) : Prop :=
  ∀ (k : ℕ) (u : ℝ) (f : Coordinates k → ℝ), 0 < k → -2 < u → u < 2 →
    Continuous f → HasCompactSupport f →
    Tendsto (fun n => (semicircle u ^ k)⁻¹ *
      ∫ x : Coordinates k, f x * correlationDensity (rho n) (fun j => n*u+x j/semicircle u))
      atTop (𝓝 (∫ x : Coordinates k, f x * sineDeterminant x))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.weakCorrelationStatistic {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {n k : ℕ} (M : Ω → HMatrix n) (u : ℝ) (f : Coordinates k → ℝ) : ℝ := by
  classical
  exact ∫ ω, ∑ e : Fin k ↪ Fin n,
    f (fun j => semicircle u * (TVRandomMatrices.eigenvalue (fine (M ω)) (e j)-n*u)) ∂P

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.WeakCorrelationByDistinctIndices {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ∀ n, Ω → HMatrix n) : Prop :=
  ∀ (k : ℕ) (u : ℝ) (f : Coordinates k → ℝ), 0 < k → -2 < u → u < 2 →
    Continuous f → HasCompactSupport f →
    Tendsto (fun n => weakCorrelationStatistic P (M n) u f) atTop
      (𝓝 (∫ x : Coordinates k, f x * sineDeterminant x))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.invariantEnsembleFormula {n : ℕ} (V : Coordinates n → ℝ)
    (normalizer : ℝ) (x : Coordinates n) : ℝ :=
  normalizer * vandermondeSquared x * Real.exp (-V x)

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedEquation13 {n : ℕ} (V : Coordinates n → ℝ)
    (rho : Coordinates n → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ (∫ x, rho x) = 1 ∧ ∀ x, rho x = invariantEnsembleFormula V C x

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.quadraticPotentialRequiresScaling {C Z : ℝ} (hC : 0 < C) :
    ¬ ∀ x : Coordinates 1, invariantEnsembleFormula (fun y => ∑ j, (y j)^2) C x =
      ginibreFormula Z x := by
  intro h
  have hv (y : Coordinates 1) : vandermondeSquared y = 1 := by
    classical
    unfold vandermondeSquared
    rw [Fin.prod_univ_one]
    have hset : (Finset.univ.filter (fun j : Fin 1 => (0 : Fin 1) < j)) = ∅ := by decide
    rw [hset, Finset.prod_empty]
  have hZero := h (fun _ => 0)
  have hOne := h (fun _ => 1)
  have hScale : C = 1/Z := by
    simpa [invariantEnsembleFormula, ginibreFormula, hv, Fin.sum_univ_one] using hZero
  have hExp : C * Real.exp (-1) = (1/Z) * Real.exp (-(1/2 : ℝ)) := by
    rw [show (-(1/2 : ℝ)) = (-1 : ℝ)/2 by ring, one_div]
    simpa [invariantEnsembleFormula, ginibreFormula, hv, Fin.sum_univ_one] using hOne
  rw [← hScale] at hExp
  have hArgs := Real.exp_injective (mul_left_cancel₀ hC.ne' hExp)
  norm_num at hArgs

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.JohanssonFamily {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n) : Prop :=
  ∃ (t : ℝ) (W G : ∀ n, Ω → HMatrix n) (off diag : Measure ℝ),
    0 < t ∧ t ≤ 1 ∧ (∀ n, Wigner P (W n) off diag ∧ GUE P (G n) ∧
      IndepFun (fun ω i j => (W n ω).val i j) (fun ω i j => (G n ω).val i j) P) ∧
    ∀ n ω, (M n ω).val = Real.sqrt (1-t) • (W n ω).val + Real.sqrt t • (G n ω).val

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedTheorem8 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n),
    JohanssonFamily P M →
    (∃ rho : ∀ n, Coordinates n → ℝ, (∀ n, SymmetricSpectralDensity P (M n) (rho n)) ∧
      printedEquation12 rho) ∧
    (∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n) ∧ equation8AfterEndpoint P M ∧ equation5AfterEndpoint P M

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedTheorem9 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner P (M n) off diag) → ThreeSupportPoints off →
    ((∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n) ∧ equation5AfterEndpoint P M) ∧
    (ThirdMomentZero off → (∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n) ∧ equation8AfterEndpoint P M)

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedTheorem11DensityReading : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner P (M n) off diag) → ThreeSupportPoints off → ThirdMomentZero off →
    ∃ rho : ∀ n, Coordinates n → ℝ, (∀ n, SymmetricSpectralDensity P (M n) (rho n)) ∧
      printedEquation12 rho

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
def MatrixGapCorrelationReadback09060510.printedTheorem11 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner P (M n) off diag) → ThreeSupportPoints off → ThirdMomentZero off →
    WeakCorrelationByDistinctIndices P M

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.atomic_law_has_no_density {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    {P ref : Measure α} [NullSingletonClass ref] {x : α} (hx : P {x} ≠ 0) :
    ¬ ∃ f : α → ℝ≥0∞, P = ref.withDensity f := by
  rintro ⟨f,rfl⟩
  apply hx
  rw [withDensity_apply f (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ (measure_singleton x)

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
theorem MatrixGapCorrelationReadback09060510.countably_supported_law_has_no_density {α : Type} [MeasurableSpace α]
    [MeasurableSingletonClass α] {P ref : Measure α} [NullSingletonClass ref] {s : Set α}
    (hs : s.Countable) (hP : P s ≠ 0) : ¬ ∃ f : α → ℝ≥0∞, P = ref.withDensity f := by
  rintro ⟨f,rfl⟩
  apply hP
  rw [withDensity_apply f hs.measurableSet]
  exact setLIntegral_measure_zero _ _ (hs.measure_zero ref)





open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.hermiteScale10 (n : ℕ) : ℝ := Real.sqrt (2*n)

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.hermiteScalePos10 {n : ℕ} (hn : 0 < n) : 0 < hermiteScale10 n := by
  unfold hermiteScale10
  positivity

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.hermiteFeature10 (n : ℕ) (h : ℕ → Polynomial ℝ)
    (i : Fin n) (x : ℝ) : ℝ :=
  (Real.sqrt (hermiteScale10 n))⁻¹ * (h i.val).eval (x/hermiteScale10 n) *
    Real.exp (-(x/hermiteScale10 n)^2/2)

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.continuousHermiteFeature10 (n : ℕ) (h : ℕ → Polynomial ℝ) (i : Fin n) :
    Continuous (hermiteFeature10 n h i) := by
  unfold hermiteFeature10
  fun_prop

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.hermiteFeatureProduct10 {n : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ)
    (i j : Fin n) (x y : ℝ) :
    hermiteFeature10 n h i x * hermiteFeature10 n h j y =
      (hermiteScale10 n)⁻¹ * ((h i.val).eval (x/hermiteScale10 n)) *
        ((h j.val).eval (y/hermiteScale10 n)) *
        Real.exp (-((x/hermiteScale10 n)^2+(y/hermiteScale10 n)^2)/2) := by
  let s := hermiteScale10 n
  have hs : 0 < s := hermiteScalePos10 hn
  have hq : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ = s⁻¹ := by
    rw [← mul_inv,Real.mul_self_sqrt hs.le]
  unfold hermiteFeature10
  change (Real.sqrt s)⁻¹ * (h i.val).eval (x/s) * Real.exp (-(x/s)^2/2) *
    ((Real.sqrt s)⁻¹ * (h j.val).eval (y/s) * Real.exp (-(y/s)^2/2)) =
    s⁻¹ * (h i.val).eval (x/s) * (h j.val).eval (y/s) *
      Real.exp (-((x/s)^2+(y/s)^2)/2)
  rw [show -((x/s)^2+(y/s)^2)/2 = -(x/s)^2/2 + -(y/s)^2/2 by ring,Real.exp_add,← hq]
  ring

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.hermiteFeatureOrthonormal10 {n : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ)
    (hh : HermiteNormalization h) (i j : Fin n) :
    (∫ x, hermiteFeature10 n h i x * hermiteFeature10 n h j x) = if i=j then 1 else 0 := by
  let s := hermiteScale10 n
  have hs : 0 < s := hermiteScalePos10 hn
  let p (x : ℝ) := (h i.val).eval x * (h j.val).eval x * Real.exp (-x^2)
  have hp : (∫ x, p x) = if i=j then 1 else 0 := by
    simpa [p,Fin.ext_iff] using hh.2 i.val j.val
  have he (x : ℝ) : hermiteFeature10 n h i x * hermiteFeature10 n h j x = s⁻¹ * p (x/s) := by
    rw [hermiteFeatureProduct10 hn]
    change s⁻¹ * (h i.val).eval (x/s) * (h j.val).eval (x/s) *
      Real.exp (-((x/s)^2+(x/s)^2)/2) =
      s⁻¹ * ((h i.val).eval (x/s) * (h j.val).eval (x/s) * Real.exp (-(x/s)^2))
    rw [show -((x/s)^2+(x/s)^2)/2 = -(x/s)^2 by ring]
    ring
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_div p s,abs_of_pos hs,smul_eq_mul,
    ← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  exact hp

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.integrableFeatureProduct10 {n : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ)
    (hh : HermiteNormalization h) (i j : Fin n) :
    Integrable (fun x => hermiteFeature10 n h i x * hermiteFeature10 n h j x) := by
  have hSquare (i : Fin n) : Integrable (fun x => hermiteFeature10 n h i x ^ 2) := by
    by_contra he
    have hi := hermiteFeatureOrthonormal10 hn h hh i i
    simp only [if_pos rfl,← pow_two,integral_undef he] at hi
    exact zero_ne_one hi
  let a := hermiteFeature10 n h i
  let b := hermiteFeature10 n h j
  have hDom : Integrable (fun x => (a x ^ 2 + b x ^ 2)/2) :=
    ((hSquare i).add (hSquare j)).div_const 2
  apply hDom.mono' ((continuousHermiteFeature10 n h i).mul
    (continuousHermiteFeature10 n h j)).aestronglyMeasurable
  filter_upwards with x
  change ‖a x * b x‖ ≤ (a x ^ 2+b x ^ 2)/2
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a x+b x)],by nlinarith [sq_nonneg (a x-b x)]⟩

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.hermiteKernelFeatures10 {n : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ) (x y : ℝ) :
    hermiteKernel n h x y = ∑ i : Fin n, hermiteFeature10 n h i x * hermiteFeature10 n h i y := by
  let s := hermiteScale10 n
  have hs : 0 < s := hermiteScalePos10 hn
  have hSq : s^2 = (2*n : ℝ) := Real.sq_sqrt (by positivity)
  have he : -((x/s)^2+(y/s)^2)/2 = -(x^2+y^2)/(4*n) := by
    rw [div_pow,div_pow,hSq]
    field_simp
    <;> ring
  simp_rw [hermiteFeatureProduct10 hn,show hermiteScale10 n = s from rfl,he]
  unfold hermiteKernel
  rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change s⁻¹ * Real.exp (-(x^2+y^2)/(4*n)) *
    ((h j).eval (x/s) * (h j).eval (y/s)) =
    s⁻¹ * (h j).eval (x/s) * (h j).eval (y/s) * Real.exp (-(x^2+y^2)/(4*n))
  ring

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.hermiteKernelReproduces10 {n : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ)
    (hh : HermiteNormalization h) (x y : ℝ) :
    (∫ z, hermiteKernel n h x z * hermiteKernel n h z y) = hermiteKernel n h x y := by
  classical
  simp_rw [hermiteKernelFeatures10 hn]
  let f := hermiteFeature10 n h
  change (∫ z, (∑ i : Fin n, f i x*f i z) * (∑ j : Fin n, f j z*f j y)) =
    ∑ i : Fin n, f i x*f i y
  have he (z : ℝ) :
      (∑ i : Fin n, f i x*f i z) * (∑ j : Fin n, f j z*f j y) =
        ∑ i : Fin n, ∑ j : Fin n, (f i x*f j y)*(f i z*f j z) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (integrableFeatureProduct10 hn h hh i j).const_mul _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (integrableFeatureProduct10 hn h hh i j).const_mul _)]
  simp_rw [integral_const_mul,hermiteFeatureOrthonormal10 hn h hh,mul_ite,mul_one,mul_zero]
  simp [Finset.sum_ite_eq']

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.border10 {ι : Type*} (A : Matrix ι ι ℝ) (u v : ι → ℝ) (d : ℝ) :
    Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks A (fun i _ => u i) (fun _ j => v j) (fun _ _ => d)

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.detBorderInvertible10 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u v : ι → ℝ) (d : ℝ) (hA : IsUnit A.det) :
    (border10 A u v d).det = d*A.det - v ⬝ᵥ (A.adjugate *ᵥ u) := by
  letI : Invertible A := A.invertibleOfIsUnitDet hA
  let B : Matrix ι (Fin 1) ℝ := fun i _ => u i
  let C : Matrix (Fin 1) ι ℝ := fun _ j => v j
  let D : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => d
  have he : (border10 A u v d).det = A.det * (D-C*⅟A*B).det := by
    change (Matrix.fromBlocks A B C D).det = A.det * (D-C*⅟A*B).det
    convert Matrix.det_fromBlocks₁₁ A B C D using 2
  rw [he]
  have hD : (D-C*⅟A*B).det = (D-C*⅟A*B) 0 0 := Matrix.det_unique _
  rw [hD]
  have hm : (C * ⅟A * B) 0 0 = v ⬝ᵥ (⅟A *ᵥ u) := by
    rw [Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
  change A.det*(d - (C*⅟A*B) 0 0) = _
  rw [hm]
  rw [Matrix.invOf_eq_nonsing_inv,mul_sub]
  have hCramer := A.det_smul_inv_mulVec_eq_cramer u hA
  rw [Matrix.cramer_eq_adjugate_mulVec] at hCramer
  rw [← hCramer,dotProduct_smul,smul_eq_mul,mul_comm A.det d]

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.detBorder10 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u v : ι → ℝ) (d : ℝ) (hA : A.PosSemidef) :
    (border10 A u v d).det = d*A.det - v ⬝ᵥ (A.adjugate *ᵥ u) := by
  let e (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
  let M (n : ℕ) := A + e n • (1 : Matrix ι ι ℝ)
  have hE : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hM : Tendsto M atTop (𝓝 A) := by
    have hC : Tendsto (fun _ : ℕ => (1 : Matrix ι ι ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hA : Tendsto (fun _ : ℕ => A) atTop (𝓝 A) := tendsto_const_nhds
    simpa only [zero_smul,add_zero] using hA.add (hE.smul hC)
  have hPos (n : ℕ) : (M n).PosDef := by
    unfold M
    apply Matrix.PosDef.posSemidef_add hA
    rw [Matrix.smul_one_eq_diagonal]
    exact Matrix.PosDef.diagonal (fun _ => by dsimp [e]; positivity)
  have hEquation (n : ℕ) :
      (border10 (M n) u v d).det = d*(M n).det - v ⬝ᵥ ((M n).adjugate *ᵥ u) :=
    detBorderInvertible10 (M n) u v d ((Matrix.isUnit_iff_isUnit_det _).mp (hPos n).isUnit)
  have hLeft : Continuous (fun T : Matrix ι ι ℝ => (border10 T u v d).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    cases i <;> cases j
    · exact continuous_apply_apply _ _
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have hRight : Continuous (fun T : Matrix ι ι ℝ => d*T.det - v ⬝ᵥ (T.adjugate *ᵥ u)) := by
    apply (continuous_id.matrix_det.const_mul d).sub
    unfold dotProduct Matrix.mulVec
    fun_prop
  exact tendsto_nhds_unique ((hLeft.continuousAt.tendsto.comp hM).congr hEquation)
    (hRight.continuousAt.tendsto.comp hM)

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
noncomputable def MatrixGapCorrelationReadback09060510.correlationDet10 {m : ℕ} (n : ℕ) (h : ℕ → Polynomial ℝ)
    (x : Coordinates m) : ℝ :=
  (Matrix.of (fun i j => hermiteKernel n h (x i) (x j))).det

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.hermiteGramPositive10 {n m : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ)
    (x : Coordinates m) : (Matrix.of (fun i j => hermiteKernel n h (x i) (x j))).PosSemidef := by
  let K : Matrix (Fin m) (Fin n) ℝ := fun i j => hermiteFeature10 n h j (x i)
  have he : Matrix.of (fun i j => hermiteKernel n h (x i) (x j)) = K*Kᴴ := by
    apply Matrix.ext
    intro i j
    change hermiteKernel n h (x i) (x j) = (K*Kᴴ) i j
    rw [Matrix.mul_apply,hermiteKernelFeatures10 hn]
    apply Finset.sum_congr rfl
    intro r _
    rw [Matrix.conjTranspose_apply]
    simp [K]
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose K

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.hermiteTrace10 {n : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ)
    (hh : HermiteNormalization h) :
    Integrable (fun t => hermiteKernel n h t t) ∧ (∫ t, hermiteKernel n h t t) = (n : ℝ) := by
  simp_rw [hermiteKernelFeatures10 hn]
  have hi (i : Fin n) : Integrable (fun t => hermiteFeature10 n h i t * hermiteFeature10 n h i t) :=
    integrableFeatureProduct10 hn h hh i i
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [hermiteFeatureOrthonormal10 hn h hh]

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.hermiteKernelMulIntegrable10 {n : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ)
    (hh : HermiteNormalization h) (x y : ℝ) :
    Integrable (fun t => hermiteKernel n h x t * hermiteKernel n h t y) := by
  simp_rw [hermiteKernelFeatures10 hn,Finset.sum_mul,Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  convert (integrableFeatureProduct10 hn h hh i j).const_mul
      (hermiteFeature10 n h i x * hermiteFeature10 n h j y) using 1
  funext t
  ring

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.hermiteKernelSymmetric10 (n : ℕ) (h : ℕ → Polynomial ℝ)
    (x y : ℝ) : hermiteKernel n h x y = hermiteKernel n h y x := by
  unfold hermiteKernel
  simp only [add_comm (y^2) (x^2)]
  congr 1
  apply Finset.sum_congr rfl
  intro _ _
  exact mul_comm _ _

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.correlationBorder10 {n m : ℕ} (h : ℕ → Polynomial ℝ) (x : Coordinates m) (t : ℝ) :
    correlationDet10 n h (Fin.snoc x t) =
      (border10 (Matrix.of (fun i j => hermiteKernel n h (x i) (x j)))
        (fun i => hermiteKernel n h (x i) t) (fun i => hermiteKernel n h t (x i))
        (hermiteKernel n h t t)).det := by
  let e : Fin m ⊕ Fin 1 ≃ Fin (m+1) := finSumFinEquiv
  let z : Coordinates (m+1) := Fin.snoc x t
  let M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j => hermiteKernel n h (z i) (z j)
  have he : M.submatrix e e =
      border10 (Matrix.of (fun i j => hermiteKernel n h (x i) (x j)))
        (fun i => hermiteKernel n h (x i) t) (fun i => hermiteKernel n h t (x i))
        (hermiteKernel n h t t) := by
    apply Matrix.ext
    intro i j
    change hermiteKernel n h (z (e i)) (z (e j)) = _
    cases i <;> cases j <;>
      simp [z,border10,Matrix.fromBlocks,e,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
        show ∀ i : Fin m, Fin.castAdd 1 i = i.castSucc from fun _ => rfl,
        show ∀ i : Fin 1, Fin.natAdd m i = Fin.last m from
          fun i => by fin_cases i; rfl]
  rw [← he,Matrix.det_submatrix_equiv_self]
  rfl

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
set_option maxHeartbeats 800000 in
theorem MatrixGapCorrelationReadback09060510.correlationDetIntegrateOne10 {n m : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ)
    (hh : HermiteNormalization h) (x : Coordinates m) :
    Integrable (fun t => correlationDet10 n h (Fin.snoc x t)) ∧
      (∫ t, correlationDet10 n h (Fin.snoc x t)) = ((n : ℝ)-m)*correlationDet10 n h x := by
  let K := hermiteKernel n h
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun i j => K (x i) (x j))
  let u (t : ℝ) (i : Fin m) := K (x i) t
  let v (t : ℝ) (i : Fin m) := K t (x i)
  have hBorder (t : ℝ) :
      correlationDet10 n h (Fin.snoc x t) =
        K t t * A.det - v t ⬝ᵥ (A.adjugate *ᵥ u t) :=
    (correlationBorder10 h x t).trans (detBorder10 A _ _ _ (hermiteGramPositive10 hn h x))
  have hTerm (i j : Fin m) : Integrable (fun t => v t i * u t j) := by
    convert hermiteKernelMulIntegrable10 hn h hh (x i) (x j) using 1
    funext t
    change hermiteKernel n h t (x i) * hermiteKernel n h (x j) t = _
    rw [hermiteKernelSymmetric10 n h t (x i),hermiteKernelSymmetric10 n h (x j) t]
  have hExpand (t : ℝ) :
      v t ⬝ᵥ (A.adjugate *ᵥ u t) =
        ∑ i, ∑ j, A.adjugate i j * (v t i * u t j) := by
    change (∑ i : Fin m, v t i * ∑ j : Fin m, A.adjugate i j * u t j) = _
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi : Integrable (fun t => v t ⬝ᵥ (A.adjugate *ᵥ u t)) := by
    simp_rw [hExpand]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hTerm i j).const_mul _))
  obtain ⟨hDiag,hTrace⟩ := hermiteTrace10 hn h hh
  have hiD := hDiag.mul_const A.det
  constructor
  · simp_rw [hBorder]
    exact hiD.sub hi
  · simp_rw [hBorder]
    rw [integral_sub hiD hi,integral_mul_const,hTrace]
    have hTraceAdj :
        (∫ t, v t ⬝ᵥ (A.adjugate *ᵥ u t)) = (m : ℝ)*A.det := by
      simp_rw [hExpand]
      rw [integral_finsetSum (f := fun i : Fin m => fun t => ∑ j : Fin m, A.adjugate i j * (v t i * u t j))
        _ (fun i _ => integrable_finsetSum _ (fun j _ => (hTerm i j).const_mul _))]
      have hEvalTrace (i : Fin m) :
          (∫ t, ∑ j : Fin m, A.adjugate i j * (v t i * u t j)) =
            ∑ j : Fin m, A.adjugate i j * (∫ t, v t i * u t j) := by
        rw [integral_finsetSum (f := fun j : Fin m => fun t => A.adjugate i j * (v t i*u t j))
          _ (fun j _ => (hTerm i j).const_mul _)]
        simp_rw [integral_const_mul]
      simp_rw [hEvalTrace]
      have hEntry (i j : Fin m) : (∫ t, v t i*u t j) = A j i := by
        change (∫ t, K t (x i)*K (x j) t) = K (x j) (x i)
        rw [show (fun t => K t (x i)*K (x j) t) =
          (fun t => K (x j) t*K t (x i)) by funext t; exact mul_comm _ _]
        exact hermiteKernelReproduces10 hn h hh (x j) (x i)
      simp_rw [hEntry]
      change (A.adjugate * A).trace = _
      rw [Matrix.adjugate_mul]
      simp [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,mul_comm]
    rw [hTraceAdj]
    change (n : ℝ) * A.det - (m : ℝ)*A.det = ((n : ℝ)-m)*A.det
    ring

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.correlationDetNonnegative10 {n m : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ)
    (x : Coordinates m) : 0 ≤ correlationDet10 n h x :=
  (hermiteGramPositive10 hn h x).det_nonneg

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.correlationDetContinuous10 {n m : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ) :
    Continuous (correlationDet10 (m := m) n h) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun x : Coordinates m => hermiteKernel n h (x i) (x j))
  simp_rw [hermiteKernelFeatures10 hn]
  exact continuous_finsetSum _ (fun a _ => ((continuousHermiteFeature10 n h a).comp
    (continuous_apply i)).mul ((continuousHermiteFeature10 n h a).comp (continuous_apply j)))

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.continuousAppend10 {k r : ℕ} (x : Coordinates k) :
    Continuous (fun y : Coordinates r => Fin.append x y) := by
  apply continuous_pi
  intro i
  refine Fin.addCases (m := k) (n := r) ?_ ?_ i
  · intro j
    simpa only [Fin.append_left] using (continuous_const : Continuous (fun _ : Coordinates r => x j))
  · intro j
    simpa only [Fin.append_right] using (continuous_apply j : Continuous (fun y : Coordinates r => y j))

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.lintegralSnoc10 {m : ℕ} (f : Coordinates (m+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y) = ∫⁻ x : Coordinates m, ∫⁻ t : ℝ, f (Fin.snoc x t) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)
  have hp : MeasurePreserving e :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)
  calc
    _ = ∫⁻ z : ℝ × Coordinates m, f (e.symm z) :=
      (hp.symm e).lintegral_map_equiv f e.symm
    _ = ∫⁻ x : Coordinates m, ∫⁻ t : ℝ, f (e.symm (t,x)) :=
      lintegral_prod_symm' _ (hf.comp e.symm.measurable)
    _ = _ := by
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_last']

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.correlationDetMarginalENN10 {n : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ)
    (hh : HermiteNormalization h) (k r : ℕ) (hkr : k+r ≤ n) (x : Coordinates k) :
    (∫⁻ y : Coordinates r, ENNReal.ofReal (correlationDet10 n h (Fin.append x y))) =
      ((n-k).descFactorial r : ℝ≥0∞) * ENNReal.ofReal (correlationDet10 n h x) := by
  induction r with
  | zero =>
    have hAppend (y : Coordinates 0) : Fin.append x y = x := by
      funext i
      exact Fin.append_left x y i
    simp only [hAppend]
    rw [Measure.volume_pi_eq_dirac (0 : Coordinates 0)]
    simp [Nat.descFactorial_zero]
  | succ r ih =>
    have hprev : k+r ≤ n := by omega
    let g (y : Coordinates (r+1)) := correlationDet10 n h (Fin.append x y)
    have hm : Measurable (fun y => ENNReal.ofReal (g y)) :=
      (correlationDetContinuous10 hn h |>.comp (continuousAppend10 x)).measurable.ennreal_ofReal
    rw [lintegralSnoc10 (fun y => ENNReal.ofReal (g y)) hm]
    change (∫⁻ y : Coordinates r, ∫⁻ t : ℝ,
      ENNReal.ofReal (correlationDet10 n h (Fin.append x (Fin.snoc y t)))) = _
    simp_rw [Fin.append_snoc]
    have hSection (y : Coordinates r) :
        (∫⁻ t : ℝ, ENNReal.ofReal (correlationDet10 n h (Fin.snoc (Fin.append x y) t))) =
          ((n-k-r : ℕ) : ℝ≥0∞) * ENNReal.ofReal (correlationDet10 n h (Fin.append x y)) := by
      obtain ⟨hi,he⟩ := correlationDetIntegrateOne10 hn h hh (Fin.append x y)
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
        (fun t => correlationDetNonnegative10 hn h _)),he, ← Nat.cast_sub hprev,
        Nat.sub_sub, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp_rw [hSection]
    have hMeas : Measurable (fun y : Coordinates r =>
        ENNReal.ofReal (correlationDet10 n h (Fin.append x y))) :=
      (correlationDetContinuous10 hn h |>.comp (continuousAppend10 x)).measurable.ennreal_ofReal
    rw [lintegral_const_mul _ hMeas, ih hprev, Nat.descFactorial_succ, Nat.cast_mul, mul_assoc]

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.correlationDetMarginal10 {n : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ)
    (hh : HermiteNormalization h) (k r : ℕ) (hkr : k+r ≤ n) (x : Coordinates k) :
    (∫ y : Coordinates r, correlationDet10 n h (Fin.append x y)) =
      ((n-k).descFactorial r : ℝ) * correlationDet10 n h x := by
  let f (y : Coordinates r) := correlationDet10 n h (Fin.append x y)
  have hnn : 0 ≤ᵐ[volume] f := Eventually.of_forall (fun y => correlationDetNonnegative10 hn h _)
  have hMeasure : Measurable f :=
    (correlationDetContinuous10 hn h |>.comp (continuousAppend10 x)).measurable
  have hInt : Integrable f := by
    refine ⟨hMeasure.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    change (∫⁻ y : Coordinates r, ENNReal.ofReal (correlationDet10 n h (Fin.append x y))) < ⊤
    rw [correlationDetMarginalENN10 hn h hh k r hkr x]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
  have he := correlationDetMarginalENN10 hn h hh k r hkr x
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn)
    (mul_nonneg (Nat.cast_nonneg _) (correlationDetNonnegative10 hn h x))).mp he

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.determinantVandermondeSquared10 {n : ℕ} (x : Coordinates n) :
    (Matrix.vandermonde x).det^2 = vandermondeSquared x := by
  classical
  rw [Matrix.det_vandermonde]
  unfold vandermondeSquared
  simp_rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  have hSet : Finset.Ioi i = Finset.univ.filter (fun j => i<j) := by ext j; simp
  rw [hSet]
  apply Finset.prod_congr rfl
  intro j _
  rw [sq_abs]
  ring

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.determinantPolynomialBasis10 {n : ℕ} (p : Fin n → Polynomial ℝ)
    (hp : ∀ i, (p i).natDegree = i.val) (x : Coordinates n) :
    (Matrix.of fun i j => (p j).eval (x i)).det =
      (Matrix.vandermonde x).det * ∏ j, (p j).leadingCoeff := by
  rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials x p
    (fun i => (hp i).le),Matrix.det_mul]
  congr 1
  rw [Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_isUpperTriangular p
    (fun i => (hp i).le))]
  apply Finset.prod_congr rfl
  intro j _
  change (p j).coeff j.val = (p j).leadingCoeff
  rw [← hp j,Polynomial.coeff_natDegree]

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.correlationDetGinibre10 {n : ℕ} (hn : 0 < n) (h : ℕ → Polynomial ℝ)
    (hh : HermiteNormalization h) (Z : ℝ) (hZ : 0 < Z) :
    ∃ c > (0 : ℝ), ∀ x : Coordinates n, correlationDet10 n h x = c*ginibreFormula Z x := by
  let s := hermiteScale10 n
  have hs : 0 < s := hermiteScalePos10 hn
  have hSq : s^2 = (2*n : ℝ) := Real.sq_sqrt (by positivity)
  let q : Polynomial ℝ := Polynomial.C s⁻¹ * Polynomial.X
  let p (j : Fin n) := (h j.val).comp q
  have hq : q.natDegree = 1 := Polynomial.natDegree_C_mul_X _ (inv_ne_zero hs.ne')
  have hq0 : q ≠ 0 := by
    intro he
    simp [he] at hq
  have hCoeffNonzero (j : Fin n) : h j.val ≠ 0 := by
    intro hzero
    have hj := hh.2 j.val j.val
    simp [hzero] at hj
  have hp (j : Fin n) : (p j).natDegree = j.val := by
    unfold p
    rw [Polynomial.natDegree_comp,hq,mul_one]
    exact hh.1 j.val
  let a := ∏ j : Fin n, (p j).leadingCoeff
  have ha : a ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    change ((h j.val).comp q).leadingCoeff ≠ 0
    rw [Polynomial.leadingCoeff_comp (by rw [hq]; decide)]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hCoeffNonzero j))
      (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hq0))
  let C := (s⁻¹)^n * a^2
  let N := (n : ℝ)^(-(n : ℝ)/2)/Z
  have hN : 0 < N := div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _) hZ
  refine ⟨C/N,div_pos (mul_pos (pow_pos (inv_pos.mpr hs) _) (sq_pos_of_ne_zero ha)) hN,?_⟩
  intro x
  let w (i : Fin n) := (Real.sqrt s)⁻¹ * Real.exp (-(x i/s)^2/2)
  let F : Matrix (Fin n) (Fin n) ℝ := fun i j => hermiteFeature10 n h j (x i)
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (p j).eval (x i)
  have hF : F = Matrix.of (fun i j => w i * P i j) := by
    apply Matrix.ext
    intro i j
    simp [F, P, p,q,w,hermiteFeature10,s,Polynomial.eval_comp,div_eq_mul_inv]
    ring
  have hGram : Matrix.of (fun i j => hermiteKernel n h (x i) (x j)) = F * Fᵀ := by
    apply Matrix.ext
    intro i j
    change hermiteKernel n h (x i) (x j) = (F*Fᵀ) i j
    rw [Matrix.mul_apply,hermiteKernelFeatures10 hn]
    rfl
  have hDet : F.det = (∏ i, w i) * (Matrix.vandermonde x).det * a := by
    rw [hF,Matrix.det_mul_column,show P.det = (Matrix.vandermonde x).det * a from
      determinantPolynomialBasis10 p hp x]
    ring
  have hW (i : Fin n) : w i ^ 2 = s⁻¹ * Real.exp (-(x i)^2/(2*n)) := by
    have hInv : ((Real.sqrt s)⁻¹)^2 = s⁻¹ := by
      rw [inv_pow,Real.sq_sqrt hs.le]
    rw [show w i^2 = ((Real.sqrt s)⁻¹)^2*(Real.exp (-(x i/s)^2/2))^2 by
      unfold w; ring, hInv, sq, ← Real.exp_add]
    congr 2
    rw [div_pow,hSq]
    ring
  have hProd : (∏ i, w i)^2 = (s⁻¹)^n * Real.exp (-(∑ i, (x i)^2)/(2*n)) := by
    rw [← Finset.prod_pow]
    simp_rw [hW]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum]
    congr 2
    rw [← Finset.sum_div,Finset.sum_neg_distrib]
  unfold correlationDet10
  rw [hGram,Matrix.det_mul,Matrix.det_transpose,← pow_two,hDet,mul_pow,mul_pow,hProd,
    determinantVandermondeSquared10]
  change _ = C/N * (N*vandermondeSquared x*Real.exp (-(∑ i, (x i)^2)/(2*n)))
  dsimp [C]
  field_simp [hN.ne']

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.correlationDetCast10 {m l : ℕ} (he : m=l) (n : ℕ) (h : ℕ → Polynomial ℝ)
    (x : Coordinates l) :
    correlationDet10 n h (x ∘ Fin.cast he) = correlationDet10 n h x := by
  subst l
  rfl

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.ginibreMerge10 {k n : ℕ} (hk : k ≤ n) (x : Coordinates k)
    (y : Coordinates (n-k)) :
    mergeCoords hk x y = Fin.append x y ∘ Fin.cast (Nat.add_sub_of_le hk).symm := by
  funext i
  rcases lt_or_ge i.val k with hi | hi
  · let j : Fin k := ⟨i.val,hi⟩
    have he : Fin.cast (Nat.add_sub_of_le hk).symm i = Fin.castAdd (n-k) j := Fin.ext rfl
    simp only [mergeCoords,hi,dite_true,Function.comp_apply,he,Fin.append_left,j]
  · let j : Fin (n-k) := ⟨i.val-k,by omega⟩
    have he : Fin.cast (Nat.add_sub_of_le hk).symm i = Fin.natAdd k j := by
      apply Fin.ext
      exact (Nat.add_sub_of_le hi).symm
    simp only [mergeCoords,not_lt.mpr hi,dite_false,Function.comp_apply,he,Fin.append_right,j]

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory Filter Matrix in
open scoped Topology BigOperators Matrix ENNReal in
theorem MatrixGapCorrelationReadback09060510.provePrintedEquation10 : printedEquation10 := by
  intro n k hk hkn Z h hZ hNorm hh x
  have hn : 0 < n := hk.trans_le hkn
  obtain ⟨c,hc,hEq⟩ := correlationDetGinibre10 hn h hh Z hZ
  have hIntegralFull : (∫ y : Coordinates n, correlationDet10 n h y) = (n.factorial : ℝ) := by
    have hAll := correlationDetMarginal10 hn h hh 0 n (by simp) (Fin.elim0 : Coordinates 0)
    rw [show correlationDet10 n h (Fin.elim0 : Coordinates 0) = 1 from Matrix.det_fin_zero] at hAll
    simpa only [Fin.elim0_append,correlationDetCast10,Nat.sub_zero,Nat.descFactorial_self,mul_one] using hAll
  have hC : c = n.factorial := by
    simp_rw [hEq] at hIntegralFull
    rwa [integral_const_mul,hNorm,mul_one] at hIntegralFull
  have hMarg := correlationDetMarginal10 hn h hh k (n-k) (by omega) x
  have hPoint (y : Coordinates (n-k)) :
      correlationDet10 n h (Fin.append x y) = (n.factorial : ℝ) * ginibreFormula Z (mergeCoords hkn x y) := by
    rw [← hC,← hEq,ginibreMerge10,correlationDetCast10]
  simp_rw [hPoint] at hMarg
  rw [integral_const_mul,Nat.descFactorial_self] at hMarg
  unfold correlationDensity
  rw [dite_eq_left hkn]
  change (n.factorial : ℝ)/(n-k).factorial * (∫ y, ginibreFormula Z (mergeCoords hkn x y)) =
    correlationDet10 n h x
  calc
    _ = ((n.factorial : ℝ) * ∫ y, ginibreFormula Z (mergeCoords hkn x y))/(n-k).factorial := by ring
    _ = _ := by
      rw [hMarg]
      field_simp



open MatrixGapCorrelationReadback09060510 in
open MeasureTheory in
open scoped BigOperators in
noncomputable def MatrixGapCorrelationReadback09060510.quadraticPotential {n : ℕ} (x : Coordinates n) : ℝ :=
  ∑ j, (x j)^2

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory in
open scoped BigOperators in
noncomputable def MatrixGapCorrelationReadback09060510.scalingFactor (n : ℕ) (s : ℝ) : ℝ := by
  classical
  exact ∏ i : Fin n, ∏ _j ∈ Finset.univ.filter (fun j => i < j), s^2

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory in
open scoped BigOperators in
theorem MatrixGapCorrelationReadback09060510.scalingFactor_pos {n : ℕ} {s : ℝ} (hs : 0 < s) : 0 < scalingFactor n s := by
  classical
  unfold scalingFactor
  exact Finset.prod_pos (fun _ _ => Finset.prod_pos (fun _ _ => by positivity))

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory in
open scoped BigOperators in
theorem MatrixGapCorrelationReadback09060510.vandermonde_scale {n : ℕ} (s : ℝ) (x : Coordinates n) :
    vandermondeSquared (fun i => s*x i) = scalingFactor n s * vandermondeSquared x := by
  classical
  unfold vandermondeSquared scalingFactor
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← mul_sub, abs_mul, mul_pow, sq_abs]


open MatrixGapCorrelationReadback09060510 in
open MeasureTheory in
open scoped BigOperators in
def MatrixGapCorrelationReadback09060510.printedEquation13WithScaling : Prop :=
  (∀ (n : ℕ) (V : Coordinates n → ℝ),
    let w := invariantEnsembleFormula V 1
    Integrable w → 0 < (∫ x, w x) →
    ∃ c > (0 : ℝ), (∫ x, invariantEnsembleFormula V c x) = 1) ∧
  ∀ (n : ℕ) (Z : ℝ), 0 < n → 0 < Z →
    let s := Real.sqrt (2*n)
    ∃ c > (0 : ℝ), ∀ y : Coordinates n,
      s^n * ginibreFormula Z (fun j => s*y j) = invariantEnsembleFormula quadraticPotential c y

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory in
open scoped BigOperators in
theorem MatrixGapCorrelationReadback09060510.prove_printedEquation13WithScaling : printedEquation13WithScaling := by
  refine ⟨?_, ?_⟩
  · intro n V w _ hw
    let c := (∫ x, w x)⁻¹
    refine ⟨c, inv_pos.mpr hw, ?_⟩
    have h : invariantEnsembleFormula V c = fun x => c * w x := by
      ext x
      simp only [invariantEnsembleFormula, w, one_mul]
      ring
    rw [h, integral_const_mul]
    exact inv_mul_cancel₀ hw.ne'
  · intro n Z hn hZ s
    have hreal : 0 < (n : ℝ) := by exact_mod_cast hn
    have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hsq : s^2 = 2*(n:ℝ) := Real.sq_sqrt (by positivity)
    let c := s^n * ((n:ℝ)^(-(n:ℝ)/2)/Z) * scalingFactor n s
    refine ⟨c, ?_, ?_⟩
    · exact mul_pos (mul_pos (pow_pos hs _) (div_pos (Real.rpow_pos_of_pos hreal _) hZ)) (scalingFactor_pos hs)
    · intro y
      have hquad : -(∑ i, (s * y i)^2)/(2*n) = - quadraticPotential y := by
        simp_rw [mul_pow, ← Finset.mul_sum, hsq, quadraticPotential]
        field_simp
      unfold ginibreFormula invariantEnsembleFormula c
      rw [vandermonde_scale, hquad]
      ring





open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
def TVEarlyRemaining.relaxedDiagonalC0 {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → HMatrix n) (power threshold : ℝ) : Prop :=
  0 < power ∧ 0 < threshold ∧ IsProbabilityMeasure P ∧
    iIndepFun (fun k ω => entry (M ω) k) P ∧
    (∀ k, Measurable (fun ω => entry (M ω) k) ∧
      Integrable (fun ω => entry (M ω) k) P ∧
      Integrable (fun ω => ‖entry (M ω) k‖ ^ 2) P ∧
      (k.val.1 < k.val.2 →
         (∫ ω, entry (M ω) k ∂P) = 0 ∧ (∫ ω, ‖entry (M ω) k‖ ^ 2 ∂P) = 1) ∧
      ExpTail (Measure.map (fun ω => entry (M ω) k) P) power threshold)

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
def TVEarlyRemaining.compareSmoothWithoutBulk
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n k : ℕ}
    (P : Measure Ω) (Q : Measure Ω') (M : Ω → HMatrix n) (M' : Ω' → HMatrix n)
    (c : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ (G : (Fin k → ℝ) → ℝ) (idx : Fin k → Fin n),
    DerivativesBounded G B → StrictMono idx →
    |(∫ ω, G (fun l => eigenvalue (fine (M ω)) (idx l)) ∂P) -
      (∫ ω, G (fun l => eigenvalue (fine (M' ω)) (idx l)) ∂Q)| ≤ (n : ℝ) ^ (-c)


open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
def TVEarlyRemaining.printedRemark16 : Prop :=
  ∃ c > (0 : ℝ), ∃ A > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, 1 ≤ k →
    ∀ C C' : ℝ, 0 < C → 0 < C' → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
      (P : Measure Ω) (Q : Measure Ω') (M : Ω → HMatrix n) (M' : Ω' → HMatrix n),
      relaxedDiagonalC0 P M C C' → relaxedDiagonalC0 Q M' C C' →
      (MatchEntries P Q M M' 4 2 →
        @CompareSmoothEigenvalues Ω Ω' _ _ n k P Q M M' ε c (fun _ => (n : ℝ) ^ c)) ∧
      (MatchEntries P Q M M' 3 2 →
        @CompareSmoothEigenvalues Ω Ω' _ _ n k P Q M M' ε c (fun j => (n : ℝ) ^ (-A*j*c)))


open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
def TVEarlyRemaining.printedRemark17 : Prop :=
  ∃ c > (0 : ℝ), ∃ A > (0 : ℝ),
    ∀ k : ℕ, 1 ≤ k →
    ∀ C C' : ℝ, 0 < C → 0 < C' → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
      (P : Measure Ω) (Q : Measure Ω') (M : Ω → HMatrix n) (M' : Ω' → HMatrix n),
      C0 P M C C' → C0 Q M' C C' →
      (MatchEntries P Q M M' 4 2 →
        @compareSmoothWithoutBulk Ω Ω' _ _ n k P Q M M' c (fun _ => (n : ℝ) ^ c)) ∧
      (MatchEntries P Q M M' 3 2 →
        @compareSmoothWithoutBulk Ω Ω' _ _ n k P Q M M' c (fun j => (n : ℝ) ^ (-A*j*c)))


open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
def TVEarlyRemaining.printedCorollary18 : Prop :=
  ∃ c > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, 1 ≤ k →
    ∀ C C' : ℝ, 0 < C → 0 < C' → ∃ N : ℕ, ∀ n ≥ N,
      ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
        (P : Measure Ω) (Q : Measure Ω') (M : Ω → HMatrix n) (M' : Ω' → HMatrix n)
        (off diag : Measure ℝ),
        Wigner P M off diag → GUE Q M' → Gaussian34Moments off →
        C0 P M C C' → C0 Q M' C C' →
        @CompareSmoothEigenvalues Ω Ω' _ _ n k P Q M M' ε c (fun _ => (n : ℝ)^c)

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
def TVEarlyRemaining.jointInterval {n k : ℕ} (M : HMatrix n) (i : Fin k → Fin n)
    (a b : Fin k → ℝ) : Prop :=
  ∀ j, eigenvalue (fine M) (i j) ∈ Icc (a j) (b j)


open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
def TVEarlyRemaining.printedRemark22 : Prop :=
  ∃ c > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
    ∃ K > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (C C' : ℝ), 0 < C → 0 < C' →
      ∃ N : ℕ, ∀ n ≥ N, ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
        (P : Measure Ω) (Q : Measure Ω') (M : Ω → HMatrix n) (M' : Ω' → HMatrix n)
        (off diag : Measure ℝ),
        Wigner P M off diag → GUE Q M' → Gaussian34Moments off →
        C0 P M C C' → C0 Q M' C C' →
        ∀ (i : Fin k → Fin n) (a b : Fin k → ℝ),
          (∀ j, ε*(n:ℝ) ≤ ((i j).val+1:ℕ) ∧
            (((i j).val+1:ℕ):ℝ) ≤ (1-ε)*(n:ℝ)) →
          (∀ j, a j ≤ b j) →
          let d := (n:ℝ)^(-c/10)
          Q.real {ω | jointInterval (M' ω) i (fun j => a j+d) (fun j => b j-d)} -
              K*(n:ℝ)^(-c) ≤ P.real {ω | jointInterval (M ω) i a b} ∧
          P.real {ω | jointInterval (M ω) i a b} ≤
            Q.real {ω | jointInterval (M' ω) i (fun j => a j-d) (fun j => b j+d)} +
              K*(n:ℝ)^(-c)


open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
def TVEarlyRemaining.printedRemark25 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner P (M n) off diag) → Gaussian34Moments off →
    Tendsto (fun n => P.real {ω | (M n ω).val.det ≠ 0}) atTop (𝓝 1)

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
noncomputable def TVEarlyRemaining.matrixConditionNumber {n : ℕ} (M : HMatrix n) : ℝ :=
  TVBulk.spectralRadius M / sInf (Set.range fun j : Fin n => |eigenvalue M j|)


open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
def TVEarlyRemaining.printedRemark27 : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (M : (n : ℕ) → Ω → HMatrix n)
    (G : (n : ℕ) → Ω' → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner P (M n) off diag) → (∀ n, GUE Q (G n)) →
    (∫ x, x^3 ∂off) = 0 →
    ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => (∫ ω, f (matrixConditionNumber (M n ω) / (n:ℝ)) ∂P) -
        (∫ ω, f (matrixConditionNumber (G n ω) / (n:ℝ)) ∂Q)) atTop (𝓝 0)

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
abbrev TVEarlyRemaining.SymmetricAtomIndex (n : ℕ) := Sum (Fin n) (StrictUpper n)

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
noncomputable def TVEarlyRemaining.symmetricAtom {n : ℕ} (M : HMatrix n) : SymmetricAtomIndex n → ℝ
  | .inl i => (M.val i i).re
  | .inr j => (M.val j.val.1 j.val.2).re

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
def TVEarlyRemaining.WignerSymmetric {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → HMatrix n) (off diag : Measure ℝ) : Prop :=
  IsProbabilityMeasure P ∧ AtomLaw off 1 ∧ AtomLaw diag 2 ∧
    (∃ C > (0 : ℝ), ∃ C' > (0 : ℝ), ExpTail off C C' ∧ ExpTail diag C C') ∧
    (∀ ω i j, ((M ω).val i j).im = 0) ∧
    iIndepFun (fun k ω => symmetricAtom (M ω) k) P ∧
    (∀ k, Measurable (fun ω => symmetricAtom (M ω) k)) ∧
    (∀ i : Fin n, Measure.map (fun ω => symmetricAtom (M ω) (.inl i)) P = diag) ∧
    (∀ j : StrictUpper n, Measure.map (fun ω => symmetricAtom (M ω) (.inr j)) P = off)

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
def TVEarlyRemaining.GOE {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → HMatrix n) : Prop :=
  WignerSymmetric P M (gaussianReal 0 1) (gaussianReal 0 2)





open MatrixAudit09060510LeastSingularReadback in
open MeasureTheory ProbabilityTheory in
def MatrixAudit09060510LeastSingularReadback.printedRemark26 : Prop :=
  ∀ (diag atom : Measure ℝ) [IsProbabilityMeasure diag] [IsProbabilityMeasure atom],
    wignerAtoms24 diag atom → Integrable (fun x => x^3) atom →
    (∫ x, x^3 ∂atom) = 0 →
      (diag ≠ gaussianReal 0 1 ∨ atom ≠ gaussianReal 0 (1/2)) → printedLimit23 (cdf24 diag atom)

open MatrixAudit09060510LeastSingularReadback in
open MeasureTheory ProbabilityTheory in
theorem MatrixAudit09060510LeastSingularReadback.refute_printedRemark26 : ¬ printedRemark26 := by
  intro h
  apply refutePrintedCorollary24
  intro diag atom _ _ ha hm hne
  exact h diag atom ha hm.1 hm.2.1 hne





open TVEarlyRemaining in
open TVRandomMatrices MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVEarlyRemaining.printedGapMomentsRemark31 : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (M : (n : ℕ) → Ω → HMatrix n)
    (G : (n : ℕ) → Ω' → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner P (M n) off diag) → (∀ n, GUE Q (G n)) → ThreeSupportPoints off →
    (∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n) ∧
    (∀ (s : ℝ) (m : ℕ), 0 ≤ s → 1 ≤ m →
      Tendsto (fun n => (∫ ω, (globalGapWithValidEndpoint s
          (sortedEigenvalues (fine (M n ω))))^m ∂P) -
        (∫ ω, (globalGapWithValidEndpoint s (sortedEigenvalues (fine (G n ω))))^m ∂Q))
        atTop (𝓝 0)) ∧
    ∀ (s : ℝ) (f : BoundedContinuousFunction ℝ ℝ), 0 ≤ s →
      Tendsto (fun n => (∫ ω, f (globalGapWithValidEndpoint s
          (sortedEigenvalues (fine (M n ω)))) ∂P) -
        (∫ ω, f (globalGapWithValidEndpoint s (sortedEigenvalues (fine (G n ω)))) ∂Q))
        atTop (𝓝 0)


open TVEarlyRemaining in
open TVRandomMatrices MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
def TVEarlyRemaining.printedTheorem38 : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (M : (n : ℕ) → Ω → HMatrix n)
    (G : (n : ℕ) → Ω' → HMatrix n) (off diag : Measure ℝ),
    (∀ n, WignerSymmetric P (M n) off diag) → (∀ n, GOE Q (G n)) →
    (∫ x, x^3 ∂off) = 0 → (∫ x, x^4 ∂off) = 3 →
    (∀ s : ℝ, 0 ≤ s → ∃ l : ℝ,
      Tendsto (fun n => ∫ ω, globalGapWithValidEndpoint s
        (sortedEigenvalues (fine (M n ω))) ∂P) atTop (𝓝 l) ∧
      Tendsto (fun n => ∫ ω, globalGapWithValidEndpoint s
        (sortedEigenvalues (fine (G n ω))) ∂Q) atTop (𝓝 l)) ∧
    (∀ (s u : ℝ) (l : ℕ → ℝ), 0 ≤ s → -2 < u → u < 2 → WidthSequence l →
      ∃ a : ℝ, Tendsto (fun n => ∫ ω, localGapWithValidEndpoint s u (l n)
        (sortedEigenvalues (fine (M n ω))) ∂P) atTop (𝓝 a) ∧
      Tendsto (fun n => ∫ ω, localGapWithValidEndpoint s u (l n)
        (sortedEigenvalues (fine (G n ω))) ∂Q) atTop (𝓝 a)) ∧
    ∀ (k : ℕ) (u : ℝ) (f : Coordinates k → ℝ), 0 < k → -2 < u → u < 2 →
      Continuous f → HasCompactSupport f → ∃ l : ℝ,
        Tendsto (fun n => weakCorrelationStatistic P (M n) u f) atTop (𝓝 l) ∧
        Tendsto (fun n => weakCorrelationStatistic Q (G n) u f) atTop (𝓝 l)




open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
theorem TVGaussianExamples.centeredGaussianAtom (v : ℝ≥0) : AtomLaw (gaussianReal 0 v) v := by
  have hp : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have hm := integral_id_gaussianReal (μ := 0) (v := v)
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_sub hp, hm, zero_pow (by decide : 2 ≠ 0), sub_zero] at hvar
  exact ⟨inferInstance, hp.integrable (by norm_num), hp.integrable_sq, hm, hvar⟩

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
theorem TVGaussianExamples.centeredGaussianTail (v : ℝ≥0) (hv : (v:ℝ) ≤ 2) :
    ExpTail (gaussianReal 0 v) 2 3 := by
  intro t ht
  let μ := gaussianReal 0 v
  rw [Real.rpow_two]
  change μ.real {x : ℝ | t^2 ≤ |x|} ≤ Real.exp (-t)
  have hup : μ.real {x : ℝ | t^2 ≤ x} ≤ Real.exp (-t^2 + v/2) := by
    have h := measure_ge_le_exp_mul_mgf (μ := μ) (X := id) (t := 1) (t^2)
      (by norm_num) (integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1)
    simpa [μ, mgf_id_gaussianReal, ← Real.exp_add] using h
  have hlow : μ.real {x : ℝ | x ≤ -t^2} ≤ Real.exp (-t^2 + v/2) := by
    have h := measure_le_le_exp_mul_mgf (μ := μ) (X := id) (t := -1) (-t^2)
      (by norm_num) (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-1))
    simpa [μ, mgf_id_gaussianReal, ← Real.exp_add] using h
  have hset : {x : ℝ | t^2 ≤ |x|} = {x : ℝ | t^2 ≤ x} ∪ {x : ℝ | x ≤ -t^2} := by
    ext x
    simp only [mem_ofPred_eq, mem_union]
    rw [le_abs]
    exact or_congr_right (by constructor <;> intro h <;> linarith)
  rw [hset]
  calc
    _ ≤ μ.real {x : ℝ | t^2 ≤ x} + μ.real {x : ℝ | x ≤ -t^2} := measureReal_union_le _ _
    _ ≤ Real.exp (-t^2+v/2) + Real.exp (-t^2+v/2) := add_le_add hup hlow
    _ = 2 * Real.exp (-t^2+v/2) := by ring
    _ ≤ Real.exp 1 * Real.exp (-t^2+v/2) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1:ℝ)])
        (Real.exp_pos _).le
    _ ≤ Real.exp (-t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t+2 by linarith)]

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
def TVGaussianExamples.entryFromAtoms {n : ℕ} (x : AtomIndex n → ℝ) (i j : Fin n) : ℂ :=
  if hij : i < j then
    ⟨x (.inr (⟨(i,j),hij⟩, false)), x (.inr (⟨(i,j),hij⟩, true))⟩
  else if hji : j < i then
    star (⟨x (.inr (⟨(j,i),hji⟩, false)), x (.inr (⟨(j,i),hji⟩, true))⟩ : ℂ)
  else (x (.inl i) : ℂ)

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
def TVGaussianExamples.hermitianFromAtoms {n : ℕ} (x : AtomIndex n → ℝ) : HMatrix n := by
  refine ⟨Matrix.of (entryFromAtoms x), Matrix.IsHermitian.ext_iff.mpr ?_⟩
  intro i j
  change star (entryFromAtoms x j i) = entryFromAtoms x i j
  rcases lt_trichotomy i j with hij | hij | hji
  · simp [entryFromAtoms, hij, not_lt_of_ge hij.le]
  · subst j
    simp [entryFromAtoms]
  · simp [entryFromAtoms, hji, not_lt_of_ge hji.le]

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
theorem TVGaussianExamples.hermitianAtom {n : ℕ} (x : AtomIndex n → ℝ) (a : AtomIndex n) :
    atom (hermitianFromAtoms x) a = x a := by
  rcases a with i | ⟨⟨⟨i,j⟩,hij⟩,b⟩
  · simp [atom, hermitianFromAtoms, entryFromAtoms]
  · cases b <;> simp [atom, hermitianFromAtoms, entryFromAtoms, hij]

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
def TVGaussianExamples.symmetricFromAtoms {n : ℕ} (x : SymmetricAtomIndex n → ℝ) : HMatrix n :=
  hermitianFromAtoms (fun a => match a with
    | .inl i => x (.inl i)
    | .inr (j,false) => x (.inr j)
    | .inr (_,true) => 0)

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
theorem TVGaussianExamples.symmetricReals {n : ℕ} (x : SymmetricAtomIndex n → ℝ) (i j : Fin n) :
    ((symmetricFromAtoms x).val i j).im = 0 := by
  rcases lt_trichotomy i j with hij | hij | hji
  · simp [symmetricFromAtoms, hermitianFromAtoms, entryFromAtoms, hij]
  · subst j
    simp [symmetricFromAtoms, hermitianFromAtoms, entryFromAtoms]
  · simp [symmetricFromAtoms, hermitianFromAtoms, entryFromAtoms, hji, not_lt_of_ge hji.le]

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
theorem TVGaussianExamples.realSymmetricAtom {n : ℕ} (x : SymmetricAtomIndex n → ℝ) (a : SymmetricAtomIndex n) :
    symmetricAtom (symmetricFromAtoms x) a = x a := by
  rcases a with i | j
  · change atom (symmetricFromAtoms x) (.inl i) = _
    unfold symmetricFromAtoms
    rw [hermitianAtom]
  · change atom (symmetricFromAtoms x) (.inr (j,false)) = _
    unfold symmetricFromAtoms
    rw [hermitianAtom]

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
noncomputable def TVGaussianExamples.gueIndexLaw (a : Σ n, AtomIndex n) : Measure ℝ :=
  gaussianReal 0 (match a.2 with | .inl _ => 1 | .inr _ => 1/2)

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
theorem TVGaussianExamples.gueIndexProbability (a : Σ n, AtomIndex n) : IsProbabilityMeasure (gueIndexLaw a) := by
  unfold gueIndexLaw
  infer_instance


open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
def TVGaussianExamples.printedExample2 : Prop :=
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (M : ∀ n, Ω → HMatrix n),
      ∀ n, GUE P (M n)

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
theorem TVGaussianExamples.prove_printedExample2 : printedExample2 := by
  letI : ∀ a : Σ n, AtomIndex n, IsProbabilityMeasure (gueIndexLaw a) := gueIndexProbability
  obtain ⟨Ω,m,P,X,hmeas,hlaw,hind,hprob⟩ := exists_hasLaw_indepFun
    (fun _ : Σ n, AtomIndex n => ℝ) gueIndexLaw
  letI := m
  refine ⟨Ω,m,P,fun n ω => hermitianFromAtoms (fun a => X ⟨n,a⟩ ω),?_⟩
  intro n
  unfold GUE Wigner
  refine ⟨hprob, centeredGaussianAtom _, centeredGaussianAtom _, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨2,by norm_num,3,by norm_num,centeredGaussianTail _ (by norm_num),centeredGaussianTail _ (by norm_num)⟩
  · simp only [hermitianAtom]
    apply iIndepFun.precomp (g := fun a : AtomIndex n => (⟨n,a⟩ : Σ n, AtomIndex n)) _ hind
    intro a b h
    exact eq_of_heq (Sigma.mk.inj h).2
  · intro k
    simpa only [hermitianAtom] using hmeas ⟨n,k⟩
  · intro i
    simpa only [hermitianAtom, gueIndexLaw] using (hlaw ⟨n,(.inl i)⟩).map_eq
  · intro p
    simpa only [hermitianAtom, gueIndexLaw] using (hlaw ⟨n,(.inr p)⟩).map_eq

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
noncomputable def TVGaussianExamples.goeIndexLaw (a : Σ n, SymmetricAtomIndex n) : Measure ℝ :=
  gaussianReal 0 (match a.2 with | .inl _ => 2 | .inr _ => 1)

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
theorem TVGaussianExamples.goeIndexProbability (a : Σ n, SymmetricAtomIndex n) : IsProbabilityMeasure (goeIndexLaw a) := by
  unfold goeIndexLaw
  infer_instance


open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
def TVGaussianExamples.printedExample37 : Prop :=
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (M : ∀ n, Ω → HMatrix n),
      ∀ n, GOE P (M n)

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
theorem TVGaussianExamples.prove_printedExample37 : printedExample37 := by
  letI : ∀ a : Σ n, SymmetricAtomIndex n, IsProbabilityMeasure (goeIndexLaw a) := goeIndexProbability
  obtain ⟨Ω,m,P,X,hmeas,hlaw,hind,hprob⟩ := exists_hasLaw_indepFun
    (fun _ : Σ n, SymmetricAtomIndex n => ℝ) goeIndexLaw
  letI := m
  refine ⟨Ω,m,P,fun n ω => symmetricFromAtoms (fun a => X ⟨n,a⟩ ω),?_⟩
  intro n
  unfold GOE WignerSymmetric
  refine ⟨hprob, centeredGaussianAtom _, centeredGaussianAtom _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨2,by norm_num,3,by norm_num,centeredGaussianTail _ (by norm_num),centeredGaussianTail _ (by norm_num)⟩
  · intro ω i j
    exact symmetricReals _ i j
  · simp only [realSymmetricAtom]
    apply iIndepFun.precomp (g := fun a : SymmetricAtomIndex n => (⟨n,a⟩ : Σ n, SymmetricAtomIndex n)) _ hind
    intro a b h
    exact eq_of_heq (Sigma.mk.inj h).2
  · intro k
    simpa only [realSymmetricAtom] using hmeas ⟨n,k⟩
  · intro i
    simpa only [realSymmetricAtom, goeIndexLaw] using (hlaw ⟨n,(.inl i)⟩).map_eq
  · intro j
    simpa only [realSymmetricAtom, goeIndexLaw] using (hlaw ⟨n,(.inr j)⟩).map_eq




open MatrixGapCorrelationReadback09060510 in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
theorem MatrixGapCorrelationReadback09060510.refute_printedEquation5 : ¬ printedEquation5 := by
  obtain ⟨Ω, m, P, M, hG⟩ := TVGaussianExamples.prove_printedExample2
  letI := m
  exact (printedEquations5and8IncompatibleWithSpectrum Ω P M hG).1

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
theorem MatrixGapCorrelationReadback09060510.refute_printedEquation8 : ¬ printedEquation8 := by
  obtain ⟨Ω, m, P, M, hG⟩ := TVGaussianExamples.prove_printedExample2
  letI := m
  exact (printedEquations5and8IncompatibleWithSpectrum Ω P M hG).2

open MatrixGapCorrelationReadback09060510 in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
theorem MatrixGapCorrelationReadback09060510.threeSupportPointsOfGaussian : ThreeSupportPoints (gaussianReal 0 (1/2)) := by
  have h (x : ℝ) : x ∈ (gaussianReal 0 (1/2)).support := by
    have hv : x ∈ (volume : Measure ℝ).support := by rw [Measure.support_eq_univ]; trivial
    exact (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1/2 : ℝ≥0) ≠ 0)).support_mono hv
  exact ⟨-1, 0, 1, h _, h _, h _, by norm_num, by norm_num, by norm_num⟩


open MatrixGapCorrelationReadback09060510 in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
theorem MatrixGapCorrelationReadback09060510.refute_printedTheorem9Endpoint : ¬ printedTheorem9 := by
  intro h
  obtain ⟨Ω, m, P, M, hG⟩ := TVGaussianExamples.prove_printedExample2
  letI := m
  exact printedGapDomainsNotEventually (h Ω P M _ _ hG threeSupportPointsOfGaussian).1.1





open Filter MeasureTheory ProbabilityTheory Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def TVGueCountEquation20.intervalCount20 {n : ℕ} (A : HMatrix n) (I : Set ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin n => eigenvalue (coarse A) j ∈ I)).card


open TVGueCountEquation20 in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped Topology in
open TVRandomMatrices in
def TVGueCountEquation20.printedEquation20 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    (M : ∀ n, Ω → HMatrix n), (∀ n, GUE P (M n)) →
    ∀ I : ℕ → Set ℝ, (∀ n, (I n).OrdConnected) →
    ∃ K > (0 : ℝ), Tendsto (fun n : ℕ =>
      P.real {ω | K * Real.log n <
        |(intervalCount20 (M n ω) (I n) : ℝ) - (∫ x in I n, semicircle x)|}) atTop (𝓝 0)

open TVGueCountEquation20 in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped Topology in
open TVRandomMatrices in
theorem TVGueCountEquation20.refutePrintedEquation20 : ¬ printedEquation20 := by
  intro h
  obtain ⟨Ω, m, P, M, hG⟩ := TVGaussianExamples.prove_printedExample2
  let _ := m
  have : IsProbabilityMeasure P := (hG 0).1
  obtain ⟨K,hK,hLim⟩ := h Ω P M hG (fun _ => univ) (fun _ => Set.ordConnected_univ)
  let c : ℝ := ∫ x in (univ : Set ℝ), semicircle x
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hAsymp := (Real.isLittleO_log_id_atTop.comp_tendsto ht).bound
    (c := (4*K)⁻¹) (by positivity)
  have hLarge : ∀ᶠ n : ℕ in atTop, 4*(|c|+1) ≤ (n : ℝ) :=
    ht.eventually (eventually_ge_atTop _)
  have hBad : ∀ᶠ n : ℕ in atTop, P.real {ω |
      K * Real.log n < |(intervalCount20 (M n ω) univ : ℝ) -
        (∫ x in (univ : Set ℝ), semicircle x)|} = 1 := by
    filter_upwards [hAsymp, hLarge] with n hn hL
    simp only [Function.comp_apply, id_eq, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at hn
    have hm : K * Real.log n ≤ (n:ℝ)/4 := calc
      _ ≤ K * |Real.log n| := mul_le_mul_of_nonneg_left (le_abs_self _) hK.le
      _ ≤ K * ((4*K)⁻¹ * n) := mul_le_mul_of_nonneg_left hn hK.le
      _ = _ := by field_simp
    have hstrict : K * Real.log n < |(n:ℝ)-c| := by
      linarith only [hm, hL, abs_nonneg c, le_abs_self c, le_abs_self ((n:ℝ)-c)]
    have hset : {ω | K * Real.log n <
        |(intervalCount20 (M n ω) univ : ℝ) - (∫ x in (univ : Set ℝ), semicircle x)|} =
        (univ : Set Ω) := by
      ext ω
      have hc : intervalCount20 (M n ω) univ = n := by simp [intervalCount20]
      rw [Set.mem_ofPred_eq, hc]
      exact iff_true_intro hstrict
    rw [hset]
    simp [measureReal_def]
  have hOne := tendsto_const_nhds.congr' (hBad.mono fun _ hn => hn.symm)
  have habsurd : (0:ℝ) = 1 := tendsto_nhds_unique hLim hOne
  norm_num at habsurd





open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices MatrixGapCorrelationReadback09060510 in
open scoped BigOperators ENNReal Topology in
def TVEarlyRemaining.printedTheorem38InheritedEndpoints : Prop :=
  printedTheorem38 ∧
    ∀ (Ω Ξ : Type) [MeasurableSpace Ω] [MeasurableSpace Ξ]
      (P : Measure Ω) (Q : Measure Ξ) (M : ∀ n, Ω → HMatrix n)
      (G : ∀ n, Ξ → HMatrix n) (off diag : Measure ℝ),
      (∀ n, WignerSymmetric P (M n) off diag) → (∀ n, GOE Q (G n)) →
      (∫ x, x^3 ∂off) = 0 → (∫ x, x^4 ∂off) = 3 →
      ∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices MatrixGapCorrelationReadback09060510 in
open scoped BigOperators ENNReal Topology in
theorem TVEarlyRemaining.standardGaussianThirdFourth :
    (∫ x : ℝ, x^3 ∂gaussianReal 0 1) = 0 ∧ (∫ x : ℝ, x^4 ∂gaussianReal 0 1) = 3 := by
  obtain ⟨_,_,_,_,h3,h4⟩ := TVMatchingConvolution.moments_G
  exact ⟨h3,h4⟩

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices MatrixGapCorrelationReadback09060510 in
open scoped BigOperators ENNReal Topology in
theorem TVEarlyRemaining.refute_printedTheorem38InheritedEndpoints : ¬ printedTheorem38InheritedEndpoints := by
  intro h
  obtain ⟨Ω,m,P,M,hGOE⟩ := TVGaussianExamples.prove_printedExample37
  letI := m
  obtain ⟨h3,h4⟩ := standardGaussianThirdFourth
  exact printedGapDomainsNotEventually (h.2 Ω Ω P P M M _ _ hGOE hGOE h3 h4)


open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices MatrixGapCorrelationReadback09060510 in
open scoped BigOperators ENNReal Topology in
theorem TVEarlyRemaining.conditionNumberScaleIdentity {n : ℝ} (hn : 0 < n) (largest smallest : ℝ)
    (hs : smallest ≠ 0) :
    (largest / smallest) / n =
      (largest / (2 * Real.sqrt n)) * (4 / (2 * Real.sqrt n * smallest)) := by
  have hn' := (Real.sqrt_pos.2 hn).ne'
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices MatrixGapCorrelationReadback09060510 in
open scoped BigOperators ENNReal Topology in
noncomputable def TVEarlyRemaining.scaledConditionNumber {n : ℕ} (M : HMatrix n) : ℝ≥0∞ :=
  if M.val.det = 0 then ⊤ else ENNReal.ofReal (matrixConditionNumber M / n)


open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices MatrixGapCorrelationReadback09060510 in
open scoped BigOperators ENNReal Topology in
def TVEarlyRemaining.conditionNumberCommonLimit27 : Prop :=
  ∃ ν : Measure ℝ≥0∞, IsProbabilityMeasure ν ∧ ν {⊤} = 0 ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n)
      (off diag : Measure ℝ),
      (∀ n, Wigner P (M n) off diag) → (∫ x, x^3 ∂off) = 0 →
      ∀ f : BoundedContinuousFunction ℝ≥0∞ ℝ,
        Tendsto (fun n => ∫ ω, f (scaledConditionNumber (M n ω)) ∂P)
          atTop (𝓝 (∫ x, f x ∂ν))




open TVGaussianExamples in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal in
open TVRandomMatrices in
theorem TVGaussianExamples.entryFromAtoms_reconstructs {n : ℕ} (A : HMatrix n) (i j : Fin n) :
    entryFromAtoms (atom A) i j = A.val i j := by
  rcases lt_trichotomy i j with h | h | h
  · simp [entryFromAtoms, atom, h, not_lt_of_ge h.le]
  · subst j
    have hr : (A.val i i).im = 0 := by
      have ht := congrArg Complex.im (A.property.apply i i)
      simp only [Complex.star_def, Complex.conj_im] at ht
      linarith
    apply Complex.ext <;> simp [entryFromAtoms, atom, hr]
  · simpa [entryFromAtoms, atom, h, not_lt_of_ge h.le] using A.property.apply i j

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal in
open TVRandomMatrices in
theorem TVGaussianExamples.measurableEntries {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (M : Ω → HMatrix n) (d o : Measure ℝ) (h : Wigner P M d o) :
    Measurable (fun ω i j => (M ω).val i j) := by
  obtain ⟨_,_,_,_,_,hM,_,_⟩ := h
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp_rw [← entryFromAtoms_reconstructs (M _) i j]
  rcases lt_trichotomy i j with h | h | h
  · simp only [entryFromAtoms, h, dite_true]
    simpa only [Function.comp_def, Complex.measurableEquivRealProd_symm_apply] using
      Complex.measurableEquivRealProd.symm.measurable.comp
      ((hM (.inr (⟨(i,j),h⟩,false))).prodMk (hM (.inr (⟨(i,j),h⟩,true))))
  · subst j
    simp only [entryFromAtoms, lt_irrefl, dite_false]
    exact Complex.continuous_ofReal.measurable.comp (hM (.inl i))
  · simp only [entryFromAtoms, not_lt_of_ge h.le, dite_false, h, dite_true]
    simpa only [Function.comp_def, Complex.measurableEquivRealProd_symm_apply] using continuous_star.measurable.comp
      (Complex.measurableEquivRealProd.symm.measurable.comp
        ((hM (.inr (⟨(j,i),h⟩,false))).prodMk (hM (.inr (⟨(j,i),h⟩,true)))))

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal in
open TVRandomMatrices in
theorem TVGaussianExamples.wigner_pullback {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) [IsProbabilityMeasure Q] (g : Ξ → Ω)
    (h : MeasurePreserving g Q P) {n : ℕ} (M : Ω → HMatrix n) (d o : Measure ℝ) :
    Wigner P M d o → Wigner Q (M ∘ g) d o := by
  rintro ⟨_,hd,ho,hTail,hInd,hMeas,hDiag,hOff⟩
  refine ⟨inferInstance,hd,ho,hTail,?_, ?_, ?_, ?_⟩
  · have hg (k : AtomIndex n) : AEMeasurable (fun ω => atom ((M ∘ g) ω) k) Q :=
      ((hMeas k).comp h.measurable).aemeasurable
    refine (iIndepFun_iff_map_fun_eq_pi_map hg).2 ?_
    have hJoint : (fun ω k => atom ((M ∘ g) ω) k) = (fun ω k => atom (M ω) k) ∘ g := rfl
    have hOne (k : AtomIndex n) : (fun ω => atom ((M ∘ g) ω) k) = (fun ω => atom (M ω) k) ∘ g := rfl
    have hAll : Measurable (fun ω k => atom (M ω) k) := Measurable.of_eval hMeas
    rw [hJoint, ← Measure.map_map hAll h.measurable, h.map_eq, hInd.map_fun_eq_pi_map
      (fun k => (hMeas k).aemeasurable)]
    congr 1
    funext k
    rw [hOne, ← Measure.map_map (hMeas k) h.measurable, h.map_eq]
  · intro k
    exact (hMeas k).comp h.measurable
  · intro i
    change Q.map ((fun ω => atom (M ω) (.inl i)) ∘ g) = o
    rw [← Measure.map_map (hMeas _) h.measurable, h.map_eq, hDiag]
  · intro i
    change Q.map ((fun ω => atom (M ω) (.inr i)) ∘ g) = d
    rw [← Measure.map_map (hMeas _) h.measurable, h.map_eq, hOff]




open MatrixGapCorrelationReadback09060510 in
open TVGaussianExamples TVRandomMatrices in
open MeasureTheory ProbabilityTheory in
open scoped NNReal in
theorem MatrixGapCorrelationReadback09060510.johanssonFamilyExists :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (M : ∀ n, Ω → HMatrix n),
      JohanssonFamily P M := by
  obtain ⟨Ω, m, P, M, hG⟩ := prove_printedExample2
  letI := m
  letI : IsProbabilityMeasure P := (hG 0).1
  let w := fun n (ω : Ω×Ω) => M n ω.1
  let g := fun n (ω : Ω×Ω) => M n ω.2
  let a := gaussianReal 0 (1/2)
  let d := gaussianReal 0 1
  refine ⟨Ω×Ω,inferInstance,P.prod P,g,1,w,g,a,d,by norm_num,by norm_num,?_,?_⟩
  · intro n
    refine ⟨wigner_pullback P (P.prod P) Prod.fst measurePreserving_fst _ a d (hG n),
      wigner_pullback P (P.prod P) Prod.snd measurePreserving_snd _ a d (hG n), ?_⟩
    have hm := measurableEntries P (M n) a d (hG n)
    exact indepFun_prod hm hm
  · intro n ω
    simp [Real.sqrt_one]

open MatrixGapCorrelationReadback09060510 in
open TVGaussianExamples TVRandomMatrices in
open MeasureTheory ProbabilityTheory in
open scoped NNReal in
theorem MatrixGapCorrelationReadback09060510.refute_printedTheorem8Endpoint : ¬ printedTheorem8 := by
  intro h
  obtain ⟨Ω, m, P, M, hM⟩ := johanssonFamilyExists
  letI := m
  exact printedGapDomainsNotEventually (h Ω P M hM).2.1

open MatrixGapCorrelationReadback09060510 in
open TVGaussianExamples TVRandomMatrices in
open MeasureTheory ProbabilityTheory in
open scoped NNReal in
theorem MatrixGapCorrelationReadback09060510.refute_printedRemark31Endpoint : ¬ TVEarlyRemaining.printedGapMomentsRemark31 := by
  intro h
  obtain ⟨Ω, m, P, M, hM⟩ := prove_printedExample2
  letI := m
  exact printedGapDomainsNotEventually (h Ω Ω P P M M _ _ hM hM threeSupportPointsOfGaussian).1




open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
abbrev TVAppendixRemaining.CVector (n : ℕ) := EuclideanSpace ℂ (Fin n)

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
def TVAppendixRemaining.IsMedian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → ℝ) (m : ℝ) : Prop :=
  1/2 ≤ P.real {x | F x ≤ m} ∧ 1/2 ≤ P.real {x | m ≤ F x}

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
abbrev TVAppendixRemaining.CCoordinates (n : ℕ) := Fin n → ℂ

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
noncomputable def TVAppendixRemaining.toEuclid (n : ℕ) (x : CCoordinates n) : CVector n :=
  WithLp.toLp 2 x

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
def TVAppendixRemaining.CProductProbability {n : ℕ} (P : Measure (CCoordinates n)) (U : Fin n → Set ℂ) : Prop :=
  ∃ μ : Fin n → Measure ℂ,
    (∀ i, IsProbabilityMeasure (μ i) ∧ μ i (U i)ᶜ = 0) ∧ P = Measure.pi μ

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
def TVAppendixRemaining.convexLipschitz {n : ℕ} (F : CVector n → ℝ) : Prop :=
  ConvexOn ℝ Set.univ F ∧ LipschitzWith 1 F

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
noncomputable def TVAppendixRemaining.concentrationBound {n : ℕ} (P : Measure (CCoordinates n))
    (F : CVector n → ℝ) (m r K : ℝ) : Prop :=
  P.real {x | r ≤ |F (toEuclid n x) - m|} ≤ 4 * Real.exp (-(r^2)/(16*K^2))


open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
def TVAppendixRemaining.printedTheorem69 : Prop :=
  ∀ (n : ℕ) (P : Measure (CCoordinates n)) (F : CVector n → ℝ) (m r : ℝ),
    CProductProbability P (fun _ => {z | ‖z‖ ≤ 1}) →
    convexLipschitz F → IsMedian P (F ∘ toEuclid n) m → 0 ≤ r →
    concentrationBound P F m r 1


open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
noncomputable def TVAppendixRemaining.printedRemark70 : Prop :=
  ∀ (n : ℕ) (U : Fin n → Set ℂ) (P : Measure (CCoordinates n))
    (F : CVector n → ℝ) (m r : ℝ),
    (∀ i, Metric.diam (U i) = 2) → CProductProbability P U →
    convexLipschitz F → IsMedian P (F ∘ toEuclid n) m → 0 ≤ r →
    concentrationBound P F m r 1


open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
def TVAppendixRemaining.printedEquation108 : Prop :=
  ∀ (n : ℕ) (P : Measure (CCoordinates n)) (F : CVector n → ℝ) (m r K : ℝ),
    0 < K → CProductProbability P (fun _ => {z | ‖z‖ ≤ K}) →
    convexLipschitz F → IsMedian P (F ∘ toEuclid n) m → 0 < r →
    concentrationBound P F m r K

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
noncomputable def TVAppendixRemaining.coarseSemicircleStieltjes (z : ℂ) : ℂ :=
  ∫ y in (-2 : ℝ)..2, (TVRandomMatrices.semicircle y : ℂ) / ((y : ℂ) - z)

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
def TVAppendixRemaining.SemicircleCut : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Set.Icc (-2 : ℝ) 2

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
def TVAppendixRemaining.SemicircleBranch (q : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ q SemicircleCutᶜ ∧
    (∀ z ∉ SemicircleCut, q z ^ 2 = z ^ 2 - 4) ∧
    Tendsto (fun z : ℂ => q z / z) (Filter.cocompact ℂ) (𝓝 1)

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
noncomputable def TVAppendixRemaining.printedRemark67 : Prop :=
  ∃ q : ℂ → ℂ, SemicircleBranch q ∧
    ∀ z ∉ SemicircleCut,
      TVBulk.semicirclePotential z =
        (1 / 2 : ℝ) * (((z - q z) / (z + q z)).re) +
          Real.log ‖(q z + z) / 2‖ ∧
      coarseSemicircleStieltjes z = (-z + q z) / 2

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
noncomputable def TVAppendixRemaining.realificationLaw {n : ℕ} (P : Measure (CCoordinates n)) : Measure (CVector n) :=
  Measure.map (toEuclid n) P

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
def TVAppendixRemaining.rowOrthonormal {N n : ℕ} (A : Fin N → Fin n → ℂ) : Prop :=
  ∀ i j, (∑ k, A i k * star (A j k)) = (if i = j then 1 else 0)

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
noncomputable def TVAppendixRemaining.complexWalk {N n : ℕ} {Ω : Type*} (A : Fin N → Fin n → ℂ)
    (ζ : Fin n → Ω → ℂ) (ω : Ω) : CVector N :=
  WithLp.toLp 2 (fun i => ∑ j, A i j * ζ j ω)

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
def TVAppendixRemaining.printedTheorem44 : Prop :=
  ∃ L c B : ℝ, 0 < L ∧ 0 < c ∧ 0 < B ∧
    ∀ (N n : ℕ), 1 ≤ N → N ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : Fin N → Fin n → ℂ) (ζ : Fin n → Ω → ℂ) (σ C : ℝ),
      rowOrthonormal A → 0 < σ → (∀ i j, ‖A i j‖ ≤ σ) → 1 ≤ C →
      iIndepFun ζ P →
      (∀ j, Measurable (ζ j) ∧ Integrable (ζ j) P ∧
        (∫ ω, ζ j ω ∂P) = 0 ∧ Integrable (fun ω => ‖ζ j ω‖ ^ 2) P ∧
        (∫ ω, ‖ζ j ω‖ ^ 2 ∂P) = 1 ∧ Integrable (fun ω => ‖ζ j ω‖ ^ 3) P ∧
        (∫ ω, ‖ζ j ω‖ ^ 3 ∂P) ≤ C) →
      (∀ (i : Fin N) (t : ℝ), 1 ≤ t →
        P.real {ω | t ≤ ‖complexWalk A ζ ω i‖} ≤ L * (Real.exp (-c*t^2) + C*σ)) ∧
      (∀ t : ℝ, 0 < t → t ≤ Real.sqrt N →
        P.real {ω | ‖complexWalk A ζ ω‖ ≤ t} ≤
          L * ((B*t/Real.sqrt N)^((N/4 : ℕ)) + C*(N:ℝ)^4*(t^3)⁻¹*σ))




open MatrixAudit09060510BerryReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology in
abbrev MatrixAudit09060510BerryReadback.SupCoordinates71 (N : ℕ) := I N → ℝ

open MatrixAudit09060510BerryReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology in
def MatrixAudit09060510BerryReadback.supCoords71 {N : ℕ} (x : E N) : SupCoordinates71 N := fun i => x i

open MatrixAudit09060510BerryReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology in
noncomputable def MatrixAudit09060510BerryReadback.boundaryTube71 {N : ℕ} (ε : ℝ) (U : Set (E N)) : Set (E N) :=
  {x | (frontier U).Nonempty ∧ Metric.infDist (supCoords71 x) (supCoords71 '' frontier U) ≤ ε}

open MatrixAudit09060510BerryReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology in
noncomputable def MatrixAudit09060510BerryReadback.printedDensity71 {N : ℕ} (n : ℕ) (M : Mat N) (x : E N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(quad71 M⁻¹ x)/2) /
    ((2*Real.pi)^n * Real.sqrt M.det))

open MatrixAudit09060510BerryReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology in
def MatrixAudit09060510BerryReadback.matchesPrintedCovariance71 {N n : ℕ}
    (P : Measure (E N)) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → E N) (M : Mat N) : Prop :=
  ∃ h : n = N, ∀ u : E n,
    quad71 M (h ▸ u) = ∫ x, |⟪h ▸ u, x⟫| ^ 2 ∂P ∧
      (∫ x, |⟪h ▸ u, x⟫| ^ 2 ∂P) = ∫ ω, |⟪h ▸ u, S ω⟫| ∂μ

open MatrixAudit09060510BerryReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology in
noncomputable def MatrixAudit09060510BerryReadback.singularGaussianLimit71 {N : ℕ} (M : Mat N) : Prop :=
  ∀ f : BoundedContinuousFunction (E N) ℝ,
    Tendsto (fun t : ℝ => ∫ x, f x ∂gauss71 (M + t • (1 : Mat N))) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, f x ∂gauss71 M))


open MatrixAudit09060510BerryReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology in
noncomputable def MatrixAudit09060510BerryReadback.printedTheorem71Full : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : Fin n → V N) (ζ : Fin n → Ω → ℂ) (C : ℝ),
      input71 μ ζ C →
      (∃! M : Mat N, covariance71 μ (sum71 v ζ) M) ∧
      ∀ M : Mat N, M.PosSemidef → covariance71 μ (sum71 v ζ) M →
      matchesPrintedCovariance71 (n := n) (gauss71 M) μ (sum71 v ζ) M ∧
      (M.det ≠ 0 → gauss71 M = volume.withDensity (printedDensity71 n M)) ∧
      (M.det = 0 → singularGaussianLimit71 M) ∧
      (∀ (ε : ℝ) (U : Set (E N)), 0 < ε → MeasurableSet U →
        let err : ℝ := A*C*(N:ℝ)^(3/2:ℝ)*(ε^3)⁻¹ * ∑ j, ‖v j‖^3
        μ.real {ω | sum71 v ζ ω ∈ U} ≤ (gauss71 M).real (U ∪ boundaryTube71 ε U) + err ∧
        (gauss71 M).real (U \ boundaryTube71 ε U) - err ≤ μ.real {ω | sum71 v ζ ω ∈ U})

open MatrixAudit09060510BerryReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology in
theorem MatrixAudit09060510BerryReadback.refute_printedTheorem71Full : ¬ printedTheorem71Full := by
  intro h
  obtain ⟨A, hA, hfull⟩ := h
  apply refute_printedCovarianceMatched71
  intro n hn Ω _ μ _ v ζ C hin M hM hcov
  obtain ⟨eq, hc⟩ := (hfull n n hn hn Ω μ v ζ C hin).2 M hM hcov |>.1
  have he : eq = rfl := Subsingleton.elim _ _
  rw [he] at hc
  exact hc




open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
def MatrixAudit09060510BerryReadback.printedCovarianceDefinition71 : Prop :=
  ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : Fin n → V N) (ζ : Fin n → Ω → ℂ) (C : ℝ),
      input71 μ ζ C → ∃! M : Mat N, covariance71 μ (sum71 v ζ) M

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.coordinatesMemLp71 {N n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {v : Fin n → V N} {ζ : Fin n → Ω → ℂ} {C : ℝ}
    (h : input71 μ ζ C) (i : I N) : MemLp (fun ω => sum71 v ζ ω i) 2 μ := by
  have hz (l : Fin n) : MemLp (ζ l) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (h.2.2 l).1.aestronglyMeasurable).mpr
      (h.2.2 l).2.2.2.1
  have hs (k : Fin N) : MemLp (fun ω => ∑ j, v j k * ζ j ω) 2 μ := by
    apply memLp_finsetSum
    exact fun l _ => (hz l).const_mul (v l k)
  cases i with
  | inl k => exact (hs k).re
  | inr k => exact (hs k).im

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.secondMomentIsCovariance71 {N : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → E N)
    (hS : ∀ i, MemLp (fun ω => S ω i) 2 μ) :
    covariance71 μ S (fun i j => ∫ ω, S ω i * S ω j ∂μ) := by
  constructor
  · apply Matrix.ext
    intro i j
    change (∫ ω, S ω j * S ω i ∂μ) = ∫ ω, S ω i * S ω j ∂μ
    simp only [mul_comm (S _ j)]
  · intro u
    have hi (i j : I N) : Integrable (fun ω => (u i * u j) * (S ω i * S ω j)) μ :=
      ((hS i).integrable_mul (hS j)).const_mul _
    calc
      _ = ∑ i, ∑ j, ∫ ω, (u i * u j) * (S ω i * S ω j) ∂μ := by
        simp only [quad71, dotProduct, Matrix.mulVec, Finset.mul_sum, integral_const_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∫ ω, ∑ i, ∑ j, (u i * u j) * (S ω i * S ω j) ∂μ := by
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro i _
          exact (integral_finsetSum _ (fun j _ => hi i j)).symm
        · exact fun i _ => integrable_finsetSum _ (fun j _ => hi i j)
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with ω
        rw [sq_abs, PiLp.inner_apply, pow_two, Finset.sum_mul]
        simp only [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.symmetricFromQuadratic71 {N : ℕ} {A B : Mat N}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ u : E N, quad71 A u = quad71 B u) : A = B := by
  let e (i : I N) : E N := WithLp.toLp 2 (Pi.single i 1)
  have hdiag (i : I N) : A i i = B i i := by
    simpa [quad71, e, Matrix.mulVec_single_one] using h (e i)
  apply Matrix.ext
  intro i j
  have hq (M : Mat N) :
      quad71 M (e i + e j) = M i i + M j j + (M i j + M j i) := by
    change (Pi.single i 1 + Pi.single j 1) ⬝ᵥ
      M *ᵥ (Pi.single i 1 + Pi.single j 1) = _
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct,
      Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]
    ring
  have hcross := h (e i + e j)
  rw [hq A, hq B, hdiag i, hdiag j,
    ← Matrix.transpose_apply A i j, hA,
    ← Matrix.transpose_apply B i j, hB] at hcross
  linarith

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.provePrintedCovarianceDefinition71 : printedCovarianceDefinition71 := by
  intro N n _ _ Ω _ μ _ v ζ C h
  let S := sum71 v ζ
  let M : Mat N := fun i j => ∫ ω, S ω i * S ω j ∂μ
  have hM : covariance71 μ S M :=
    secondMomentIsCovariance71 μ S (coordinatesMemLp71 h)
  exact ⟨M, hM, fun A hA => symmetricFromQuadratic71 hA.1 hM.1
    (fun u => (hA.2 u).trans (hM.2 u).symm)⟩


open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
def MatrixAudit09060510BerryReadback.printedGaussianMomentEquality71 : Prop :=
  ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : Fin n → V N) (ζ : Fin n → Ω → ℂ) (C : ℝ),
      input71 μ ζ C → ∀ M : Mat N, M.PosSemidef → covariance71 μ (sum71 v ζ) M →
      matchesPrintedCovariance71 (n := n) (gauss71 M) μ (sum71 v ζ) M

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.refutePrintedGaussianMomentEquality71 : ¬ printedGaussianMomentEquality71 := by
  intro h
  apply refute_printedCovarianceMatched71
  intro n hn Ω _ μ _ v ζ C hin M hM hcov
  obtain ⟨eq, hc⟩ := h n n hn hn Ω μ v ζ C hin M hM hcov
  have he : eq = rfl := Subsingleton.elim _ _
  rw [he] at hc
  exact hc


open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
def MatrixAudit09060510BerryReadback.printedGaussianProbabilityBounds71 : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : Fin n → V N) (ζ : Fin n → Ω → ℂ) (C : ℝ),
      input71 μ ζ C → ∀ M : Mat N, M.PosSemidef → covariance71 μ (sum71 v ζ) M →
      ∀ (ε : ℝ) (U : Set (E N)), 0 < ε → MeasurableSet U →
        let err : ℝ := A*C*(N:ℝ)^(3/2:ℝ)*(ε^3)⁻¹ * ∑ j, ‖v j‖^3
        μ.real {ω | sum71 v ζ ω ∈ U} ≤ (gauss71 M).real (U ∪ boundaryTube71 ε U) + err ∧
        (gauss71 M).real (U \ boundaryTube71 ε U) - err ≤ μ.real {ω | sum71 v ζ ω ∈ U}


open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
def MatrixAudit09060510BerryReadback.printedNonsingularDensity71 : Prop :=
  ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : Fin n → V N) (ζ : Fin n → Ω → ℂ) (C : ℝ),
      input71 μ ζ C → ∀ M : Mat N, M.PosSemidef → covariance71 μ (sum71 v ζ) M →
      M.det ≠ 0 → gauss71 M = volume.withDensity (printedDensity71 n M)

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
noncomputable def MatrixAudit09060510BerryReadback.rademacherProduct71 (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.pi (fun _ : Fin n => rademacher71)

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
instance (n : ℕ) : IsProbabilityMeasure (rademacherProduct71 n) := by
  unfold rademacherProduct71
  infer_instance

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.productEval71 {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun x : Fin n → ℂ => x i) (rademacherProduct71 n) rademacher71 :=
  measurePreserving_eval (fun _ : Fin n => rademacher71) i

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.productIntegral71 {n : ℕ} (i : Fin n) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : ℂ → F) (hf : StronglyMeasurable f) :
    (∫ x, f (x i) ∂rademacherProduct71 n) = (1/2:ℝ) • f 1 + (1/2:ℝ) • f (-1) := by
  have hm := productEval71 i
  rw [← integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable, hm.map_eq]
  exact rademacherIntegral71 f

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.rademacherProductSigned71 {n : ℕ} (i : Fin n) :
    ∀ᵐ x ∂rademacherProduct71 n, x i = 1 ∨ x i = -1 := by
  have h : ∀ᵐ z ∂rademacher71, z = 1 ∨ z = -1 := by
    rw [ae_iff]
    simp [rademacher71, bernoulliMeasure_def, Measure.dirac_apply]
  exact (productEval71 i).quasiMeasurePreserving.ae h

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.rademacherProductInput71 (n : ℕ) :
    input71 (rademacherProduct71 n) (fun i x => x i) 1 := by
  have hind : iIndepFun (fun (i : Fin n) (x : Fin n → ℂ) => x i) (rademacherProduct71 n) := by
    simpa [rademacherProduct71] using
      (iIndepFun_pi (μ := fun _ : Fin n => rademacher71) (X := fun _ => id)
        (fun _ => aemeasurable_id))
  refine ⟨le_rfl, hind, fun j => ?_⟩
  have hi {F : Type} [NormedAddCommGroup F] (f : ℂ → F) (hf : StronglyMeasurable f) :
      Integrable (fun x => f (x j)) (rademacherProduct71 n) :=
    ((productEval71 j).integrable_comp hf.aestronglyMeasurable).mpr
      (integrable_bernoulliMeasure 1 (-1) half71 f)
  have h2 : StronglyMeasurable (fun z : ℂ => ‖z‖^2) := by fun_prop
  have h3 : StronglyMeasurable (fun z : ℂ => ‖z‖^3) := by fun_prop
  refine ⟨measurable_pi_apply j, hi id stronglyMeasurable_id, ?_,
    hi (fun z : ℂ => ‖z‖^2) h2, ?_, hi (fun z : ℂ => ‖z‖^3) h3, ?_⟩
  · calc
      (∫ x, x j ∂rademacherProduct71 n) =
          (1/2:ℝ) • (1:ℂ) + (1/2:ℝ) • (-1:ℂ) :=
        productIntegral71 j id stronglyMeasurable_id
      _ = 0 := by simp [smul_neg]
  · rw [productIntegral71 j (fun z => ‖z‖^2) (by fun_prop)]
    norm_num
  · rw [productIntegral71 j (fun z => ‖z‖^3) (by fun_prop)]
    norm_num

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
def MatrixAudit09060510BerryReadback.rademacherPlaneVectors71 {n : ℕ} (j : Fin n) : V 1 :=
  WithLp.toLp 2 (fun _ => if j.val = 0 then 1 else if j.val = 1 then Complex.I else 0)

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.planeCovariance71 {n : ℕ} (i j : Fin n) (hne : i ≠ j)
    (hS : ∀ x : Fin n → ℂ, ∀ a : Fin 1,
      ∑ l, rademacherPlaneVectors71 l a * x l = x i + Complex.I * x j) :
    covariance71 (rademacherProduct71 n) (sum71 rademacherPlaneVectors71 (fun l x => x l))
      (1 : Mat 1) := by
  let S := sum71 rademacherPlaneVectors71 (fun l (x : Fin n → ℂ) => x l)
  have hmem := coordinatesMemLp71 (v := rademacherPlaneVectors71) (rademacherProductInput71 n)
  have hc := secondMomentIsCovariance71 (rademacherProduct71 n) S hmem
  have hre : ∀ k : Fin n, Measurable (fun x : Fin n → ℂ => (x k).re) :=
    fun k => Complex.continuous_re.measurable.comp (measurable_pi_apply k)
  have hmean (k : Fin n) :
      (∫ x, (x k).re ∂rademacherProduct71 n) = 0 := by
    rw [productIntegral71 k Complex.re (by fun_prop)]
    norm_num
  have hind : IndepFun (fun x : Fin n → ℂ => (x i).re) (fun x => (x j).re)
      (rademacherProduct71 n) :=
    ((rademacherProductInput71 n).2.1.indepFun hne).comp
      Complex.continuous_re.measurable Complex.continuous_re.measurable
  have hcross : (∫ x, (x i).re * (x j).re ∂rademacherProduct71 n) = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral (hre i).aestronglyMeasurable
      (hre j).aestronglyMeasurable, hmean i, hmean j, mul_zero]
  have hsq (k : Fin n) :
      (∫ x, (x k).re * (x k).re ∂rademacherProduct71 n) = 1 := by
    rw [productIntegral71 k (fun z => z.re * z.re) (by fun_prop)]
    norm_num
  have hcoords : ∀ᵐ x ∂rademacherProduct71 n, ∀ a : I 1,
      S x a = Sum.elim (fun _ => (x i).re) (fun _ => (x j).re) a := by
    filter_upwards [rademacherProductSigned71 i, rademacherProductSigned71 j] with x hi hj a
    have hii : (x i).im = 0 := by rcases hi with hi | hi <;> simp [hi]
    have hji : (x j).im = 0 := by rcases hj with hj | hj <;> simp [hj]
    cases a <;> simp [S, sum71, realify71, hS, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, hii, hji]
  have hid : (fun a b : I 1 => ∫ x, S x a * S x b ∂rademacherProduct71 n) = (1 : Mat 1) := by
    ext a b
    rw [show (∫ x, S x a * S x b ∂rademacherProduct71 n) =
        ∫ x, Sum.elim (fun _ => (x i).re) (fun _ => (x j).re) a *
            Sum.elim (fun _ => (x i).re) (fun _ => (x j).re) b ∂rademacherProduct71 n
      from integral_congr_ae (hcoords.mono fun x hx => congrArg₂ (· * ·) (hx a) (hx b))]
    cases a <;> cases b <;> simp [Matrix.one_apply, hsq, hcross,
      mul_comm (_ : ℝ) (_ : ℝ)] <;> apply Subsingleton.elim
  rwa [hid] at hc

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
noncomputable def MatrixAudit09060510BerryReadback.densityFactor71 : ℝ≥0∞ := ENNReal.ofReal ((2*Real.pi)⁻¹)

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.densityFactorNotOne71 : densityFactor71 ≠ 1 := by
  rw [show (1:ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
  intro he
  have hEq := congrArg ENNReal.toReal he
  unfold densityFactor71 at hEq
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by norm_num)] at hEq
  have hex : 2*Real.pi = 1 := by
    simpa using congrArg (fun x : ℝ => x⁻¹) hEq
  linarith [Real.pi_gt_three]

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.printedDensityScale71 {N : ℕ} (M : Mat N) :
    printedDensity71 3 M = densityFactor71 • printedDensity71 2 M := by
  funext x
  unfold printedDensity71 densityFactor71
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [div_eq_mul_inv, pow_succ, mul_inv_rev]
  ring

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.refutePrintedNonsingularDensity71 : ¬ printedNonsingularDensity71 := by
  intro h
  have h2 := h 1 2 (by decide) (by decide) (Fin 2 → ℂ) (rademacherProduct71 2)
    rademacherPlaneVectors71 (fun i x => x i) 1 (rademacherProductInput71 2)
    1 Matrix.PosSemidef.one
    (planeCovariance71 (0 : Fin 2) 1 (by decide) (by
      intro x a
      simp [Fin.sum_univ_two, rademacherPlaneVectors71])) (by simp)
  have h3 := h 1 3 (by decide) (by decide) (Fin 3 → ℂ) (rademacherProduct71 3)
    rademacherPlaneVectors71 (fun i x => x i) 1 (rademacherProductInput71 3)
    1 Matrix.PosSemidef.one
    (planeCovariance71 (0 : Fin 3) 1 (by decide) (by
      intro x a
      simp [Fin.sum_univ_three, rademacherPlaneVectors71])) (by simp)
  have hmeas := congrArg (fun μ : Measure (E 1) => μ Set.univ)
    (calc
      gauss71 (1 : Mat 1) = volume.withDensity (printedDensity71 3 1) := h3
      _ = densityFactor71 • volume.withDensity (printedDensity71 2 1) := by
        rw [printedDensityScale71, withDensity_smul' _ _ (by simp [densityFactor71])]
      _ = densityFactor71 • gauss71 (1 : Mat 1) := congrArg (densityFactor71 • ·) h2.symm)
  apply densityFactorNotOne71
  have : IsProbabilityMeasure (gauss71 (1 : Mat 1)) := by unfold gauss71; infer_instance
  simpa using hmeas.symm


open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
def MatrixAudit09060510BerryReadback.printedNormalizedSingularLimit71 : Prop :=
  ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : Fin n → V N) (ζ : Fin n → Ω → ℂ) (C : ℝ),
      input71 μ ζ C → ∀ M : Mat N, M.PosSemidef → covariance71 μ (sum71 v ζ) M →
      M.det = 0 → singularGaussianLimit71 M

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
open scoped MatrixOrder Matrix.Norms.L2Operator in
set_option maxHeartbeats 600000 in
theorem MatrixAudit09060510BerryReadback.singularNormalizedLimit71 {N : ℕ} (M : Mat N) (hM : M.PosSemidef) :
    singularGaussianLimit71 M := by
  intro f
  let regularized := fun t : ℝ => M + t • (1 : Mat N)
  let applyRoot := fun A : Mat N => Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A)
  have hInt (A : Mat N) : (∫ x, f x ∂gauss71 A) =
      ∫ x, f (applyRoot A x) ∂stdGaussian (E N) := by
    unfold gauss71 multivariateGaussian
    simp only [zero_add]
    exact integral_map (applyRoot A).continuous.measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable
  have hReg : Continuous regularized := by unfold regularized; fun_prop
  have hRegNonneg : Set.MapsTo regularized (Set.Ici (0:ℝ)) {A | 0 ≤ A} := by
    intro t ht
    exact (hM.add (Matrix.PosSemidef.one.smul ht)).nonneg
  have hSqrt : ContinuousWithinAt (fun t => CFC.sqrt (regularized t)) (Set.Ici 0) 0 :=
    (CFC.continuousOn_sqrt.comp hReg.continuousOn hRegNonneg) 0 Set.self_mem_Ici
  simp only [hInt]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (Filter.Eventually.of_forall fun t =>
      (f.continuous.comp (applyRoot (regularized t)).continuous).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun x =>
      f.norm_coe_le_norm _) (integrable_const _) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have hCont : Continuous (fun A : Mat N => Matrix.toEuclideanCLM (𝕜 := ℝ) A x) := by
    let L : Mat N →ₗ[ℝ] (E N →L[ℝ] E N) :=
      Matrix.toEuclideanCLM.toAlgEquiv.toLinearMap
    exact L.continuous_of_finiteDimensional.clm_apply continuous_const
  have hAt : Tendsto (fun t => CFC.sqrt (regularized t)) (𝓝[>] (0:ℝ))
      (𝓝 (CFC.sqrt (regularized 0))) :=
    hSqrt.mono Set.Ioi_subset_Ici_self
  have ht := (f.continuous.comp hCont).continuousAt.tendsto.comp hAt
  simpa [regularized, applyRoot, Function.comp_def] using ht

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.provePrintedNormalizedSingularLimit71 : printedNormalizedSingularLimit71 := by
  intro N n _ _ Ω _ μ _ v ζ C _ M hM _ _
  exact singularNormalizedLimit71 M hM


open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
def MatrixAudit09060510BerryReadback.printedSingularDensity71 : Prop :=
  ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : Fin n → V N) (ζ : Fin n → Ω → ℂ) (C : ℝ),
      input71 μ ζ C → ∀ M : Mat N, M.PosSemidef → covariance71 μ (sum71 v ζ) M →
      M.det = 0 → ∀ f : BoundedContinuousFunction (E N) ℝ,
      Tendsto (fun t : ℝ =>
        ∫ x, f x ∂volume.withDensity (printedDensity71 n (M + t • (1 : Mat N))))
        (𝓝[>] (0:ℝ)) (𝓝 (∫ x, f x ∂gauss71 M))

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.zeroPlaneCovariance71 (n : ℕ) :
    covariance71 (rademacherProduct71 n)
      (sum71 (fun _ : Fin n => (0 : V 1)) (fun i x => x i)) (0 : Mat 1) := by
  constructor
  · simp [Matrix.IsSymm]
  · intro u
    have hS (x : Fin n → ℂ) : sum71 (fun _ : Fin n => (0 : V 1)) (fun i x => x i) x = 0 := by
      ext a
      cases a <;> simp [sum71, realify71]
    simp [quad71, hS]

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
theorem MatrixAudit09060510BerryReadback.refutePrintedSingularDensity71 : ¬ printedSingularDensity71 := by
  intro h
  have hi2 := h 1 2 (by decide) (by decide) (Fin 2 → ℂ) (rademacherProduct71 2)
    (fun _ => 0) (fun i x => x i) 1 (rademacherProductInput71 2)
    0 Matrix.PosSemidef.zero (zeroPlaneCovariance71 2) (by simp) 1
  have hi3 := h 1 3 (by decide) (by decide) (Fin 3 → ℂ) (rademacherProduct71 3)
    (fun _ => 0) (fun i x => x i) 1 (rademacherProductInput71 3)
    0 Matrix.PosSemidef.zero (zeroPlaneCovariance71 3) (by simp) 1
  have hprob : IsProbabilityMeasure (gauss71 (0 : Mat 1)) := by unfold gauss71; infer_instance
  have hOne (ν : Measure (E 1)) : (∫ x, (1 : BoundedContinuousFunction (E 1) ℝ) x ∂ν) =
      ν.real Set.univ := by
    change (∫ _ : E 1, (1:ℝ) ∂ν) = _
    simp [integral_const]
  have hMass : (gauss71 (0 : Mat 1)).real Set.univ = 1 := by simp [measureReal_def]
  simp only [hOne, hMass, zero_add] at hi2 hi3
  have hEq (t : ℝ) :
      (volume.withDensity (printedDensity71 3 (t • (1 : Mat 1)))).real Set.univ =
        densityFactor71.toReal *
          (volume.withDensity (printedDensity71 2 (t • (1 : Mat 1)))).real Set.univ := by
    rw [printedDensityScale71, withDensity_smul' _ _ (by simp [densityFactor71]),
      measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul]
    rfl
  have hi := (tendsto_const_nhds (x := densityFactor71.toReal)).mul hi2
  have hi' := tendsto_nhds_unique (hi3.congr' (Eventually.of_forall hEq)) hi
  apply densityFactorNotOne71
  have hFinite : densityFactor71 ≠ ⊤ := by simp [densityFactor71]
  exact (ENNReal.toReal_eq_toReal_iff' hFinite ENNReal.one_ne_top).mp (by simpa using hi'.symm)




open TVAppendixRemaining in
open MeasureTheory Set in
open scoped ENNReal NNReal in
noncomputable def TVAppendixRemaining.shrinkCoordinates {n : ℕ} (K : ℝ) (x : CCoordinates n) : CCoordinates n :=
  fun i => K⁻¹ • x i

open TVAppendixRemaining in
open MeasureTheory Set in
open scoped ENNReal NNReal in
noncomputable def TVAppendixRemaining.rescaleObservable {n : ℕ} (F : CVector n → ℝ) (K : ℝ)
    (x : CVector n) : ℝ := K⁻¹ * F (K • x)

open TVAppendixRemaining in
open MeasureTheory Set in
open scoped ENNReal NNReal in
theorem TVAppendixRemaining.scaledProductProbability {n : ℕ} (K : ℝ) (hK : 0 < K)
    (P : Measure (CCoordinates n)) (hP : CProductProbability P (fun _ => {z | ‖z‖ ≤ K})) :
    CProductProbability (P.map (shrinkCoordinates K)) (fun _ => {z | ‖z‖ ≤ 1}) := by
  obtain ⟨μ,hμ,rfl⟩ := hP
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).1
  have hmeas : Measurable (fun z : ℂ => K⁻¹ • z) := continuous_const_smul (K⁻¹ : ℝ) |>.measurable
  refine ⟨fun i => (μ i).map (fun z : ℂ => K⁻¹ • z), ?_, ?_⟩
  · intro i
    refine ⟨inferInstance, ?_⟩
    have hsets : (fun z : ℂ => K⁻¹ • z) ⁻¹' {z : ℂ | ‖z‖ ≤ 1}ᶜ = {z : ℂ | ‖z‖ ≤ K}ᶜ := by
      ext z
      simp only [mem_preimage, mem_compl_iff, mem_setOf_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hK)]
      rw [inv_mul_eq_div, div_le_iff₀ hK, one_mul]
    rw [Measure.map_apply hmeas (isClosed_le continuous_norm continuous_const).measurableSet.compl, hsets]
    exact (hμ i).2
  · exact Measure.pi_map_pi (fun _ => hmeas.aemeasurable)

open TVAppendixRemaining in
open MeasureTheory Set in
open scoped ENNReal NNReal in
theorem TVAppendixRemaining.scaledConvexLipschitz {n : ℕ} (K : ℝ) (hK : 0 < K)
    (F : CVector n → ℝ) (hF : convexLipschitz F) : convexLipschitz (rescaleObservable F K) := by
  refine ⟨?_, ?_⟩
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have hf := hF.1.2 (mem_univ (K • x)) (mem_univ (K • y)) ha hb hab
    change K⁻¹ * F (K • (a • x + b • y)) ≤
      a * (K⁻¹ * F (K • x)) + b * (K⁻¹ * F (K • y))
    rw [smul_add, smul_comm K a, smul_comm K b]
    calc
      _ ≤ K⁻¹ * (a * F (K • x) + b * F (K • y)) := mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hK.le)
      _ = _ := by ring
  · have hLip := hF.2
    rw [lipschitzWith_iff_dist_le_mul] at hLip ⊢
    intro x y
    simp only [rescaleObservable, NNReal.coe_one, one_mul]
    have h := hLip (K • x) (K • y)
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul] at h
    simp only [NNReal.coe_one, one_mul, Real.norm_eq_abs, abs_of_pos hK] at h
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hK), dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hK.le)).trans_eq (by
      rw [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul])

open TVAppendixRemaining in
open MeasureTheory Set in
open scoped ENNReal NNReal in
theorem TVAppendixRemaining.observableOnShrunkCoordinates {n : ℕ} (F : CVector n → ℝ) {K : ℝ}
    (hK : K ≠ 0) (x : CCoordinates n) :
    rescaleObservable F K (toEuclid n (shrinkCoordinates K x)) = F (toEuclid n x) / K := by
  change K⁻¹ * F (K • toEuclid n (K⁻¹ • x)) = _
  rw [show toEuclid n (K⁻¹ • x) = K⁻¹ • toEuclid n x by rfl, smul_smul,
    mul_inv_cancel₀ hK, one_smul, inv_mul_eq_div]

open TVAppendixRemaining in
open MeasureTheory Set in
open scoped ENNReal NNReal in
theorem TVAppendixRemaining.dilation108_of_unitDisk69 (ht : printedTheorem69) : printedEquation108 := by
  intro n P F m r K hK hP hF hmedian hr
  let shrink := shrinkCoordinates (n := n) K
  let F' := rescaleObservable F K
  let Q := P.map shrink
  have hShrink : Measurable shrink := by
    apply Measurable.of_eval
    intro i
    exact (continuous_const_smul (K⁻¹ : ℝ)).measurable.comp (measurable_pi_apply i)
  have hE : Continuous (toEuclid n) := PiLp.continuous_toLp 2 _
  have hf' := scaledConvexLipschitz K hK F hF
  have hObs : Continuous (F' ∘ toEuclid n) := hf'.2.continuous.comp hE
  have hm : IsMedian Q (F' ∘ toEuclid n) (m/K) := by
    have hL : MeasurableSet {x | (F' ∘ toEuclid n) x ≤ m/K} :=
      (isClosed_le hObs continuous_const).measurableSet
    have hR : MeasurableSet {x | m/K ≤ (F' ∘ toEuclid n) x} :=
      (isClosed_le continuous_const hObs).measurableSet
    have hMapL : Q.real {x | (F' ∘ toEuclid n) x ≤ m/K} =
        P.real {x | (F ∘ toEuclid n) x ≤ m} := by
      simp only [Measure.real,Q]
      rw [Measure.map_apply hShrink hL]
      apply congrArg (fun s => (P s).toReal)
      ext x
      simp only [mem_preimage, mem_setOf_eq, Function.comp_apply, F', shrink,
        observableOnShrunkCoordinates F hK.ne']
      exact div_le_div_iff_of_pos_right hK
    have hMapR : Q.real {x | m/K ≤ (F' ∘ toEuclid n) x} =
        P.real {x | m ≤ (F ∘ toEuclid n) x} := by
      simp only [Measure.real,Q]
      rw [Measure.map_apply hShrink hR]
      apply congrArg (fun s => (P s).toReal)
      ext x
      simp only [mem_preimage, mem_setOf_eq, Function.comp_apply, F', shrink,
        observableOnShrunkCoordinates F hK.ne']
      exact div_le_div_iff_of_pos_right hK
    exact ⟨hMapL.symm ▸ hmedian.1, hMapR.symm ▸ hmedian.2⟩
  have hTail : MeasurableSet {x | r/K ≤ |F' (toEuclid n x) - m/K|} :=
    (isClosed_le continuous_const (hObs.sub continuous_const).abs).measurableSet
  have hEq : Q.real {x | r/K ≤ |F' (toEuclid n x)-m/K|} =
      P.real {x | r ≤ |F (toEuclid n x)-m|} := by
    simp only [Measure.real,Q]
    rw [Measure.map_apply hShrink hTail]
    apply congrArg (fun s => (P s).toReal)
    ext x
    simp only [mem_preimage, mem_setOf_eq, F', shrink, observableOnShrunkCoordinates F hK.ne']
    rw [← sub_div, abs_div, abs_of_pos hK]
    exact div_le_div_iff_of_pos_right hK
  have h := ht n Q F' (m/K) (r/K) (scaledProductProbability K hK P hP) hf' hm (div_nonneg hr.le hK.le)
  unfold concentrationBound at h ⊢
  rw [hEq] at h
  convert h using 2 <;> field_simp

open TVAppendixRemaining in
open MeasureTheory Set in
open scoped ENNReal NNReal in
theorem TVAppendixRemaining.unitDisk69_of_dilation108 (hd : printedEquation108) : printedTheorem69 := by
  intro n P F m r hP hF hm hr
  rcases eq_or_lt_of_le hr with rfl | hr
  · obtain ⟨μ,hμ,rfl⟩ := hP
    letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).1
    simp [concentrationBound]
  · exact hd n P F m r 1 zero_lt_one hP hF hm hr

open TVAppendixRemaining in
open MeasureTheory Set in
open scoped ENNReal NNReal in
theorem TVAppendixRemaining.talagrandUnitDiskIffDilation : printedTheorem69 ↔ printedEquation108 :=
  ⟨dilation108_of_unitDisk69, unitDisk69_of_dilation108⟩



open MatrixSpectralReadback09060510 in
open Set Matrix in
open scoped BigOperators Matrix ComplexOrder in
def MatrixSpectralReadback09060510.rayleighSphere {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ V ∧ spectralMass x = 1}

open MatrixSpectralReadback09060510 in
open Set Matrix in
open scoped BigOperators Matrix ComplexOrder in
lemma MatrixSpectralReadback09060510.spectralMass_real_smul {n : ℕ} (r : ℝ) (x : Fin n → ℂ) :
    spectralMass ((r : ℂ) • x) = r^2 * spectralMass x := by
  unfold spectralMass
  rw [Finset.mul_sum]
  congr 1
  funext j
  simp [Complex.normSq_mul, Complex.normSq_ofReal, pow_two]

open MatrixSpectralReadback09060510 in
open Set Matrix in
open scoped BigOperators Matrix ComplexOrder in
lemma MatrixSpectralReadback09060510.normalizedRayleighSphere {n : ℕ} {V : Submodule ℂ (Fin n → ℂ)}
    {x : Fin n → ℂ} (hx : x ∈ V) (h0 : x ≠ 0) :
    ∃ r : ℝ, ((r : ℂ) • x) ∈ rayleighSphere V := by
  let d := spectralMass x
  let r := (Real.sqrt d)⁻¹
  have hd : 0 < d := spectralMass_pos h0
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  refine ⟨r, V.smul_mem _ hx, ?_⟩
  rw [spectralMass_real_smul]
  change (Real.sqrt d)⁻¹ ^ 2 * d = 1
  rw [inv_pow, Real.sq_sqrt hd.le]
  exact inv_mul_cancel₀ hd.ne'

open MatrixSpectralReadback09060510 in
open Set Matrix in
open scoped BigOperators Matrix ComplexOrder in
lemma MatrixSpectralReadback09060510.spectralMass_continuous {n : ℕ} : Continuous (@spectralMass n) := by
  unfold spectralMass
  exact continuous_finsetSum _ (fun j _ => Complex.continuous_normSq.comp (continuous_apply j))

open MatrixSpectralReadback09060510 in
open Set Matrix in
open scoped BigOperators Matrix ComplexOrder in
lemma MatrixSpectralReadback09060510.spectralQuadratic_continuous {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (spectralQuadratic A) := by
  unfold spectralQuadratic
  apply Complex.continuous_re.comp
  unfold dotProduct Matrix.mulVec
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul
  · exact continuous_star.comp (continuous_apply j)
  · exact continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_apply k))

open MatrixSpectralReadback09060510 in
open Set Matrix in
open scoped BigOperators Matrix ComplexOrder in
lemma MatrixSpectralReadback09060510.rayleighSphere_compact {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    IsCompact (rayleighSphere V) := by
  have hc : IsClosed (rayleighSphere V) :=
    V.isClosed_of_finiteDimensional.inter (isClosed_eq spectralMass_continuous continuous_const)
  apply (isCompact_closedBall (0 : Fin n → ℂ) 1).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have hsq : Complex.normSq (x j) ≤ 1 := by
    rw [← hx.2]
    exact Finset.single_le_sum (fun a _ => Complex.normSq_nonneg (x a)) (Finset.mem_univ j)
  rw [Complex.norm_def]
  exact (Real.sqrt_le_sqrt hsq).trans (by norm_num)

open MatrixSpectralReadback09060510 in
open Set Matrix in
open scoped BigOperators Matrix ComplexOrder in
def MatrixSpectralReadback09060510.actualRayleighMaximum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (V : Submodule ℂ (Fin n → ℂ)) (m : ℝ) : Prop :=
  IsGreatest (spectralQuadratic A '' rayleighSphere V) m


open MatrixSpectralReadback09060510 in
open Set Matrix in
open scoped BigOperators Matrix ComplexOrder in
def MatrixSpectralReadback09060510.printedMinimax : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (i : Fin n),
     (∀ V : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ V = i.val + 1 →
       ∃ r, actualRayleighMaximum A V r) ∧
     IsLeast {r | ∃ V : Submodule ℂ (Fin n → ℂ),
       Module.finrank ℂ V = i.val + 1 ∧ actualRayleighMaximum A V r}
       (increasingEigenvalue hA i)

open MatrixSpectralReadback09060510 in
open Set Matrix in
open scoped BigOperators Matrix ComplexOrder in
theorem MatrixSpectralReadback09060510.prove_printedMinimax : printedMinimax := by
  intro n A hA i
  obtain ⟨L,H,hdL,hdH,hL,hH⟩ := eigenvalueBands hA i
  have witness (V : Submodule ℂ (Fin n → ℂ)) (hV : Module.finrank ℂ V = i.val+1) :
      ∃ x ∈ rayleighSphere V, increasingEigenvalue hA i ≤ spectralQuadratic A x := by
    have hdim : n < Module.finrank ℂ V + Module.finrank ℂ H := by
      rw [hV,hdH]
      have := i.isLt
      omega
    obtain ⟨x,hxV,hxH,h0⟩ := subspaceIntersection V H hdim
    obtain ⟨r,hr⟩ := normalizedRayleighSphere hxV h0
    refine ⟨(r : ℂ) • x, hr, ?_⟩
    simpa only [hr.2,mul_one] using hH ((r:ℂ) • x) (H.smul_mem _ hxH)
  have hmax (V : Submodule ℂ (Fin n → ℂ)) (hV : Module.finrank ℂ V = i.val+1) :
      ∃ r, actualRayleighMaximum A V r := by
    obtain ⟨x,hx,_⟩ := witness V hV
    obtain ⟨y,hy,hmaxy⟩ := (rayleighSphere_compact V).exists_isMaxOn ⟨x,hx⟩
      (spectralQuadratic_continuous A).continuousOn
    refine ⟨spectralQuadratic A y, ⟨⟨y,hy,rfl⟩, ?_⟩⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hmaxy hz
  refine ⟨hmax, ⟨?_,?_⟩⟩
  · obtain ⟨r,hr⟩ := hmax L hdL
    obtain ⟨x,hx,hlo⟩ := witness L hdL
    have h1 : increasingEigenvalue hA i ≤ r := hlo.trans (hr.2 ⟨x,hx,rfl⟩)
    obtain ⟨y,hy,rfl⟩ := hr.1
    have h2 : spectralQuadratic A y ≤ increasingEigenvalue hA i := by
      simpa only [hy.2,mul_one] using hL y hy.1
    exact ⟨L,hdL,le_antisymm h1 h2 ▸ hr⟩
  · rintro r ⟨V,hV,hr⟩
    obtain ⟨x,hx,hlo⟩ := witness V hV
    exact hlo.trans (hr.2 ⟨x,hx,rfl⟩)


open MatrixSpectralReadback09060510 in
open Set Matrix in
open scoped BigOperators Matrix ComplexOrder in
def MatrixSpectralReadback09060510.printedRankOneSigns : Prop :=
  ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian), B.rank = 1 →
    ((∀ x, 0 ≤ spectralQuadratic B x) →
      ∀ i j : Fin n, j.val = i.val+1 →
        increasingEigenvalue hA i ≤ increasingEigenvalue (hA.add hB) i ∧
        increasingEigenvalue (hA.add hB) i ≤ increasingEigenvalue hA j) ∧
    ((∀ x, spectralQuadratic B x ≤ 0) →
      ∀ i j : Fin n, j.val = i.val+1 →
        increasingEigenvalue hA i ≤ increasingEigenvalue (hA.add hB) j ∧
        increasingEigenvalue (hA.add hB) j ≤ increasingEigenvalue hA j)

open MatrixSpectralReadback09060510 in
open Set Matrix in
open scoped BigOperators Matrix ComplexOrder in
theorem MatrixSpectralReadback09060510.prove_printedRankOneSigns : printedRankOneSigns := by
  intro n A B hA hB hRank
  let K := LinearMap.ker B.mulVecLin
  have hDim := B.mulVecLin.finrank_range_add_finrank_ker
  have hRank' : Module.finrank ℂ (LinearMap.range B.mulVecLin) = 1 := by
    have h := B.rank_eq_finrank_range_toLin (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))
    rw [Matrix.toLin_eq_toLin'] at h
    change B.rank = Module.finrank ℂ (LinearMap.range B.mulVecLin) at h
    exact h.symm.trans hRank
  have hK : n ≤ Module.finrank ℂ K + 1 := by
    have hn : Module.finrank ℂ (Fin n → ℂ) = n := by simp
    rw [hRank', hn] at hDim
    change n ≤ Module.finrank ℂ (LinearMap.ker B.mulVecLin) + 1
    omega
  have hEq : ∀ x ∈ K, spectralQuadratic A x = spectralQuadratic (A+B) x := by
    intro x hx
    have hz : B *ᵥ x = 0 := hx
    rw [spectralQuadratic_add]
    simp [spectralQuadratic,hz]
  constructor
  · intro hp i j hij
    have hOrder (x : Fin n → ℂ) : spectralQuadratic A x ≤ spectralQuadratic (A+B) x := by
      rw [spectralQuadratic_add]
      linarith [hp x]
    have hi := interlacingOfQuadraticOrder hA (hA.add hB) K hK hOrder hEq
    exact ⟨hi.1 i, hi.2 i j hij⟩
  · intro hn i j hij
    have hOrder (x : Fin n → ℂ) : spectralQuadratic (A+B) x ≤ spectralQuadratic A x := by
      rw [spectralQuadratic_add]
      linarith [hn x]
    have hi := interlacingOfQuadraticOrder (hA.add hB) hA K hK hOrder
      (fun x hx => (hEq x hx).symm)
    exact ⟨hi.2 i j hij, hi.1 j⟩



open Matrix in
open scoped BigOperators Matrix ComplexConjugate in
noncomputable def TVMatrixNormComparisons.adjointRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) :
    EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j => conj (A i j))

open TVMatrixNormComparisons in
open Matrix in
open scoped BigOperators Matrix ComplexConjugate in
noncomputable def TVMatrixNormComparisons.frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)

open TVMatrixNormComparisons in
open Matrix in
open scoped BigOperators Matrix ComplexConjugate in
open scoped Matrix.Norms.L2Operator in
noncomputable def TVMatrixNormComparisons.operator {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ := ‖A‖


open TVMatrixNormComparisons in
open Matrix in
open scoped BigOperators Matrix ComplexConjugate in
def TVMatrixNormComparisons.printedMatrixNormComparisons : Prop :=
  ∀ (m n l : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin l) ℂ),
    frobenius (A*B) ≤ frobenius A * operator B ∧
    operator B ≤ frobenius B ∧
    frobenius (A*B) ≤ frobenius A * frobenius B

open TVMatrixNormComparisons in
open Matrix in
open scoped BigOperators Matrix ComplexConjugate in
theorem TVMatrixNormComparisons.frobeniusSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    frobenius A ^ 2 = ∑ i, ‖adjointRow A i‖ ^ 2 := by
  unfold frobenius
  have hsum : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [Real.sq_sqrt hsum]
  simp [EuclideanSpace.norm_sq_eq, adjointRow]

open TVMatrixNormComparisons in
open Matrix in
open scoped BigOperators Matrix ComplexConjugate in
theorem TVMatrixNormComparisons.frobeniusAsPrintedTrace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    frobenius A = Real.sqrt (A*Aᴴ).trace.re := by
  unfold frobenius Matrix.trace
  change _ = Real.sqrt (Complex.reAddGroupHom (∑ i, (A*Aᴴ).diag i))
  rw [map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Matrix.conjTranspose_apply, Complex.mul_conj, Complex.sq_norm]

open TVMatrixNormComparisons in
open Matrix in
open scoped BigOperators Matrix ComplexConjugate in
open scoped Matrix.Norms.L2Operator in
theorem TVMatrixNormComparisons.frobeniusMulOperator {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin l) ℂ) :
    frobenius (A * B) ≤ frobenius A * operator B := by
  have hrow (i : Fin m) : ‖adjointRow (A*B) i‖ ≤ operator B * ‖adjointRow A i‖ := by
    have he :
        (EuclideanSpace.equiv (Fin l) ℂ).symm (Bᴴ *ᵥ adjointRow A i) =
          adjointRow (A * B) i := by
      ext j
      simp [adjointRow, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.conjTranspose_apply, map_sum, map_mul, mul_comm]
    have hb := Bᴴ.l2_opNorm_mulVec (adjointRow A i)
    rw [he, Matrix.l2_opNorm_conjTranspose] at hb
    exact hb
  have hF : 0 ≤ frobenius A := Real.sqrt_nonneg _
  have hAB : 0 ≤ frobenius (A * B) := Real.sqrt_nonneg _
  have hOp : 0 ≤ operator B := norm_nonneg B
  rw [← sq_le_sq₀ hAB (mul_nonneg hF hOp), mul_pow,
    frobeniusSq, frobeniusSq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simpa [mul_pow, mul_comm] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hOp (norm_nonneg _))).mpr (hrow i)

open TVMatrixNormComparisons in
open Matrix in
open scoped BigOperators Matrix ComplexConjugate in
open scoped Matrix.Norms.L2Operator in
theorem TVMatrixNormComparisons.operatorLeFrobenius {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) :
    operator B ≤ frobenius B := by
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    B.toEuclideanLin.toContinuousLinearMap
  have hF : 0 ≤ frobenius B := Real.sqrt_nonneg _
  change ‖L‖ ≤ _
  refine L.opNorm_le_bound hF fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hF (norm_nonneg _)),
    mul_pow, EuclideanSpace.norm_sq_eq (L x), frobeniusSq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hi : inner ℂ (adjointRow B i) x = (L x) i := by
    change inner ℂ (adjointRow B i) x = (B *ᵥ x) i
    simp [PiLp.inner_apply, adjointRow, Matrix.mulVec, dotProduct, RCLike.inner_apply, mul_comm]
  rw [← hi, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (norm_inner_le_norm _ _)

open TVMatrixNormComparisons in
open Matrix in
open scoped BigOperators Matrix ComplexConjugate in
theorem TVMatrixNormComparisons.provePrintedMatrixNormComparisons : printedMatrixNormComparisons := by
  intro m n l A B
  have hfirst := frobeniusMulOperator A B
  have hsecond := operatorLeFrobenius B
  exact ⟨hfirst, hsecond, hfirst.trans (mul_le_mul_of_nonneg_left hsecond (Real.sqrt_nonneg _))⟩




open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.nonorthogonalToEveryEigenvector {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (X : EuclideanSpace ℂ (Fin m)) : Prop :=
  ∀ (a : ℝ) (v : EuclideanSpace ℂ (Fin m)), v ≠ 0 →
    M *ᵥ ⇑v = (a : ℂ) • ⇑v → ⟪v, X⟫_ℂ ≠ 0


open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
def MatrixSpectralReadback09060510.printedLemma40AllEigenvectors : Prop :=
  ∀ (m : ℕ) (A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (hA : A.IsHermitian)
    (hM : (topMinor A).IsHermitian) (u : SpectralBasis m),
    basisEigenvectors hM u → nonorthogonalToEveryEigenvector (topMinor A) (truncatedLastCol A) →
    ∀ i : Fin (m+1),
      (∀ j, increasingEigenvalue hM j ≠ increasingEigenvalue hA i) ∧
      (∑ j, ‖⟪u j, truncatedLastCol A⟫_ℂ‖^2 /
        (increasingEigenvalue hM j-increasingEigenvalue hA i)) =
        (A (Fin.last m) (Fin.last m)).re - increasingEigenvalue hA i

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
theorem MatrixSpectralReadback09060510.prove_printedLemma40AllEigenvectors : printedLemma40AllEigenvectors := by
  intro m A hA hM u hu hAll i
  let w := hA.eigenvectorBasis (spectralIndex i)
  let x := w (Fin.last m)
  let v : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun j => w j.castSucc)
  let a := A (Fin.last m) (Fin.last m)
  let lam := increasingEigenvalue hA i
  let X := truncatedLastCol A
  let M := topMinor A
  let T := M.toEuclideanLin
  have hEig : A *ᵥ ⇑w = (lam : ℂ) • ⇑w := hA.mulVec_eigenvectorBasis (spectralIndex i)
  have hTL : T v + x • X = (lam : ℂ) • v := by
    ext j
    change (M *ᵥ ⇑v) j + x * X j = (lam : ℂ) * v j
    have h := congrFun hEig j.castSucc
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, M, v, X, x, topMinor,
      truncatedLastCol, mul_comm x (A j.castSucc (Fin.last m))] using h
  have hLR : ⟪X, v⟫_ℂ + a*x = (lam : ℂ)*x := by
    have h := congrFun hEig (Fin.last m)
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at h
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hConj (j : Fin m) : star (A j.castSucc (Fin.last m)) = A (Fin.last m) j.castSucc :=
      hA.apply (Fin.last m) j.castSucc
    change (∑ j : Fin m, w j.castSucc * star (A j.castSucc (Fin.last m))) + a*x = _
    simpa only [hConj, a, x, Pi.smul_apply, smul_eq_mul, mul_comm _ (A (Fin.last m) _)] using h
  have hx : x ≠ 0 := by
    intro hx0
    have hv : v ≠ 0 := by
      intro hv0
      have hw : w = 0 := by
        ext p
        refine Fin.lastCases ?_ (fun j => ?_) p
        · exact hx0
        · change w j.castSucc = 0
          have hz := congrArg (fun y : EuclideanSpace ℂ (Fin m) => y j) hv0
          exact hz
      exact hA.eigenvectorBasis.toBasis.ne_zero (spectralIndex i) hw
    have hV : M *ᵥ ⇑v = (lam : ℂ) • ⇑v := by
      rw [hx0, zero_smul, add_zero] at hTL
      change WithLp.toLp 2 (M *ᵥ ⇑v) = (lam : ℂ) • v at hTL
      exact congrArg (fun y : EuclideanSpace ℂ (Fin m) => ⇑y) hTL
    have hZero : ⟪X,v⟫_ℂ = 0 := by simpa [hx0] using hLR
    have hvx : ⟪v,X⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hZero]; simp
    exact hAll lam v hv hV hvx
  have hSym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hCoord (j : Fin m) :
      ((increasingEigenvalue hM j-lam : ℝ) : ℂ) * ⟪u j,v⟫_ℂ = -x * ⟪u j,X⟫_ℂ := by
    have hu' : T (u j) = (increasingEigenvalue hM j : ℂ) • u j := by
      change WithLp.toLp 2 (M *ᵥ ⇑(u j)) = _
      rw [hu j]
      rfl
    have h := congrArg (fun y => ⟪u j,y⟫_ℂ) hTL
    rw [inner_add_right, inner_smul_right, ← hSym (u j) v, hu', inner_smul_left,
      inner_smul_right, Complex.conj_ofReal] at h
    push_cast
    linear_combination h
  have hgap (j : Fin m) : increasingEigenvalue hM j ≠ lam := by
    intro he
    have h := hCoord j
    rw [he, sub_self, Complex.ofReal_zero, zero_mul] at h
    have hu0 : u j ≠ 0 := u.toBasis.ne_zero j
    exact (mul_ne_zero (neg_ne_zero.mpr hx) (hAll (increasingEigenvalue hM j) _ hu0 (hu j))) h.symm
  refine ⟨hgap, ?_⟩
  have hInner : ⟪X,v⟫_ℂ = ∑ j, star ⟪u j,X⟫_ℂ * ⟪u j,v⟫_ℂ := by
    rw [← u.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    change u.repr v j * star (u.repr X j) = _
    rw [u.repr_apply_apply, u.repr_apply_apply, mul_comm]
  have hSum : ⟪X,v⟫_ℂ = -x *
      ((∑ j, ‖⟪u j,X⟫_ℂ‖^2 / (increasingEigenvalue hM j-lam) : ℝ) : ℂ) := by
    rw [hInner, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    let d : ℝ := increasingEigenvalue hM j-lam
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (hgap j)
    have hdv : ⟪u j,v⟫_ℂ = (-x * ⟪u j,X⟫_ℂ) / (d:ℂ) := by
      apply (eq_div_iff hd).mpr
      simpa only [d, mul_comm ⟪u j,v⟫_ℂ] using hCoord j
    have hn : ((‖⟪u j,X⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = star ⟪u j,X⟫_ℂ * ⟪u j,X⟫_ℂ := by
      rw [Complex.ofReal_pow]
      exact (Complex.conj_mul' _).symm
    rw [hdv, Complex.ofReal_div, hn]
    ring
  rw [hSum] at hLR
  let q : ℝ := ∑ j, ‖⟪u j,X⟫_ℂ‖^2 / (increasingEigenvalue hM j-lam)
  change -x*(q:ℂ)+a*x = (lam:ℂ)*x at hLR
  have hAlgebra : ((a - q)-(lam:ℂ))*x = 0 := by linear_combination hLR
  have he : a - (q:ℂ) = (lam:ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hAlgebra).resolve_right hx)
  have hre := congrArg Complex.re he
  change q = a.re-lam
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith




open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
abbrev TVAppendixProjectionMoments.ProjectionMatrix (n : ℕ) :=
  {P : Matrix (Fin n) (Fin n) ℂ // P.IsHermitian ∧ P * P = P}

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
def TVAppendixProjectionMoments.offDiagonalTerm {n : ℕ} (P : ProjectionMatrix n) (x : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, if i = j then 0 else P.val i j * x i * star (x j)

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
noncomputable def TVAppendixProjectionMoments.offDiagonalCoefficientMass {n : ℕ} (P : ProjectionMatrix n) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else ‖P.val i j‖ ^ 2


open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
def TVAppendixProjectionMoments.printedOffDiagonalMoment : Prop :=
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : Fin n → Ω → ℂ) (K : ℝ) (P : ProjectionMatrix n),
    iIndepFun ξ μ →
    (∀ i, Measurable (ξ i) ∧ (∫ ω, ξ i ω ∂μ) = 0 ∧
      (∫ ω, ‖ξ i ω‖ ^ 2 ∂μ) = 1 ∧ (∀ᵐ ω ∂μ, ‖ξ i ω‖ ≤ K) ∧
      10 * ((∫ ω, ‖ξ i ω‖ ^ 4 ∂μ) + 1) ≤ K) →
    (∫ ω, ‖offDiagonalTerm P (fun i => ξ i ω)‖ ^ 2 ∂μ) = offDiagonalCoefficientMass P

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
noncomputable def TVAppendixProjectionMoments.halfB : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
noncomputable def TVAppendixProjectionMoments.radB : Measure ℂ := bernoulliMeasure 1 (-1) halfB

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
instance : IsProbabilityMeasure radB := by unfold radB; infer_instance

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
noncomputable def TVAppendixProjectionMoments.inputB : Measure (Fin 2 → ℂ) := Measure.pi (fun _ : Fin 2 => radB)

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
instance : IsProbabilityMeasure inputB := by unfold inputB; infer_instance

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
noncomputable def TVAppendixProjectionMoments.Pavg : ProjectionMatrix 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => 1/2
  refine ⟨A, Matrix.IsHermitian.ext_iff.mpr (fun _ _ => by simp [A]), ?_⟩
  ext i j
  change (∑ _k : Fin 2, (1/2 : ℂ) * (1/2 : ℂ)) = 1/2
  norm_num [Fin.sum_univ_two]

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
theorem TVAppendixProjectionMoments.radB_signed : ∀ᵐ z ∂radB, z = 1 ∨ z = -1 := by
  rw [ae_iff]
  simp [radB, bernoulliMeasure_def, Measure.dirac_apply]

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
theorem TVAppendixProjectionMoments.evalB_preserving (i : Fin 2) :
    MeasurePreserving (fun x : Fin 2 → ℂ => x i) inputB radB :=
  measurePreserving_eval (fun _ : Fin 2 => radB) i

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
theorem TVAppendixProjectionMoments.evalB_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (i : Fin 2) (f : ℂ → E) (hf : StronglyMeasurable f) :
    (∫ x, f (x i) ∂inputB) = (1/2:ℝ) • f 1 + (1/2:ℝ) • f (-1) := by
  have hm := evalB_preserving i
  have hmap : (∫ z, f z ∂(Measure.map (fun x : Fin 2 → ℂ => x i) inputB)) =
      ∫ x, f (x i) ∂inputB := integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable
  rw [← hmap, hm.map_eq, radB, integral_bernoulliMeasure]
  norm_num [halfB]

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
theorem TVAppendixProjectionMoments.evalB_signed (i : Fin 2) : ∀ᵐ x ∂inputB, x i = 1 ∨ x i = -1 :=
  (evalB_preserving i).quasiMeasurePreserving.ae radB_signed

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
theorem TVAppendixProjectionMoments.evalB_hasMoments (i : Fin 2) :
    Measurable (fun x : Fin 2 → ℂ => x i) ∧
      (∫ x, x i ∂inputB) = 0 ∧
      (∫ x, ‖x i‖ ^ 2 ∂inputB) = 1 ∧
      (∀ᵐ x ∂inputB, ‖x i‖ ≤ 20) ∧
      10 * ((∫ x, ‖x i‖ ^ 4 ∂inputB) + 1) ≤ 20 := by
  refine ⟨measurable_pi_apply i, ?_, ?_, ?_, ?_⟩
  · rw [show (∫ x, x i ∂inputB) = (1/2:ℝ) • (1:ℂ) + (1/2:ℝ) • (-1:ℂ) from
      evalB_integral i id stronglyMeasurable_id]
    simp [smul_neg]
  · rw [evalB_integral i (fun z : ℂ => ‖z‖^2) (by fun_prop)]
    norm_num
  · filter_upwards [evalB_signed i] with x hx
    rcases hx with h | h <;> rw [h] <;> norm_num
  · rw [evalB_integral i (fun z : ℂ => ‖z‖^4) (by fun_prop)]
    norm_num

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
theorem TVAppendixProjectionMoments.Pavg_secondMoment :
    (∫ x, ‖offDiagonalTerm Pavg x‖ ^ 2 ∂inputB) = 1 := by
  have h : (fun x => ‖offDiagonalTerm Pavg x‖ ^ 2) =ᵐ[inputB] fun _ => (1:ℝ) := by
    filter_upwards [evalB_signed 0, evalB_signed 1] with x hx hy
    rcases hx with h0 | h0 <;> rcases hy with h1 | h1 <;>
      norm_num [offDiagonalTerm, Fin.sum_univ_two, Pavg, h0,h1]
  rw [integral_congr_ae h, integral_const]
  simp

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
theorem TVAppendixProjectionMoments.Pavg_coefficientMass : offDiagonalCoefficientMass Pavg = 1/2 := by
  norm_num [offDiagonalCoefficientMass, Pavg, Fin.sum_univ_two]

open TVAppendixProjectionMoments in
open MeasureTheory ProbabilityTheory Set in
open scoped Matrix BigOperators ENNReal NNReal in
theorem TVAppendixProjectionMoments.refute_printedOffDiagonalMoment : ¬ printedOffDiagonalMoment := by
  intro h
  have hi : iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℂ) => x i) inputB := by
    unfold inputB
    simpa only [id_eq] using
      (iIndepFun_pi (μ := fun _ : Fin 2 => radB) (X := fun _ => id) (fun _ => aemeasurable_id))
  have hc := h 2 (Fin 2 → ℂ) inputB (fun i x => x i) 20 Pavg hi evalB_hasMoments
  rw [Pavg_secondMoment, Pavg_coefficientMass] at hc
  norm_num at hc




open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
def TVTechnicalCounting.upperLawContinuous {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → HMatrix n) (active : Upper n → Prop) : Prop :=
  ∀ k : Upper n, active k →
    (k.val.1 = k.val.2 →
      Measure.map (fun ω => ((A ω).val k.val.1 k.val.2).re) P ≪ volume) ∧
    (k.val.1 < k.val.2 → Measure.map (fun ω => (A ω).val k.val.1 k.val.2) P ≪ volume)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
def TVTechnicalCounting.bulkSequence (eps : ℝ) {n k : ℕ} (idx : Fin k → Fin n) : Prop :=
  StrictMono idx ∧ ∀ j, eps * (n : ℝ) ≤ (idx j).val+1 ∧
    ((idx j).val+1 : ℝ) ≤ (1-eps) * n

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
def TVTechnicalCounting.zeroedAtom {n : ℕ} (p q : Fin n) (k : Upper n) : Prop :=
  (k.val.1 = p ∧ k.val.2 = q) ∨ (k.val.1 = q ∧ k.val.2 = p)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
def TVTechnicalCounting.zeroedMatrixLaw {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → HMatrix n) (p q : Fin n) (C : ℝ) : Prop :=
  (∀ i j, Measurable (fun ω => (A ω).val i j)) ∧
  iIndepFun (fun (k : Upper n) ω => (A ω).val k.val.1 k.val.2) P ∧
  (∀ᵐ ω ∂P, ∀ i j, ‖(A ω).val i j‖ ≤ Real.sqrt n * (Real.log n)^C) ∧
  (∀ᵐ ω ∂P, (A ω).val p q = 0 ∧ (A ω).val q p = 0) ∧
  (∀ k : Upper n, ¬ zeroedAtom p q k → (∫ ω, (A ω).val k.val.1 k.val.2 ∂P) = 0 ∧
    (∫ ω, ‖(A ω).val k.val.1 k.val.2‖^2 ∂P) = 1) ∧
  upperLawContinuous P A (fun k => ¬ zeroedAtom p q k)


open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
def TVTechnicalCounting.printedProposition48 : Prop :=
  ∀ (eps eps₁ C C₁ : ℝ) (k : ℕ), 0 < eps → 0 < eps₁ → 1 ≤ C → 1 ≤ C₁ → 1 ≤ k →
    ∀ a > (0 : ℝ), ∃ B > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : ℂ → Ω → HMatrix n) (p q : Fin n) (idx : Fin k → Fin n),
      bulkSequence eps idx → zeroedMatrixLaw P (A 0) p q C →
      (∀ ω, TVReplacement.MatrixFamily (fun z => A z ω)
        (Pi.single p 1) (Pi.single q 1)) →
      P.real {ω | ¬ TVReplacement.GoodConfiguration (fun z => A z ω)
          (Pi.single p 1) (Pi.single q 1) eps₁ C₁ idx} ≤ B * (n : ℝ)^(-a)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
def TVTechnicalCounting.simpleAt {n : ℕ} (A : HMatrix n) (i : Fin n) : Prop :=
  ∀ j : Fin n, j ≠ i → increasingEigenvalue A j ≠ increasingEigenvalue A i


open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
noncomputable def TVTechnicalCounting.fineQ {n : ℕ} (M : HMatrix n) (i : Fin n) : ℝ :=
  TVReplacement.qValue (TVRandomMatrices.fine M) i

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
def TVTechnicalCounting.printedLemma49 : Prop :=
  ∃ cₘₐₓ > (0 : ℝ), ∀ c ε C C' : ℝ, 0 < c → c ≤ cₘₐₓ → 0 < ε → ε < 1 →
  0 < C → 0 < C' → ∀ k : ℕ, 1 ≤ k →
  ∃ a > (0 : ℝ), ∃ B > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (M : Ω → HMatrix n) (idx : Fin k → Fin n),
      TVRandomMatrices.C0 P M C C' →
      TVRandomMatrices.UniformBoundedAtoms P M ((Real.log n)^(C+1)) →
      upperLawContinuous P M (fun _ => True) → bulkSequence ε idx →
      ∀ j : Fin k, P.real {ω | ¬ (simpleAt (TVRandomMatrices.fine (M ω)) (idx j) ∧
        fineQ (M ω) (idx j) ≤ (n : ℝ)^c)} ≤ B * (n : ℝ)^(-a)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
noncomputable def TVTechnicalCounting.matrixStieltjes {n : ℕ} (W : HMatrix n) (z : ℂ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i : Fin n, ((increasingEigenvalue W i : ℂ) - z)⁻¹

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
noncomputable def TVTechnicalCounting.printSemicircleStieltjes (z : ℂ) : ℂ :=
  ∫ x in Set.Icc (-2 : ℝ) 2, (semicircleDensity x : ℂ) / ((x : ℂ)-z)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
def TVTechnicalCounting.printedLemma64 : Prop :=
  ∀ eps > (0 : ℝ), ∃ D > (0 : ℝ),
    ∀ L delta : ℝ, 0 < L → 0 < delta →
      ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
        (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
        (M : ∀ n, Ω n → HMatrix n) (eta : ℕ → ℝ),
        (∀ a > (0 : ℝ), ∃ B > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
          1/(n:ℝ) ≤ eta n → eta n ≤ 1/10 →
          ∀ z : ℂ, |z.re| ≤ L → eta n ≤ z.im →
            (P n).real {ω | delta <
              ‖matrixStieltjes (coarseScale (M n ω)) z - printSemicircleStieltjes z‖} ≤
              B*(n:ℝ)^(-a)) →
        ∀ a > (0 : ℝ), ∃ B > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
          1/(n:ℝ) ≤ eta n → eta n ≤ 1/10 →
          ∀ I : Set ℝ, I.OrdConnected → I ⊆ Set.Icc (-L+eps) (L-eps) →
            max (2*eta n) (eta n / delta * Real.log (1/delta)) ≤ volume.real I →
            (P n).real {ω | D*delta*(n:ℝ)*volume.real I <
              |(eigenvalueCount (coarseScale (M n ω)) I : ℝ) - (n:ℝ) *
                (∫ x in I, semicircleDensity x)|} ≤ B*(n:ℝ)^(-a)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
noncomputable def TVTechnicalCounting.removedRowQuadratic {n : ℕ} (W : HMatrix (n+1))
    (k : Fin (n+1)) (z : ℂ) : ℂ :=
  let a : Fin n → ℂ := fun i => W.val k (k.succAbove i)
  let Wk := W.val.submatrix k.succAbove k.succAbove
  dotProduct (fun i => conj (a i)) ((Wk - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *ᵥ a)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
def TVTechnicalCounting.printedProposition65 : Prop :=
  ∀ eps > (0 : ℝ), ∃ D > (0 : ℝ), ∀ a > (0 : ℝ), ∃ B > (0 : ℝ),
    ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (M : Ω → HMatrix (n+1)) (K : ℝ),
      BoundedHermitianLaw P M K → SizeBound eps K (n+1) →
      ∀ (z : ℂ) (k : Fin (n+1)), z.re ≤ 2-eps/2 → 0 < z.im →
        K^2 * (Real.log (n+1))^19 / (n+1:ℝ) ≤ z.im →
        P.real {ω | D / Real.log (n+1) <
          ‖removedRowQuadratic (coarseScale (M ω)) k z - matrixStieltjes (coarseScale (M ω)) z‖} ≤
          B * (n+1:ℝ)^(-a)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
def TVTechnicalCounting.printedProposition66 : Prop :=
  ∀ eps > (0 : ℝ), ∃ D > (0 : ℝ), ∀ a > (0 : ℝ), ∃ B > (0 : ℝ),
    ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (M : Ω → HMatrix n) (K : ℝ), BoundedHermitianLaw P M K → SizeBound eps K n →
      ∀ I : Set ℝ, I.OrdConnected → ENNReal.ofReal (K^2*(Real.log n)^2/n) ≤ volume I →
        P.real {ω | ENNReal.ofReal (D*(n:ℝ)) * volume I <
          (eigenvalueCount (coarseScale (M ω)) I : ℝ≥0∞)} ≤ B * (n:ℝ)^(-a)



open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
abbrev MatrixAudit09060510GoodConfigScaleReadback.Dim (m : ℕ) := 4*m
open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
abbrev MatrixAudit09060510GoodConfigScaleReadback.Mat (m : ℕ) := Matrix (Fin (Dim m)) (Fin (Dim m)) ℂ

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
def MatrixAudit09060510GoodConfigScaleReadback.middle48 (m : ℕ) (hm : 0 < m) : Fin (Dim m) := ⟨2*m-1,by change 2*m-1 < 4*m; omega⟩
open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
def MatrixAudit09060510GoodConfigScaleReadback.low48 {m : ℕ} (j : Fin m) : Fin (Dim m) := ⟨j.val,by have := j.isLt; change j.val < 4*m; omega⟩
open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
def MatrixAudit09060510GoodConfigScaleReadback.high48 {m : ℕ} (j : Fin m) : Fin (Dim m) :=
  ⟨j.val+3*m,by have := j.isLt; change j.val+3*m < 4*m; omega⟩

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
def MatrixAudit09060510GoodConfigScaleReadback.pairs48 (m : ℕ) : Fin m ⊕ Fin m ↪ Fin (Dim m) where
  toFun := Sum.elim low48 high48
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have hv := congrArg (fun i : Fin (Dim m) => i.val) h
        exact congrArg Sum.inl (Fin.ext hv)
      | inr b =>
        have hv : a.val = b.val+3*m := congrArg Fin.val h
        have := a.isLt
        omega
    | inr a =>
      cases b with
      | inl b =>
        have hv : a.val+3*m = b.val := congrArg Fin.val h
        have := b.isLt
        omega
      | inr b =>
        have hv : a.val+3*m = b.val+3*m := congrArg Fin.val h
        exact congrArg Sum.inr (Fin.ext (by omega))

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
noncomputable def MatrixAudit09060510GoodConfigScaleReadback.rate48 (m : ℕ) (ε : ℝ) : ℝ := (Dim m:ℝ)^(-ε)
open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
noncomputable def MatrixAudit09060510GoodConfigScaleReadback.floor48 (m : ℕ) (ε : ℝ) : ℝ := 2*(m:ℝ)^3*(rate48 m ε)^2

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
def MatrixAudit09060510GoodConfigScaleReadback.separation48 (m : ℕ) (hm : 0 < m) (ε : ℝ) (lam : Fin (Dim m) → ℝ) : Prop :=
  ∀ i, (Dim m:ℝ)^ε ≤ |(i.val:ℝ)-(middle48 m hm).val| →
    rate48 m ε * |(i.val:ℝ)-(middle48 m hm).val| ≤ |lam i-lam (middle48 m hm)|

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
theorem MatrixAudit09060510GoodConfigScaleReadback.zeroEligible48 (m : ℕ) (ε C₁ : ℝ) :
    ‖(0:ℂ)‖ ≤ (Dim m:ℝ)^(1/2+ε) ∧ ∃ a b : ℤ,
      (0:ℂ).re = (a:ℝ)*(Dim m:ℝ)^(-C₁) ∧ (0:ℂ).im = (b:ℝ)*(Dim m:ℝ)^(-C₁) := by
  refine ⟨?_,0,0,by simp,by simp⟩
  rw [norm_zero]
  positivity

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
theorem MatrixAudit09060510GoodConfigScaleReadback.energyFloor48 (m : ℕ) (hm : 0 < m) (ε : ℝ) (lam : Fin (Dim m) → ℝ)
    (hthreshold : (Dim m:ℝ)^ε ≤ m) (hmono : Monotone lam)
    (hsep : separation48 m hm ε lam) : floor48 m ε ≤ ∑ i, (lam i)^2 := by
  classical
  have hb := show 0 ≤ rate48 m ε by unfold rate48; positivity
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hpair (j : Fin m) : 2*(m:ℝ)^2*(rate48 m ε)^2 ≤ (lam (low48 j))^2+(lam (high48 j))^2 := by
    let mid := middle48 m hm
    have hj := j.isLt
    have hLidx : low48 j ≤ mid := by
      change j.val ≤ 2*m-1
      omega
    have hRidx : mid ≤ high48 j := by
      change 2*m-1 ≤ j.val+3*m
      omega
    have hLdis : (m:ℝ) ≤ (mid.val:ℝ)-(low48 j).val := by
      have hnat : m + (low48 j).val ≤ mid.val := by change m+j.val ≤ 2*m-1; omega
      have hreal : (m:ℝ)+(low48 j).val ≤ mid.val := by exact_mod_cast hnat
      linarith
    have hRdis : (m:ℝ) ≤ ((high48 j).val:ℝ)-mid.val := by
      have hnat : m + mid.val ≤ (high48 j).val := by change m+(2*m-1) ≤ j.val+3*m; omega
      have hreal : (m:ℝ)+mid.val ≤ (high48 j).val := by exact_mod_cast hnat
      linarith
    have hLdis' : (m:ℝ) ≤ |((low48 j).val:ℝ)-mid.val| := by
      rw [abs_sub_comm,abs_of_nonneg (hm0.trans hLdis)]
      exact hLdis
    have hRdis' : (m:ℝ) ≤ |((high48 j).val:ℝ)-mid.val| := by
      rw [abs_of_nonneg (hm0.trans hRdis)]
      exact hRdis
    have hL := (mul_le_mul_of_nonneg_left hLdis' hb).trans (hsep _ (hthreshold.trans hLdis'))
    have hR := (mul_le_mul_of_nonneg_left hRdis' hb).trans (hsep _ (hthreshold.trans hRdis'))
    change rate48 m ε*(m:ℝ) ≤ |lam (low48 j)-lam mid| at hL
    change rate48 m ε*(m:ℝ) ≤ |lam (high48 j)-lam mid| at hR
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hmono hLidx))] at hL
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono hRidx))] at hR
    have hgap : 2*(m:ℝ)*rate48 m ε ≤ lam (high48 j)-lam (low48 j) := by linarith
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2*(m:ℝ)*rate48 m ε by positivity) hgap 2
    nlinarith only [hsq,sq_nonneg (lam (high48 j)+lam (low48 j))]
  calc
    floor48 m ε = ∑ _ : Fin m, 2*(m:ℝ)^2*(rate48 m ε)^2 := by simp [floor48]; ring
    _ ≤ ∑ j : Fin m, ((lam (low48 j))^2+(lam (high48 j))^2) := Finset.sum_le_sum (fun j _ => hpair j)
    _ = ∑ i : Fin m ⊕ Fin m, (lam (pairs48 m i))^2 := by
      rw [Fintype.sum_sum_type,Finset.sum_add_distrib]
      rfl
    _ ≤ ∑ i, (lam i)^2 := by
      rw [← Finset.sum_map Finset.univ (pairs48 m) (fun i => (lam i)^2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
noncomputable def MatrixAudit09060510GoodConfigScaleReadback.ascending48 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian)
    (i : Fin n) : ℝ := h.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i.rev)

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
theorem MatrixAudit09060510GoodConfigScaleReadback.ascendingMonotone48 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) :
    Monotone (ascending48 h) := by
  intro i j hij
  apply h.eigenvalues₀_antitone
  change j.rev.val ≤ i.rev.val
  exact Fin.rev_le_rev.mpr hij

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
theorem MatrixAudit09060510GoodConfigScaleReadback.sumAscending48 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) :
    ∑ i, (ascending48 h i)^2 = ∑ i, (h.eigenvalues i)^2 := by
  unfold ascending48 Matrix.IsHermitian.eigenvalues
  let e := (Fin.revPerm (n := n)).trans (finCongr (Fintype.card_fin n).symm)
  have he := Equiv.sum_comp e (fun i => (h.eigenvalues₀ i)^2)
  have hf := Equiv.sum_comp
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) : Fin (Fintype.card (Fin n)) ≃ Fin n).symm
    (fun i => (h.eigenvalues₀ i)^2)
  exact he.trans hf.symm

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
noncomputable def MatrixAudit09060510GoodConfigScaleReadback.entrySquares48 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖^2

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
theorem MatrixAudit09060510GoodConfigScaleReadback.traceSquares48 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) :
    (Matrix.trace (A*A)).re = entrySquares48 A := by
  unfold Matrix.trace entrySquares48 Matrix.diag
  simp only [Matrix.mul_apply]
  change Complex.reAddGroupHom (∑ i, ∑ j, A i j*A j i) = _
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hsym : A j i = star (A i j) := (h.apply j i).symm
  change (A i j*A j i).re = _
  rw [hsym,Complex.mul_re,Complex.sq_norm]
  simp [Complex.normSq_apply]

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
theorem MatrixAudit09060510GoodConfigScaleReadback.spectralSquares48 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) :
    ∑ i, (ascending48 h i)^2 = entrySquares48 A := by
  rw [sumAscending48,← traceSquares48 h]
  let D := Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ h.eigenvalues)
  let U := star h.eigenvectorUnitary
  have hD : Unitary.conjStarAlgAut ℂ _ U A = D := h.conjStarAlgAut_star_eigenvectorUnitary
  have hTrace (B : Matrix (Fin n) (Fin n) ℂ) :
      Matrix.trace (Unitary.conjStarAlgAut ℂ _ U B) = B.trace := by
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
  have hd2 : D*D = Unitary.conjStarAlgAut ℂ _ U (A*A) := by rw [map_mul,hD]
  rw [← hTrace (A*A),← hd2]
  change _ = Complex.reAddGroupHom (Matrix.trace (D*D))
  simp [D,Matrix.trace,Matrix.diag,pow_two,Complex.mul_re]

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
noncomputable def MatrixAudit09060510GoodConfigScaleReadback.energy48 {Ω : Type*} {m : ℕ} (A : Ω → Mat m) (ω : Ω) : ℝ := entrySquares48 (A ω)

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
theorem MatrixAudit09060510GoodConfigScaleReadback.integralEnergy48 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    (A : Ω → Mat m) (hint : ∀ i j, Integrable (fun ω => ‖A ω i j‖^2) μ)
    (hsecond : ∀ i j, (∫ ω, ‖A ω i j‖^2 ∂μ) ≤ 1) :
    Integrable (energy48 A) μ ∧ (∫ ω, energy48 A ω ∂μ) ≤ (Dim m:ℝ)^2 := by
  classical
  have hint' (i : Fin (Dim m)) : Integrable (fun ω => ∑ j : Fin (Dim m), ‖A ω i j‖^2) μ :=
    integrable_finsetSum _ (fun j _ => hint i j)
  refine ⟨?_,?_⟩
  · change Integrable (fun ω => ∑ i : Fin (Dim m), ∑ j : Fin (Dim m), ‖A ω i j‖^2) μ
    exact integrable_finsetSum Finset.univ (fun i _ => hint' i)
  simp only [energy48,entrySquares48]
  rw [integral_finsetSum _ (fun i _ => hint' i)]
  simp_rw [integral_finsetSum _ (fun j _ => hint _ j)]
  calc
    _ ≤ ∑ _ : Fin (Dim m), ∑ _ : Fin (Dim m), (1:ℝ) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hsecond i j))
    _ = _ := by simp [pow_two]


open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
theorem MatrixAudit09060510GoodConfigScaleReadback.goodProbabilityBound48 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) (ε : ℝ)
    (hthreshold : (Dim m:ℝ)^ε ≤ m) (A : Ω → Mat m) (hA : ∀ ω, (A ω).IsHermitian)
    (B : Set Ω) (hgood : ∀ ω ∈ B, separation48 m hm ε (ascending48 (hA ω)))
    (hint : ∀ i j, Integrable (fun ω => ‖A ω i j‖^2) μ)
    (hsecond : ∀ i j, (∫ ω, ‖A ω i j‖^2 ∂μ) ≤ 1) :
    μ.real B ≤ 32*(Dim m:ℝ)^(2*ε-1) := by
  obtain ⟨hIntegrable,hEnergy⟩ := integralEnergy48 μ A hint hsecond
  have hE0 (ω : Ω) : 0 ≤ energy48 A ω := by
    unfold energy48 entrySquares48
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hsub : B ⊆ {ω | floor48 m ε ≤ energy48 A ω} := by
    intro ω hω
    rw [mem_ofPred_eq,energy48,← spectralSquares48 (hA ω)]
    exact energyFloor48 m hm ε _ hthreshold (ascendingMonotone48 (hA ω)) (hgood ω hω)
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hnR : (0:ℝ) < Dim m := by simp only [Dim,Nat.cast_mul,Nat.cast_ofNat]; positivity
  have hc : 0 < floor48 m ε := by unfold floor48 rate48; positivity
  have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hE0) hIntegrable (floor48 m ε)
  have hB := (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) hc.le).trans
    (hM.trans hEnergy)
  apply (mul_le_mul_iff_right₀ hc).1
  have hEq : 32*(Dim m:ℝ)^(2*ε-1)*floor48 m ε = (Dim m:ℝ)^2 := by
    unfold floor48 rate48
    have hpow : ((Dim m:ℝ)^(-ε))^2 = (Dim m:ℝ)^(-ε*2) := by
      rw [Real.rpow_mul hnR.le,Real.rpow_ofNat]
    rw [hpow]
    have he : (2*ε-1)+(-ε*2) = -1 := by ring
    have hp := (Real.rpow_add hnR (2*ε-1) (-ε*2)).symm
    rw [he,Real.rpow_neg_one] at hp
    calc
      _ = 64*(m:ℝ)^3*((Dim m:ℝ)^(2*ε-1)*(Dim m:ℝ)^(-ε*2)) := by ring
      _ = _ := by rw [hp]; simp only [Dim,Nat.cast_mul,Nat.cast_ofNat]; field_simp; ring
  rw [mul_comm (floor48 m ε) (32*(Dim m:ℝ)^(2*ε-1)), hEq]
  exact hB

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
theorem MatrixAudit09060510GoodConfigScaleReadback.dimTendsto48 : Tendsto (fun m : ℕ => (Dim m:ℝ)) atTop atTop := by
  have hnat : Tendsto (fun m : ℕ => Dim m) atTop atTop := by
    apply tendsto_atTop_mono (f := fun m : ℕ => m) _ tendsto_id
    intro m
    change m ≤ 4*m
    omega
  exact tendsto_natCast_atTop_atTop.comp hnat

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
theorem MatrixAudit09060510GoodConfigScaleReadback.thresholdEventually48 (ε : ℝ) (hε : ε < 1) :
    ∀ᶠ m : ℕ in atTop, (Dim m:ℝ)^ε ≤ m := by
  have hlim := (tendsto_rpow_neg_atTop (show 0 < 1-ε by linarith)).comp dimTendsto48
  have hsmall : ∀ᶠ m : ℕ in atTop, (Dim m:ℝ)^(-(1-ε)) < 1/4 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  filter_upwards [hsmall,eventually_ge_atTop (1:ℕ)] with m hm hm1
  have hn0 : (0:ℝ)<Dim m := by
    have hm0 : 0<m := zero_lt_one.trans_le hm1
    unfold Dim
    positivity
  have hmul := mul_le_mul_of_nonneg_right hm.le hn0.le
  calc
    (Dim m:ℝ)^ε = (Dim m:ℝ)^(-(1-ε))*(Dim m:ℝ) := by
      conv_rhs => rhs; rw [← Real.rpow_one (Dim m:ℝ)]
      rw [← Real.rpow_add hn0,show -(1-ε)+1 = ε by ring]
    _ ≤ 1/4*(Dim m:ℝ) := hmul
    _ = m := by simp only [Dim,Nat.cast_mul,Nat.cast_ofNat]; ring

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
theorem MatrixAudit09060510GoodConfigScaleReadback.goodProbabilityTendsToZero48 (Ω : ℕ → Type*) [∀ m, MeasurableSpace (Ω m)]
    (μ : ∀ m, Measure (Ω m)) [∀ m, IsProbabilityMeasure (μ m)] (ε : ℝ) (hε : ε < 1/2)
    (A : ∀ m, Ω m → Mat m) (hA : ∀ m ω, (A m ω).IsHermitian) (B : ∀ m, Set (Ω m))
    (hgood : ∀ m (hm : 0 < m) ω, ω ∈ B m → separation48 m hm ε (ascending48 (hA m ω)))
    (hint : ∀ m i j, Integrable (fun ω => ‖A m ω i j‖^2) (μ m))
    (hsecond : ∀ m i j, (∫ ω, ‖A m ω i j‖^2 ∂μ m) ≤ 1) :
    Tendsto (fun m => (μ m).real (B m)) atTop (𝓝 0) := by
  have hpow := (tendsto_rpow_neg_atTop (show 0 < 1-2*ε by linarith)).comp dimTendsto48
  have hlim : Tendsto (fun m : ℕ => 32*(Dim m:ℝ)^(2*ε-1)) atTop (𝓝 0) := by
    have h32 : Tendsto (fun _ : ℕ => (32:ℝ)) atTop (𝓝 32) := tendsto_const_nhds
    simpa only [Function.comp_apply,show -(1-2*ε)=2*ε-1 by ring,mul_zero] using h32.mul hpow
  refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hlim
  filter_upwards [eventually_ge_atTop (1:ℕ),thresholdEventually48 ε (by linarith)] with m hm hthreshold
  have hm0 : 0<m := zero_lt_one.trans_le hm
  exact goodProbabilityBound48 (μ m) hm0 ε hthreshold (A m) (hA m) (B m) (hgood m hm0) (hint m) (hsecond m)

open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
theorem MatrixAudit09060510GoodConfigScaleReadback.realAxisVolumeZero48 : (volume : Measure ℂ) {z | z.im = 0} = 0 := by
  let R : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ ({0} : Set ℝ)
  have hR : MeasurableSet R := MeasurableSet.univ.prod (measurableSet_singleton 0)
  have heq : {z : ℂ | z.im = 0} = Complex.measurableEquivRealProd ⁻¹' R := by
    ext z
    simp [R]
  rw [heq, ← Measure.map_apply Complex.measurableEquivRealProd.measurable hR,
    Complex.volume_preserving_equiv_real_prod.map_eq]
  simp [R,Measure.volume_eq_prod,Measure.prod_prod]


open MatrixAudit09060510GoodConfigScaleReadback in
open Filter MeasureTheory Set in
open scoped BigOperators ENNReal Matrix Topology in
theorem MatrixAudit09060510GoodConfigScaleReadback.notPlanarAC48 (μ : Measure ℂ) (hreal : μ {z | z.im = 0} = 1) :
    ¬ μ ≪ volume := by
  intro h
  have hz := h realAxisVolumeZero48
  rw [hreal] at hz
  exact one_ne_zero hz



open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
noncomputable def TVTechnicalCounting.centeredUniform (r : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2*r))⁻¹ • volume.restrict (Icc (-r) r)

open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
theorem TVTechnicalCounting.centeredUniformProbability {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (centeredUniform r) := by
  refine ⟨?_⟩
  simp only [centeredUniform, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, show r-(-r) = 2*r by ring]
  exact ENNReal.inv_mul_cancel (by rw [ENNReal.ofReal_ne_zero_iff]; positivity) ENNReal.ofReal_ne_top

open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
theorem TVTechnicalCounting.centeredUniformAC (r : ℝ) : centeredUniform r ≪ volume :=
  Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous

open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
theorem TVTechnicalCounting.centeredUniformSupport {r : ℝ} : ∀ᵐ x ∂centeredUniform r, |x| ≤ r := by
  have h : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc (-r) r), x ∈ Icc (-r) r :=
    ae_restrict_mem measurableSet_Icc
  have hs : centeredUniform r ≪ (volume : Measure ℝ).restrict (Icc (-r) r) :=
    Measure.smul_absolutelyContinuous
  have h' : ∀ᵐ x ∂centeredUniform r, x ∈ Icc (-r) r := hs.ae_le h
  exact h'.mono (fun _ hx => abs_le.mpr hx)

open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
theorem TVTechnicalCounting.centeredUniformIntegral {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ x, f x ∂centeredUniform r) = (2*r)⁻¹ * ∫ x in (-r)..r, f x := by
  rw [centeredUniform, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
  change (2*r)⁻¹ * (∫ x in Icc (-r) r, f x) = _
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]

open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
theorem TVTechnicalCounting.centeredUniformMean {r : ℝ} (hr : 0 < r) : (∫ x, x ∂centeredUniform r) = 0 := by
  rw [centeredUniformIntegral hr, integral_id]
  ring

open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
theorem TVTechnicalCounting.centeredUniformSecond {r : ℝ} (hr : 0 < r) : (∫ x, x^2 ∂centeredUniform r) = r^2/3 := by
  rw [centeredUniformIntegral hr, integral_pow]
  field_simp
  ring

open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
noncomputable def TVTechnicalCounting.complexUniform (r : ℝ) : Measure ℂ :=
  ((centeredUniform r).prod (centeredUniform r)).map Complex.measurableEquivRealProd.symm

open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
theorem TVTechnicalCounting.complexUniformProbability {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (complexUniform r) := by
  letI := centeredUniformProbability hr
  unfold complexUniform
  infer_instance

open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
theorem TVTechnicalCounting.complexUniformAC (r : ℝ) : complexUniform r ≪ volume := by
  let hmap := Complex.volume_preserving_equiv_real_prod.symm
  unfold complexUniform
  rw [← hmap.map_eq, Measure.volume_eq_prod]
  exact ((centeredUniformAC r).prod (centeredUniformAC r)).map Complex.measurableEquivRealProd.symm.measurable

open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
theorem TVTechnicalCounting.complexUniformIntegral {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (h : StronglyMeasurable f) :
    (∫ z, f z ∂complexUniform r) =
      ∫ z, f ⟨z.1,z.2⟩ ∂((centeredUniform r).prod (centeredUniform r)) := by
  rw [complexUniform, integral_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
    h.aestronglyMeasurable]
  rfl

open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
theorem TVTechnicalCounting.complexUniformSupport {r : ℝ} (hr : 0 < r) :
    ∀ᵐ z ∂complexUniform r, ‖z‖ ≤ Real.sqrt 2*r := by
  letI := centeredUniformProbability hr
  let μ := centeredUniform r
  change ∀ᵐ z ∂Measure.map Complex.measurableEquivRealProd.symm (μ.prod μ), ‖z‖ ≤ Real.sqrt 2*r
  apply (ae_map_iff Complex.measurableEquivRealProd.symm.measurable.aemeasurable (by measurability)).2
  have hx : ∀ᵐ z ∂μ.prod μ, |z.1| ≤ r :=
    (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae centeredUniformSupport
  have hy : ∀ᵐ z ∂μ.prod μ, |z.2| ≤ r :=
    (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae centeredUniformSupport
  filter_upwards [hx,hy] with z hz₁ hz₂
  change ‖(⟨z.1,z.2⟩ : ℂ)‖ ≤ Real.sqrt 2*r
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
    Complex.sq_norm, Complex.normSq_apply]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hz₁ 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hz₂ 2
  rw [sq_abs] at h1 h2
  nlinarith only [h1,h2]

open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
theorem TVTechnicalCounting.complexUniformMean {r : ℝ} (hr : 0 < r) : (∫ z, z ∂complexUniform r) = 0 := by
  letI := complexUniformProbability hr
  letI := centeredUniformProbability hr
  have h : Integrable (fun z : ℂ => z) (complexUniform r) :=
    Integrable.mono' (integrable_const (Real.sqrt 2*r)) aestronglyMeasurable_id (complexUniformSupport hr)
  have hRe : (∫ z : ℂ, z.re ∂complexUniform r) = 0 := by
    rw [complexUniformIntegral Complex.re (by fun_prop), integral_fun_fst (fun x : ℝ => x),
      centeredUniformMean hr, smul_zero]
  have hIm : (∫ z : ℂ, z.im ∂complexUniform r) = 0 := by
    rw [complexUniformIntegral Complex.im (by fun_prop), integral_fun_snd (fun x : ℝ => x),
      centeredUniformMean hr, smul_zero]
  rw [← integral_re_add_im h]
  change ((∫ z : ℂ, z.re ∂complexUniform r : ℝ) : ℂ) +
    (∫ z : ℂ, z.im ∂complexUniform r : ℝ) * Complex.I = 0
  rw [hRe,hIm]
  norm_num

open TVTechnicalCounting in
open MeasureTheory Set in
open scoped ENNReal in
theorem TVTechnicalCounting.complexUniformSecond {r : ℝ} (hr : 0 < r) :
    (∫ z, ‖z‖^2 ∂complexUniform r) = 2*r^2/3 := by
  let μ := centeredUniform r
  letI : IsProbabilityMeasure μ := centeredUniformProbability hr
  have hi : Integrable (fun x : ℝ => x^2) μ := by
    apply Integrable.mono' (integrable_const (r^2)) (by fun_prop)
    filter_upwards [centeredUniformSupport (r:=r)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    exact sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg _) hx 2
  have fstLaw := measurePreserving_fst (μ := μ) (ν := μ)
  have sndLaw := measurePreserving_snd (μ := μ) (ν := μ)
  have iFst : Integrable (fun z : ℝ × ℝ => z.1^2) (μ.prod μ) := by
    have hmap : Integrable (fun x : ℝ => x^2) (Measure.map Prod.fst (μ.prod μ)) := by
      rw [fstLaw.map_eq]
      exact hi
    exact hmap.comp_measurable fstLaw.measurable
  have iSnd : Integrable (fun z : ℝ × ℝ => z.2^2) (μ.prod μ) := by
    have hmap : Integrable (fun x : ℝ => x^2) (Measure.map Prod.snd (μ.prod μ)) := by
      rw [sndLaw.map_eq]
      exact hi
    exact hmap.comp_measurable sndLaw.measurable
  rw [complexUniformIntegral (fun z : ℂ => ‖z‖^2) (by fun_prop)]
  simp_rw [Complex.sq_norm, Complex.normSq_apply]
  change (∫ z : ℝ×ℝ, z.1*z.1+z.2*z.2 ∂μ.prod μ) = _
  simp_rw [← pow_two]
  rw [integral_add iFst iSnd, integral_fun_fst (fun x : ℝ => x^2), integral_fun_snd (fun x : ℝ => x^2),
    show μ.real univ = 1 by simp, one_smul]
  change (∫ x : ℝ, x^2 ∂centeredUniform r) + (∫ x : ℝ, x^2 ∂centeredUniform r) = _
  rw [centeredUniformSecond hr]
  ring




open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
noncomputable def TVTechnicalCounting.witnessAtom {n : ℕ} (p : Fin n) (k : Upper n) : Measure ℂ := by
  classical
  exact if zeroedAtom p p k then Measure.dirac 0
  else if k.val.1 = k.val.2 then (centeredUniform (Real.sqrt 3)).map Complex.ofReal
  else complexUniform (Real.sqrt (3/2))

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.witnessAtomProbability {n : ℕ} (p : Fin n) (k : Upper n) :
    IsProbabilityMeasure (witnessAtom p k) := by
  unfold witnessAtom
  split_ifs
  · infer_instance
  · letI := centeredUniformProbability (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3))
    infer_instance
  · exact complexUniformProbability (by positivity)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
noncomputable def TVTechnicalCounting.witnessLaw {n : ℕ} (p : Fin n) : Measure (Upper n → ℂ) :=
  Measure.pi (witnessAtom p)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
instance {n : ℕ} (p : Fin n) : IsProbabilityMeasure (witnessLaw p) := by
  letI := witnessAtomProbability p
  unfold witnessLaw
  infer_instance

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
def TVTechnicalCounting.repairedValue {n : ℕ} (k : Upper n) (z : ℂ) : ℂ :=
  if k.val.1 = k.val.2 then (z.re : ℂ) else z

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.repairedValueMeasurable {n : ℕ} (k : Upper n) : Measurable (repairedValue k) := by
  unfold repairedValue
  split_ifs <;> fun_prop

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
def TVTechnicalCounting.entryWitness {n : ℕ} (x : Upper n → ℂ) (i j : Fin n) : ℂ :=
  if hij : i ≤ j then repairedValue ⟨(i,j),hij⟩ (x ⟨(i,j),hij⟩)
  else star (x ⟨(j,i),le_of_not_ge hij⟩)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
def TVTechnicalCounting.witnessMatrix {n : ℕ} (x : Upper n → ℂ) : HMatrix n := by
  refine ⟨Matrix.of (entryWitness x), Matrix.IsHermitian.ext_iff.mpr ?_⟩
  intro i j
  change star (entryWitness x j i) = entryWitness x i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [entryWitness, repairedValue, h.le, h.ne, not_le.mpr h]
  · simp [entryWitness, repairedValue]
  · simp [entryWitness, repairedValue, h.le, h.ne, not_le.mpr h]

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.witness_upper {n : ℕ} (x : Upper n → ℂ) (k : Upper n) :
    (witnessMatrix x).val k.val.1 k.val.2 = repairedValue k (x k) := by
  change entryWitness x k.val.1 k.val.2 = _
  simp [entryWitness, k.property]

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.witnessEntryMeasurable {n : ℕ} (i j : Fin n) :
    Measurable (fun x : Upper n → ℂ => (witnessMatrix x).val i j) := by
  change Measurable (fun x => entryWitness x i j)
  by_cases h : i ≤ j
  · simpa [entryWitness, h, Function.comp_def] using (repairedValueMeasurable (⟨(i,j),h⟩ : Upper n)).comp
      (measurable_pi_apply (⟨(i,j),h⟩ : Upper n))
  · simp only [entryWitness, h, dite_false]
    exact continuous_star.measurable.comp (measurable_pi_apply (⟨(j,i),le_of_not_ge h⟩ : Upper n))

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.witnessAtomRepaired {n : ℕ} (p : Fin n) (k : Upper n) :
    (witnessAtom p k).map (repairedValue k) = witnessAtom p k := by
  unfold witnessAtom
  split_ifs with hzero hdiag
  · change (Measure.dirac (0:ℂ)).map _ = Measure.dirac 0
    rw [Measure.map_dirac' (repairedValueMeasurable k)]
    simp [repairedValue]
  · rw [Measure.map_map (repairedValueMeasurable k) Complex.continuous_ofReal.measurable]
    congr 1
    ext x
    simp [Function.comp_apply, repairedValue, hdiag]
  · have hf : repairedValue k = id := by funext z; simp [repairedValue,hdiag]
    rw [hf, Measure.map_id]

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.witnessAtomMarginal {n : ℕ} (p : Fin n) (k : Upper n) :
    (witnessLaw p).map (fun x => (witnessMatrix x).val k.val.1 k.val.2) = witnessAtom p k := by
  letI := witnessAtomProbability p
  have hfun : (fun x => (witnessMatrix x).val k.val.1 k.val.2) =
      repairedValue k ∘ (fun x : Upper n → ℂ => x k) := by ext x; exact witness_upper x k
  rw [hfun, ← Measure.map_map (repairedValueMeasurable k) (measurable_pi_apply k),
    show (witnessLaw p).map (fun x : Upper n → ℂ => x k) = witnessAtom p k from
      (measurePreserving_eval _ k).map_eq, witnessAtomRepaired]

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.atomBound {n : ℕ} (p : Fin n) (k : Upper n) :
    ∀ᵐ z ∂witnessAtom p k, ‖z‖ ≤ 2 := by
  unfold witnessAtom
  split_ifs
  · simp
  · refine (ae_map_iff Complex.continuous_ofReal.measurable.aemeasurable (by measurability)).2 ?_
    filter_upwards [centeredUniformSupport (r:=Real.sqrt 3)] with x hx
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hx.trans ((Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)).2 (by norm_num))
  · refine (complexUniformSupport (r:=Real.sqrt (3/2)) (by positivity)).mono (fun _ h => h.trans ?_)
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)).2 (by norm_num)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.witnessAtomMoments {n : ℕ} (p : Fin n) (k : Upper n) (hzero : ¬ zeroedAtom p p k) :
    (∫ z, z ∂witnessAtom p k) = 0 ∧ (∫ z, ‖z‖^2 ∂witnessAtom p k) = 1 := by
  unfold witnessAtom
  rw [if_neg hzero]
  split_ifs
  · constructor
    · rw [integral_map Complex.continuous_ofReal.measurable.aemeasurable
          (show StronglyMeasurable (fun z : ℂ => z) from stronglyMeasurable_id).aestronglyMeasurable,
        integral_complex_ofReal, centeredUniformMean (by positivity), Complex.ofReal_zero]
    · rw [integral_map Complex.continuous_ofReal.measurable.aemeasurable
        (show StronglyMeasurable (fun z : ℂ => ‖z‖ ^ 2) by fun_prop).aestronglyMeasurable]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [centeredUniformSecond (by positivity), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
  · refine ⟨complexUniformMean (by positivity), ?_⟩
    rw [complexUniformSecond (by positivity), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2)]
    norm_num

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.witnessZeroedLaw {n : ℕ} (p : Fin n) (C : ℝ)
    (hSize : 2 ≤ Real.sqrt n * (Real.log n)^C) :
    zeroedMatrixLaw (witnessLaw p) witnessMatrix p p C := by
  letI := witnessAtomProbability p
  have he (k : Upper n) : Measurable (fun x : Upper n → ℂ => (witnessMatrix x).val k.val.1 k.val.2) :=
    witnessEntryMeasurable _ _
  have hInd : iIndepFun (fun (k : Upper n) (x : Upper n → ℂ) => x k) (witnessLaw p) := by
    unfold witnessLaw
    simpa using (iIndepFun_pi (μ := witnessAtom p) (X := fun _ => id) (fun _ => aemeasurable_id))
  have hAtomBound (k : Upper n) :
      ∀ᵐ x ∂witnessLaw p, ‖(witnessMatrix x).val k.val.1 k.val.2‖ ≤ 2 := by
    apply (ae_map_iff (μ := witnessLaw p) (p := fun z : ℂ => ‖z‖ ≤ 2)
      (he k).aemeasurable (by measurability)).1
    rw [witnessAtomMarginal]
    exact atomBound p k
  refine ⟨witnessEntryMeasurable, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [witness_upper]
    change iIndepFun (fun k => repairedValue k ∘ (fun x : Upper n → ℂ => x k)) (witnessLaw p)
    exact hInd.comp repairedValue repairedValueMeasurable
  · rw [← ae_all_iff] at hAtomBound
    filter_upwards [hAtomBound] with x hx i j
    by_cases h : i ≤ j
    · exact (hx ⟨(i,j),h⟩).trans hSize
    · rw [← (witnessMatrix x).property.apply i j, norm_star]
      exact (hx ⟨(j,i),le_of_not_ge h⟩).trans hSize
  · let k : Upper n := ⟨(p,p), le_rfl⟩
    have h : ∀ᵐ x ∂witnessLaw p, (witnessMatrix x).val p p = 0 := by
      apply (ae_map_iff (he k).aemeasurable (measurableSet_singleton 0)).1
      rw [witnessAtomMarginal]
      simp [witnessAtom, k, zeroedAtom]
    exact h.mono (fun _ hx => ⟨hx,hx⟩)
  · intro k hk
    have h := witnessAtomMoments p k hk
    have hmean := integral_map (μ := witnessLaw p) (he k).aemeasurable
      (show StronglyMeasurable (fun z : ℂ => z) from stronglyMeasurable_id).aestronglyMeasurable
    have hsec := integral_map (μ := witnessLaw p) (he k).aemeasurable
      (show StronglyMeasurable (fun z : ℂ => ‖z‖^2) by fun_prop).aestronglyMeasurable
    rw [witnessAtomMarginal] at hmean hsec
    exact ⟨hmean.symm.trans h.1, hsec.symm.trans h.2⟩
  · intro k hk
    refine ⟨?_,?_⟩
    · intro hd
      change (witnessLaw p).map (Complex.re ∘ (fun x => (witnessMatrix x).val k.val.1 k.val.2)) ≪ volume
      rw [← Measure.map_map Complex.continuous_re.measurable (he k), witnessAtomMarginal,
        witnessAtom, if_neg hk, if_pos hd,
        Measure.map_map Complex.continuous_re.measurable Complex.continuous_ofReal.measurable]
      change (centeredUniform (Real.sqrt 3)).map id ≪ volume
      rw [Measure.map_id]
      exact centeredUniformAC _
    · intro hd
      rw [witnessAtomMarginal, witnessAtom, if_neg hk, if_neg hd.ne]
      exact complexUniformAC _

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.witnessNormBound {n : ℕ} (p i j : Fin n) :
    ∀ᵐ x ∂witnessLaw p, ‖(witnessMatrix x).val i j‖ ≤ 2 := by
  suffices hUpper : ∀ k : Upper n, ∀ᵐ x ∂witnessLaw p, ‖(witnessMatrix x).val k.val.1 k.val.2‖ ≤ 2 by
    by_cases h : i ≤ j
    · exact hUpper ⟨(i,j),h⟩
    · filter_upwards [hUpper ⟨(j,i),le_of_not_ge h⟩] with x hx
      rw [← (witnessMatrix x).property.apply i j, norm_star]
      exact hx
  intro k
  apply (ae_map_iff (μ := witnessLaw p) (p := fun z : ℂ => ‖z‖ ≤ 2)
    (witnessEntryMeasurable k.val.1 k.val.2).aemeasurable (by measurability)).1
  rw [witnessAtomMarginal]
  exact atomBound p k

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.witnessIntegralSecond {n : ℕ} (p i j : Fin n) :
    (∫ x, ‖(witnessMatrix x).val i j‖^2 ∂witnessLaw p) ≤ 1 := by
  suffices h : ∀ k : Upper n, (∫ x, ‖(witnessMatrix x).val k.val.1 k.val.2‖^2 ∂witnessLaw p) ≤ 1 by
    by_cases hij : i ≤ j
    · exact h ⟨(i,j),hij⟩
    · have hs (x : Upper n → ℂ) : ‖(witnessMatrix x).val i j‖ = ‖(witnessMatrix x).val j i‖ := by
        rw [← (witnessMatrix x).property.apply i j, norm_star]
      simp_rw [hs]
      exact h ⟨(j,i),le_of_not_ge hij⟩
  intro k
  have hi := integral_map (μ := witnessLaw p) (witnessEntryMeasurable k.val.1 k.val.2).aemeasurable
    (show StronglyMeasurable (fun z : ℂ => ‖z‖^2) by fun_prop).aestronglyMeasurable
  rw [witnessAtomMarginal] at hi
  rw [← hi]
  by_cases hk : zeroedAtom p p k
  · simp [witnessAtom, hk]
  · rw [(witnessAtomMoments p k hk).2]

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
noncomputable def TVTechnicalCounting.diagonalFamily {n : ℕ} (A : HMatrix n) (p : Fin n) (z : ℂ) : HMatrix n :=
  ⟨A.val + (2*z.re : ℝ) • diagonal (Pi.single p 1),
    A.property.add ((Matrix.isHermitian_diagonal_iff.mpr (fun i => by
      by_cases hi : i = p <;> simp [Pi.single, hi, IsSelfAdjoint])).smul
      (isSelfAdjoint_iff.mpr (star_trivial _)))⟩

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.diagonalFamilyZero {n : ℕ} (A : HMatrix n) (p : Fin n) : diagonalFamily A p 0 = A := by
  apply Subtype.ext
  simp [diagonalFamily]

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.diagonalFamilyMatrix {n : ℕ} (A : HMatrix n) (p : Fin n) :
    TVReplacement.MatrixFamily (diagonalFamily A p) (Pi.single p 1) (Pi.single p 1) := by
  refine ⟨?_,?_,?_⟩
  · simp [TVReplacement.vectorNorm, PiLp.toLp_single, PiLp.norm_single]
  · simp [TVReplacement.vectorNorm, PiLp.toLp_single, PiLp.norm_single]
  · intro z
    rw [diagonalFamilyZero]
    have hOuter : vecMulVec (Pi.single p (1:ℂ)) (fun j => conj ((Pi.single p 1 : Fin n → ℂ) j)) =
        diagonal (Pi.single p 1) := by
      ext i j
      by_cases h : i = j
      · subst j
        by_cases hi : i = p <;> simp [vecMulVec, Pi.single, hi]
      · rw [Matrix.diagonal_apply_ne _ h]
        by_cases hi : i = p <;> by_cases hj : j = p
        · exact (h (hi.trans hj.symm)).elim
        all_goals simp [vecMulVec, Pi.single, h, hi, hj]
    rw [hOuter]
    ext i j
    change A.val i j + (2*z.re : ℝ) • diagonal (Pi.single p (1:ℂ)) i j =
      A.val i j + z*diagonal (Pi.single p (1:ℂ)) i j + conj z*diagonal (Pi.single p (1:ℂ)) i j
    rw [Complex.real_smul, add_assoc, ← add_mul]
    have hz : ((2*z.re : ℝ) : ℂ) = z + conj z := by apply Complex.ext <;> simp <;> ring
    rw [hz]

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
def TVTechnicalCounting.chosen48 (m : ℕ) (hm : 0 < m) : Fin 1 → Fin (4*m) :=
  fun _ => middle48 m hm

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
theorem TVTechnicalCounting.chosenBulk48 (m : ℕ) (hm : 0 < m) : bulkSequence (1/4) (chosen48 m hm) := by
  refine ⟨fun i j h => (Fin.not_lt_zero i (Fin.eq_zero j ▸ h)).elim, ?_⟩
  intro j
  have he : (chosen48 m hm j).val + 1 = 2*m := by unfold chosen48 middle48; dsimp; omega
  constructor <;> have hsc : ((chosen48 m hm j).val : ℝ) + 1 = (2:ℝ)*m := by exact_mod_cast he
  · push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  · push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) m]

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ENNReal ComplexConjugate Topology in
open MatrixESDReadback09060510 in
open MatrixAudit09060510GoodConfigScaleReadback in
set_option maxHeartbeats 800000 in
theorem TVTechnicalCounting.refute_printedProposition48 : ¬ printedProposition48 := by
  intro h
  let p (m : ℕ) (hm : 0 < m) : Fin (4*m) := ⟨0, by omega⟩
  obtain ⟨B,hB,N,hN⟩ := h (1/4) (1/4) 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num)
  have hsize : ∀ᶠ m : ℕ in atTop, 2 ≤ Real.sqrt (4*m:ℕ) * (Real.log (4*m:ℕ))^((1:ℝ)) := by
    have hs := Real.tendsto_sqrt_atTop.comp dimTendsto48
    have hl := Real.tendsto_log_atTop.comp dimTendsto48
    filter_upwards [hs.eventually_ge_atTop (2:ℝ), hl.eventually_ge_atTop (1:ℝ)] with m hs' hl'
    rw [Real.rpow_one]
    change 2 ≤ Real.sqrt (4*m:ℕ) at hs'
    change 1 ≤ Real.log (4*m:ℕ) at hl'
    exact hs'.trans (by nlinarith only [mul_nonneg (Real.sqrt_nonneg (4*m:ℕ)) (sub_nonneg.mpr hl')])
  have hthreshold := thresholdEventually48 (1/4) (by norm_num)
  have hGoodSmall : ∀ᶠ m : ℕ in atTop, 32*((4*m:ℕ):ℝ)^((2*(1/4:ℝ))-1) < (1/2:ℝ) := by
    have r : Tendsto (fun m : ℕ => ((4*m:ℕ):ℝ)^((2*(1/4:ℝ))-1)) atTop (𝓝 0) := by
      convert (tendsto_rpow_neg_atTop (show 0 < (1/2:ℝ) by norm_num)).comp dimTendsto48 using 1
      funext m
      norm_num
    have ht : Tendsto (fun m : ℕ => 32*((4*m:ℕ):ℝ)^((2*(1/4:ℝ))-1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (32:ℝ))).mul r
    exact ht.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hBadSmall : ∀ᶠ m : ℕ in atTop, B*((4*m:ℕ):ℝ)^(-(1:ℝ)) < (1/2:ℝ) := by
    have r := (tendsto_rpow_neg_atTop (show 0 < (1:ℝ) by norm_num)).comp dimTendsto48
    have ht : Tendsto (fun m : ℕ => B*((4*m:ℕ):ℝ)^(-(1:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply, Dim] using (tendsto_const_nhds (x := B)).mul r
    exact ht.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨m,hm,hmN,hsize,hthreshold,hgood,hbad⟩ :=
    (show ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ N ≤ m ∧
      2 ≤ Real.sqrt (4*m:ℕ)*(Real.log (4*m:ℕ))^((1:ℝ)) ∧
      ((4*m:ℕ):ℝ)^((1/4:ℝ)) ≤ (m:ℝ) ∧
      32*((4*m:ℕ):ℝ)^((2*(1/4:ℝ))-1) < (1/2:ℝ) ∧ B*((4*m:ℕ):ℝ)^(-(1:ℝ)) < (1/2:ℝ) by
      filter_upwards [eventually_ge_atTop (1:ℕ), eventually_ge_atTop N, hsize, hthreshold,
        hGoodSmall, hBadSmall] with m h1 hN hs ht hg hb
      exact ⟨h1,hN,hs,ht,hg,hb⟩).exists
  let n := 4*m
  let p₀ := p m hm
  let P := witnessLaw p₀
  let A := fun (z : ℂ) (x : Upper n → ℂ) => diagonalFamily (witnessMatrix x) p₀ z
  let idx := chosen48 m hm
  let good : Set (Upper n → ℂ) := {x | TVReplacement.GoodConfiguration (fun z => A z x)
    (Pi.single p₀ 1) (Pi.single p₀ 1) (1/4) 1 idx}
  have hzero : A 0 = witnessMatrix := funext (fun x => diagonalFamilyZero (witnessMatrix x) p₀)
  have hbadBound : P.real goodᶜ ≤ B*(n:ℝ)^(-(1:ℝ)) := by
    apply hN n (by dsimp [n]; omega) _ P A p₀ p₀ idx (chosenBulk48 m hm)
    · rw [hzero]
      exact witnessZeroedLaw p₀ 1 hsize
    · intro x
      exact diagonalFamilyMatrix (witnessMatrix x) p₀
  have hgoodBound : P.real good ≤ 32*(n:ℝ)^((2*(1/4:ℝ))-1) := by
    apply goodProbabilityBound48 P hm (1/4) hthreshold (fun x => (witnessMatrix x).val)
      (fun x => (witnessMatrix x).property) good
    · intro x hx j hj
      have hgrid : TVReplacement.OnGrid n 1 0 := ⟨0,0,by simp,by simp⟩
      have hball : ‖(0:ℂ)‖ ≤ (n:ℝ)^(1/2+(1/4:ℝ)) := by simp; positivity
      have hl := (hx.2 0 hball hgrid (0:Fin 1)).1 j hj
      simp only [show A 0 x = witnessMatrix x from congrFun hzero x] at hl
      exact hl
    · intro i j
      apply Integrable.mono' (integrable_const (4:ℝ))
        (((continuous_norm.pow 2).measurable.comp (witnessEntryMeasurable i j)).aestronglyMeasurable)
      filter_upwards [witnessNormBound p₀ i j] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change ‖(witnessMatrix x).val i j‖^2 ≤ 4
      simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) hx 2
    · exact witnessIntegralSecond p₀
  have hSum := measureReal_union_le (μ := P) good goodᶜ
  rw [union_compl_self, probReal_univ] at hSum
  linarith [hgoodBound.trans_lt hgood, hbadBound.trans_lt hbad]





open Filter Matrix Set in
open scoped Matrix BigOperators Topology ContDiff in
open TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator in
noncomputable def TVTechnicalDerivatives.realHermitianPart {n : ℕ} (A : Square n) : HMatrix n := by
  have h : (A + Aᴴ).IsHermitian := Matrix.IsHermitian.ext_iff.mpr (fun i j => by
    simp [Matrix.add_apply, Matrix.conjTranspose_apply, add_comm])
  exact ⟨(1/2 : ℝ) • (A + Aᴴ), h.smul (isSelfAdjoint_iff.mpr (star_trivial _))⟩

open TVTechnicalDerivatives in
open Filter Matrix Set in
open scoped Matrix BigOperators Topology ContDiff in
open TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator in
noncomputable def TVTechnicalDerivatives.eigProjector {n : ℕ} (A : HMatrix n) (i : Fin n) : Square n :=
  TVReplacement.basedProjection A (fun j => j = i)

open TVTechnicalDerivatives in
open Filter Matrix Set in
open scoped Matrix BigOperators Topology ContDiff in
open TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator in
noncomputable def TVTechnicalDerivatives.eigReduced {n : ℕ} (A : HMatrix n) (i : Fin n) : Square n :=
  ∑ j ∈ Finset.univ.erase i,
    (((eigenvalue A j-eigenvalue A i : ℝ) : ℂ)⁻¹) • eigProjector A j


open TVTechnicalDerivatives in
open Filter Matrix Set in
open scoped Matrix BigOperators Topology ContDiff in
open TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator in
def TVTechnicalDerivatives.printedLemma54 : Prop :=
  ∀ {n : ℕ} (A₀ : HMatrix n) (i : Fin n), TVTechnicalCounting.simpleAt A₀ i →
  ContDiffAt ℝ ∞ (fun A => eigenvalue (realHermitianPart A) i) A₀.val ∧
  ContDiffAt ℝ ∞ (fun A => eigProjector (realHermitianPart A) i) A₀.val ∧
  ContDiffAt ℝ ∞ (fun A => eigReduced (realHermitianPart A) i) A₀.val ∧
  ContDiffAt ℝ ∞ (fun A => TVReplacement.qValue (realHermitianPart A) i) A₀.val

open TVTechnicalDerivatives in
open Filter Matrix Set in
open scoped Matrix BigOperators Topology ContDiff in
open TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator in
def TVTechnicalDerivatives.chartOn {n : ℕ} (A : Z → Square n) (U : Z → Square n)
    (lam : Z → Fin n → ℝ) (D : Set Z) (i : Fin n) : Prop :=
  ∀ z ∈ D, Monotone (lam z) ∧ (∀ j ≠ i, lam z j ≠ lam z i) ∧
    (U z)ᴴ * U z = 1 ∧ U z * (U z)ᴴ = 1 ∧
    A z = U z * diagonal (fun j => (lam z j : ℂ)) * (U z)ᴴ

open TVTechnicalDerivatives in
open Filter Matrix Set in
open scoped Matrix BigOperators Topology ContDiff in
open TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator in
noncomputable def TVTechnicalDerivatives.mixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Z → E) (z : Z) (k l : ℕ) : E :=
  iteratedFDeriv ℝ k f z (fun j => if j.val < l then (1,0) else (0,1))

open TVTechnicalDerivatives in
open Filter Matrix Set in
open scoped Matrix BigOperators Topology ContDiff in
open TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator in
noncomputable def TVTechnicalDerivatives.starMatrix {n : ℕ} (A B : Z → Square n) (z : Z) (k m l : ℕ) : Square n :=
  ∑ r ∈ Finset.Icc (l+m-k) (min l m),
    ((l.choose r * (k-l).choose (m-r) : ℕ) : ℂ) • (mixed A z m r * mixed B z (k-m) (l-r))

open TVTechnicalDerivatives in
open Filter Matrix Set in
open scoped Matrix BigOperators Topology ContDiff in
open TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator in
noncomputable def TVTechnicalDerivatives.identityLift {n : ℕ} (f : Z → ℝ) (z : Z) : Square n :=
  (f z : ℂ) • (1 : Square n)


open TVTechnicalDerivatives in
open Filter Matrix Set in
open scoped Matrix BigOperators Topology ContDiff in
open TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator in
def TVTechnicalDerivatives.printedProposition55 : Prop :=
  ∀ {n : ℕ} (D : Set Z) (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n),
    IsOpen D → ContDiffOn ℝ ∞ A D → chartOn A U lam D i →
    ∀ z ∈ D, ∀ k l : ℕ, 1 ≤ k → l ≤ k →
      let f := fun w => lam w i
      let P := fun w => projection (U w) (fun j => j = i)
      let Ri := R lam U i
      let I := (1 : Square n)
      let B := fun w => A w - identityLift f w
      let DP := mixed P z k l
      let DR := mixed Ri z k l
      ((mixed f z k l : ℝ) : ℂ) =
        (∑ m ∈ Finset.Icc 1 k, trace (starMatrix A P z k m l * P z)) -
        (∑ m ∈ Finset.Ico 1 k, trace (starMatrix (identityLift f) P z k m l * P z)) ∧
      DP = -Ri z * mixed A z k l * P z - P z * mixed A z k l * Ri z -
        (∑ m ∈ Finset.Ico 1 k, (Ri z * starMatrix B P z k m l * P z +
          P z * starMatrix P B z k (k-m) l * Ri z)) +
        (∑ m ∈ Finset.Ico 1 k, starMatrix P P z k m l * (I - (2 : ℂ) • P z)) ∧
      DR * P z = -(∑ m ∈ Finset.range k, starMatrix Ri P z k m l) ∧
      DR * (I - P z) = -DP * Ri z - (∑ m ∈ Finset.range k, starMatrix Ri B z k m l * Ri z) ∧
      DR = -DP * Ri z - (∑ m ∈ Finset.range k, starMatrix Ri B z k m l * Ri z) -
        (∑ m ∈ Finset.range k, starMatrix Ri P z k m l)

open TVTechnicalDerivatives in
open Filter Matrix Set in
open scoped Matrix BigOperators Topology ContDiff in
open TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator in
noncomputable def TVTechnicalDerivatives.operatorDerivNorm {n : ℕ} (A : Z → Square n) (z : Z) (k : ℕ) : ℝ :=
  Real.sqrt (∑ l ∈ Finset.range (k+1), ‖mixed A z k l‖ ^ 2)

open TVTechnicalDerivatives in
open Filter Matrix Set in
open scoped Matrix BigOperators Topology ContDiff in
open TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator in
def TVTechnicalDerivatives.printedLemma56 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D > (0 : ℝ),
    ∀ {n : ℕ} (A B C : Square n) (z : Z) (U : Z → Square n) (lam : Z → Fin n → ℝ)
      (i : Fin n) (V r : ℝ),
      A.IsHermitian → B.IsHermitian → C.IsHermitian → orderedChart A B C z lam U →
      0 < V → 0 < r → operatorDerivNorm (perturbation A B C) z 1 ≤ V →
      (∀ j ≠ i, r ≤ |lam z j - lam z i|) →
      derivNorm k (fun w => lam w i) z ≤ D*V^k*r^((1:ℤ)-k) ∧
      operatorDerivNorm (fun w => projection (U w) (fun j => j = i)) z k ≤ D*V^k*r^(-(k:ℤ)) ∧
      operatorDerivNorm (R lam U i) z k ≤ D*V^k*r^(-(k:ℤ)-1) ∧
      derivNorm k (Q lam i) z ≤ D*n*V^k*r^(-(k:ℤ)-2)

open TVTechnicalDerivatives in
open Filter Matrix Set in
open scoped Matrix BigOperators Topology ContDiff in
open TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator in
def TVTechnicalDerivatives.printedLemma59 : Prop :=
  ∀ eps > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
  ∀ m : ℕ, m ≤ 10 → ∃ D > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
    ∀ (A : ℂ → HMatrix n) (p q : Fin n → ℂ) (idx : Fin k → Fin n)
      (G : TVReplacement.TestInput k → ℝ),
      StrictMono idx → TVReplacement.GoodConfiguration A p q eps C₁ idx →
      TVReplacement.SwapTest n eps G (fun _ => (n : ℝ)^eps) →
      (∃ z₀ : ℂ, ‖z₀‖ ≤ (n : ℝ)^(1/2+eps) ∧ TVReplacement.swapFunction A idx G z₀ ≠ 0) →
      ∀ (z : ℂ), ‖z‖ ≤ (n : ℝ)^(1/2+eps) → ∀ j : Fin k,
        let w := (z.re,z.im)
        derivNorm m (fun u => eigenvalue (A ⟨u.1,u.2⟩) (idx j)) w ≤
          D * (n : ℝ)^(5*eps*m) * (n : ℝ)^(-(m:ℝ)) ∧
        derivNorm m (fun u => TVReplacement.qValue (A ⟨u.1,u.2⟩) (idx j)) w ≤
          D * (n : ℝ)^(5*eps*(m+2)) * (n : ℝ)^(-(m:ℝ))





open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
noncomputable def TVTechnicalDerivatives.realPartMatrixLinear (n : ℕ) : Square n →ₗ[ℝ] Square n where
  toFun A := (realHermitianPart A).val
  map_add' A B := by
    change ((1/2 : ℝ) • ((A+B)+(A+B)ᴴ)) =
      (1/2 : ℝ) • (A+Aᴴ) + (1/2 : ℝ) • (B+Bᴴ)
    rw [conjTranspose_add, ← smul_add]
    abel
  map_smul' r A := by
    change (1/2 : ℝ) • (r • A + (r • A)ᴴ) = r • ((1/2 : ℝ) • (A+Aᴴ))
    rw [conjTranspose_smul, star_trivial, ← smul_add, smul_comm]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
noncomputable def TVTechnicalDerivatives.realPartMatrixCLM (n : ℕ) : Square n →L[ℝ] Square n :=
  (realPartMatrixLinear n).toContinuousLinearMap

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.realPart_of_hermitian {n : ℕ} (A : HMatrix n) :
    realHermitianPart A.val = A := by
  apply Subtype.ext
  change (1/2 : ℝ) • (A.val + A.valᴴ) = A.val
  rw [A.property.eq, ← two_smul ℝ, smul_smul]
  norm_num

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.increasingEigenvalue_eq_ordered {n : ℕ} (A : HMatrix n) (i : Fin n) :
    increasingEigenvalue A.property i = eigenvalue A i := by
  simp [increasingEigenvalue, spectralIndex, eigenvalue, IsHermitian.eigenvalues]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.ordered_continuous_on_real_part {n : ℕ} (i : Fin n) :
    Continuous (fun A : Square n => eigenvalue (realHermitianPart A) i) := by
  have hbound (A B : Square n) :
      dist (eigenvalue (realHermitianPart A) i) (eigenvalue (realHermitianPart B) i) ≤
        dist ((realHermitianPart A).val) ((realHermitianPart B).val) := by
    let X := realHermitianPart A
    let Y := realHermitianPart B
    have h := provePrintedWeyl n Y.val (X.val - Y.val) Y.property
      (X.property.sub Y.property) i
    have he : Y.val + (X.val - Y.val) = X.val := by abel
    let Z : HMatrix n := ⟨Y.val + (X.val - Y.val),Y.property.add (X.property.sub Y.property)⟩
    have hZX : Z = X := Subtype.ext he
    change increasingEigenvalue Y.property i - ‖X.val-Y.val‖ ≤ increasingEigenvalue Z.property i ∧
        increasingEigenvalue Z.property i ≤ increasingEigenvalue Y.property i + ‖X.val-Y.val‖ at h
    simp only [increasingEigenvalue_eq_ordered] at h
    have h' := h
    rw [hZX] at h'
    change dist (eigenvalue X i) (eigenvalue Y i) ≤ dist X.val Y.val
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    constructor <;> linarith only [h'.1,h'.2]
  refine Metric.continuous_iff.mpr fun A ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := (Metric.continuous_iff.mp (realPartMatrixCLM n).continuous) A ε hε
  exact ⟨δ,hδ,fun B hb => (hbound B A).trans_lt (h B hb)⟩

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
noncomputable def TVTechnicalDerivatives.finiteEntryCLM {n : ℕ} (i j : Fin n) :
    Square n →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
noncomputable def TVTechnicalDerivatives.spectralRootEquation {n : ℕ} (z : Square n × ℝ) : ℝ :=
  (((z.2 : ℂ) • (1 : Square n) - (realHermitianPart z.1).val).det).re

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.spectralRoot_smooth (n : ℕ) : ContDiff ℝ ∞ (@spectralRootEquation n) := by
  classical
  unfold spectralRootEquation
  simp only [Matrix.det_apply]
  apply Complex.reCLM.contDiff.comp (g := fun z => Complex.reCLM z)
  have hh (i j : Fin n) :
      ContDiff ℝ ∞ (fun z : Square n × ℝ =>
        ((z.2 : ℂ) • (1 : Square n) - (realHermitianPart z.1).val) i j) := by
    change ContDiff ℝ ∞ (fun z : Square n × ℝ =>
      Complex.ofRealCLM z.2 * (1 : Square n) i j - (finiteEntryCLM i j) ((realPartMatrixCLM n) z.1))
    fun_prop
  have hprod (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
      ContDiff ℝ ∞ (fun z : Square n × ℝ =>
        ∏ i ∈ s, ((z.2 : ℂ) • (1 : Square n) - (realHermitianPart z.1).val) (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Square n × ℝ => (1 : ℂ)))
    | insert a s ha IH =>
      simp only [Finset.prod_insert ha]
      exact (hh _ _).mul IH
  exact ContDiff.sum (fun σ _ => (hprod σ _).const_smul _)

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
noncomputable def TVTechnicalDerivatives.orderedIndexEquiv (n : ℕ) : Fin n ≃ Fin n :=
  Fin.revPerm.trans ((Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))))

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.spectralRoot_as_product {n : ℕ} (A : Square n) (x : ℝ) :
    spectralRootEquation (A,x) = ∏ j, (x - eigenvalue (realHermitianPart A) j) := by
  classical
  let H := realHermitianPart A
  have hχ := H.property.charpoly_eq
  have hEval : ((x : ℂ) • (1 : Square n) - H.val).det =
      ∏ j, ((x : ℂ) - (H.property.eigenvalues j : ℂ)) := by
    have hs : ((x : ℂ) • (1 : Square n)) = Matrix.scalar (Fin n) (x : ℂ) := by
      ext i j
      by_cases h : i=j <;> simp [Matrix.scalar, Matrix.one_apply, h]
    rw [hs]
    rw [← Matrix.eval_charpoly, hχ, Polynomial.eval_prod]
    simp
  have hRe : (∏ j, ((x : ℂ) - (H.property.eigenvalues j : ℂ))).re =
      ∏ j, (x - H.property.eigenvalues j) := by
    have hh : (∏ j, ((x : ℂ) - (H.property.eigenvalues j : ℂ))) =
        (↑(∏ j, (x - H.property.eigenvalues j)) : ℂ) := by push_cast; rfl
    rw [hh, Complex.ofReal_re]
  unfold spectralRootEquation
  change (((x : ℂ) • (1 : Square n) - H.val).det).re = _
  rw [hEval,hRe]
  convert (Equiv.prod_comp (orderedIndexEquiv n) (fun j => x - H.property.eigenvalues j)).symm using 2
  simp [H,eigenvalue,IsHermitian.eigenvalues,orderedIndexEquiv]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.spectralRoot_at_eigenvalue {n : ℕ} (A : Square n) (i : Fin n) :
    spectralRootEquation (A,eigenvalue (realHermitianPart A) i) = 0 := by
  rw [spectralRoot_as_product]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.spectralRoot_simple_deriv {n : ℕ} (A : HMatrix n) (i : Fin n) :
    HasDerivAt (fun x => spectralRootEquation (A.val,x))
      (∏ j ∈ Finset.univ.erase i, (eigenvalue A i-eigenvalue A j)) (eigenvalue A i) := by
  classical
  have hEq (x : ℝ) : spectralRootEquation (A.val,x) =
      (x-eigenvalue A i)*∏ j ∈ Finset.univ.erase i, (x-eigenvalue A j) := by
    rw [spectralRoot_as_product, realPart_of_hermitian]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  simp_rw [hEq]
  let G (x : ℝ) := ∏ j ∈ Finset.univ.erase i, (x-eigenvalue A j)
  have hg : DifferentiableAt ℝ G (eigenvalue A i) := by
    unfold G
    fun_prop
  have hd := ((hasDerivAt_id (eigenvalue A i)).sub_const (eigenvalue A i)).mul hg.hasDerivAt
  change HasDerivAt ((fun x => x-eigenvalue A i)*G) (G (eigenvalue A i)) (eigenvalue A i)
  simpa using hd

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.spectralRoot_deriv_invertible {n : ℕ} (A : HMatrix n)
    (i : Fin n) (hi : TVTechnicalCounting.simpleAt A i) :
    (fderiv ℝ spectralRootEquation (A.val,eigenvalue A i) ∘L
      ContinuousLinearMap.inr ℝ (Square n) ℝ).IsInvertible := by
  classical
  let c := ∏ j ∈ Finset.univ.erase i, (eigenvalue A i-eigenvalue A j)
  have hc : c ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (Ne.symm (hi j (Finset.ne_of_mem_erase hj)))
  let z := (A.val,eigenvalue A i)
  have hDiff : DifferentiableAt ℝ (@spectralRootEquation n) z :=
    (spectralRoot_smooth n).differentiable (by simp) z
  have hInr :
      HasFDerivAt (fun x : ℝ => (A.val,x)) (ContinuousLinearMap.inr ℝ (Square n) ℝ) z.2 := by
    simpa [ContinuousLinearMap.inr] using
      (hasFDerivAt_const (𝕜 := ℝ) A.val z.2).prodMk (hasFDerivAt_id z.2)
  have hF := hDiff.hasFDerivAt.comp z.2 hInr
  have he := hF.unique (spectralRoot_simple_deriv A i).hasFDerivAt
  rw [he]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · ext t
    simp [ContinuousLinearMap.smulRight_apply, c, smul_eq_mul, hc, ← mul_assoc, mul_comm]
  · ext t
    simp [ContinuousLinearMap.smulRight_apply, c, smul_eq_mul, hc, ← mul_assoc]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
set_option maxHeartbeats 1000000 in
theorem TVTechnicalDerivatives.smoothOrderedEigenvalueAt {n : ℕ} (A : HMatrix n) (i : Fin n)
    (hi : TVTechnicalCounting.simpleAt A i) :
    ContDiffAt ℝ ∞ (fun B : Square n => eigenvalue (realHermitianPart B) i) A.val := by
  let z := (A.val,eigenvalue A i)
  have hf : ContDiffAt ℝ ∞ (@spectralRootEquation n) z :=
    (spectralRoot_smooth n).contDiffAt
  have hInv := spectralRoot_deriv_invertible A i hi
  have hIF := hf.contDiffAt_implicitFunction (by simp) hInv
  have hEq := hf.eventually_apply_eq_iff_implicitFunction (by simp) hInv
  let F (B : Square n) := (B,eigenvalue (realHermitianPart B) i)
  have hF : Tendsto F (𝓝 A.val) (𝓝 z) := by
    have hc : Continuous F := continuous_id.prodMk (ordered_continuous_on_real_part i)
    have hz : F A.val = z := by simp [F,z,realPart_of_hermitian]
    rw [← hz]
    exact hc.continuousAt
  have hAgree := hF.eventually hEq
  refine hIF.congr_of_eventuallyEq ?_
  filter_upwards [hAgree] with B hB
  exact (hB.mp (by
    change spectralRootEquation (B,eigenvalue (realHermitianPart B) i) =
      spectralRootEquation (A.val,eigenvalue A i)
    have he : spectralRootEquation (A.val,eigenvalue A i) = 0 := by
      simpa only [realPart_of_hermitian] using spectralRoot_at_eigenvalue A.val i
    rw [spectralRoot_at_eigenvalue, he])).symm

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.conjugate_adjugate {n : ℕ} (U X : Square n)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) :
    (U * X * Uᴴ).adjugate = U * X.adjugate * Uᴴ := by
  have hadjU : U.adjugate = U.det • Uᴴ := by
    calc
      U.adjugate = U.adjugate * (U * Uᴴ) := by rw [hU', mul_one]
      _ = U.det • Uᴴ := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  have hadjUh : (Uᴴ).adjugate = (Uᴴ).det • U := by
    calc
      (Uᴴ).adjugate = (Uᴴ).adjugate * (Uᴴ * U) := by rw [hU, mul_one]
      _ = (Uᴴ).det • U := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  have hdet : (Uᴴ).det * U.det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
  have hdet' : U.det * (Uᴴ).det = 1 := by rwa [mul_comm]
  simp only [Matrix.adjugate_mul_distrib, hadjU, hadjUh, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hdet', one_smul, Matrix.mul_assoc]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.simple_diagonal_adjugate {n : ℕ} (f : Fin n → ℂ)
    (i : Fin n) (hi : f i = 0) :
    (Matrix.diagonal f).adjugate =
      (∏ j ∈ Finset.univ.erase i, f j) • Matrix.diagonal (fun j => if j = i then 1 else 0) := by
  classical
  rw [Matrix.adjugate_diagonal]
  ext l m
  by_cases he : l = m
  · subst m
    by_cases hl : l = i
    · subst l
      simp
    · rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.diagonal_apply_eq, if_neg hl, smul_zero]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hl,Finset.mem_univ _⟩) hi
  · simp [Matrix.diagonal_apply_ne _ he]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.traced_single_coordinate_projection {n : ℕ}
    (U : Square n) (hU : Uᴴ * U = 1) (j : Fin n) :
    Matrix.trace (U * Matrix.diagonal (fun k => if k = j then (1:ℂ) else 0) * Uᴴ) = 1 := by
  classical
  rw [Matrix.trace_mul_cycle, hU, one_mul, Matrix.trace_diagonal]
  simp

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
noncomputable def TVTechnicalDerivatives.singleEntryCLM {n : ℕ} (i j : Fin n) : ℂ →L[ℝ] Square n :=
  (Matrix.singleLinearMap ℝ i j).toContinuousLinearMap

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.smooth_matrix_from_entries {n : ℕ} {B : Square n → Square n}
    {A : Square n} (h : ∀ i j, ContDiffAt ℝ ∞ (fun X => B X i j) A) :
    ContDiffAt ℝ ∞ B A := by
  classical
  have hB : B = fun X => ∑ i, ∑ j, singleEntryCLM i j (B X i j) := by
    ext X l m
    simp only [singleEntryCLM, LinearMap.coe_toContinuousLinearMap, Matrix.singleLinearMap_apply,
      Matrix.single, Matrix.of_apply, Matrix.sum_apply, ite_and]
    simp [Matrix.single,Matrix.of_apply,ite_and,Finset.sum_ite_eq']
  rw [hB]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (singleEntryCLM i j).contDiff.contDiffAt.comp A (h i j)

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.smooth_det_from_entries {n : ℕ} {B : Square n → Square n}
    {A : Square n} (h : ∀ i j, ContDiffAt ℝ ∞ (fun X => B X i j) A) :
    ContDiffAt ℝ ∞ (fun X => (B X).det) A := by
  classical
  simp only [Matrix.det_apply]
  have hprod (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
      ContDiffAt ℝ ∞ (fun X => ∏ i ∈ s, B X (σ i) i) A := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Square n => (1 : ℂ)) A)
    | insert a s ha IH => simpa only [Finset.prod_insert ha] using (h (σ a) a).mul IH
  exact ContDiffAt.sum fun σ _ => (hprod σ _).const_smul _

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.smooth_adjugate_at {n : ℕ} {B : Square n → Square n}
    {A : Square n} (h : ContDiffAt ℝ ∞ B A) :
    ContDiffAt ℝ ∞ (fun X => (B X).adjugate) A := by
  classical
  apply smooth_matrix_from_entries
  intro i j
  simp only [Matrix.adjugate_apply]
  apply smooth_det_from_entries
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne ha]
    exact (finiteEntryCLM a b).contDiff.contDiffAt.comp A h

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.smooth_trace_at {n : ℕ} {B : Square n → Square n}
    {A : Square n} (h : ContDiffAt ℝ ∞ B A) :
    ContDiffAt ℝ ∞ (fun X => Matrix.trace (B X)) A := by
  unfold Matrix.trace
  exact ContDiffAt.sum (fun j _ => (finiteEntryCLM j j).contDiff.contDiffAt.comp A h)

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.unitary_spectral_relations {n : ℕ} (A : HMatrix n) :
    let U := A.property.eigenvectorUnitary.val
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A.val = U * Matrix.diagonal (fun j => (A.property.eigenvalues j : ℂ)) * Uᴴ := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · exact (Unitary.mem_iff.mp A.property.eigenvectorUnitary.property).1
  · exact (Unitary.mem_iff.mp A.property.eigenvectorUnitary.property).2
  · simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Function.comp_def] using
      A.property.spectral_theorem

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.eigenvalue_equiv_order {n : ℕ} (A : HMatrix n) (i : Fin n) :
    A.property.eigenvalues (orderedIndexEquiv n i) = eigenvalue A i := by
  simp [orderedIndexEquiv,IsHermitian.eigenvalues,eigenvalue]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.projection_equiv_order {n : ℕ} (A : HMatrix n) (i : Fin n) :
    let U := A.property.eigenvectorUnitary.val
    eigProjector A i = U * Matrix.diagonal (fun j => if j=orderedIndexEquiv n i then (1:ℂ) else 0) * Uᴴ := by
  classical
  unfold eigProjector TVReplacement.basedProjection
  apply congrArg (fun f : Fin n → ℂ =>
    A.property.eigenvectorUnitary.val * Matrix.diagonal f * A.property.eigenvectorUnitary.valᴴ)
  funext j
  have hE : (Fin.cast (Fintype.card_fin n)
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) :
        Fin (Fintype.card (Fin n)) ≃ Fin n).symm j)).rev = i ↔ j = orderedIndexEquiv n i := by
    change (orderedIndexEquiv n).symm j = i ↔ _
    exact Equiv.symm_apply_eq (orderedIndexEquiv n)
  simp [hE]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
noncomputable def TVTechnicalDerivatives.shiftedEigenMatrix {n : ℕ} (A : HMatrix n) (i : Fin n) : Square n :=
  A.val - (eigenvalue A i : ℂ) • 1

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.spectral_shifted_formula {n : ℕ} (A : HMatrix n) (i : Fin n) :
    let U := A.property.eigenvectorUnitary.val
    shiftedEigenMatrix A i = U * Matrix.diagonal
      (fun j => ((A.property.eigenvalues j - eigenvalue A i : ℝ) : ℂ)) * Uᴴ := by
  dsimp
  let U := A.property.eigenvectorUnitary.val
  obtain ⟨_,hU,hA⟩ := unitary_spectral_relations A
  change A.val = U * Matrix.diagonal _ * Uᴴ at hA
  have hC : Matrix.diagonal (fun _ : Fin n => (eigenvalue A i : ℂ)) =
      (eigenvalue A i : ℂ) • (1 : Square n) := by
    ext a b
    by_cases h : a = b <;> simp [Matrix.one_apply,h]
  unfold shiftedEigenMatrix
  refine (congrArg (fun X : Square n => X - (eigenvalue A i : ℂ) • 1) hA).trans ?_
  simp_rw [Complex.ofReal_sub]
  rw [← Matrix.diagonal_sub, Matrix.mul_sub, Matrix.sub_mul, hC, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, show U * Uᴴ = 1 from hU]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.spectral_adjugate_trace {n : ℕ} (A : HMatrix n) (i : Fin n)
    (hi : TVTechnicalCounting.simpleAt A i) :
    let M := (shiftedEigenMatrix A i).adjugate
    M.trace ≠ 0 ∧ M.trace⁻¹ • M = eigProjector A i := by
  classical
  let f (j : Fin n) := ((A.property.eigenvalues j - eigenvalue A i : ℝ) : ℂ)
  let k := orderedIndexEquiv n i
  let U := A.property.eigenvectorUnitary.val
  have hfk : f k = 0 := by simp [f,k,eigenvalue_equiv_order]
  have hnz (j : Fin n) (hj : j ≠ k) : f j ≠ 0 := by
    let l := (orderedIndexEquiv n).symm j
    have hl : l ≠ i := by simpa [l,k,Equiv.symm_apply_eq] using hj
    have hjl : orderedIndexEquiv n l = j := Equiv.apply_symm_apply _ _
    rw [← hjl, show f (orderedIndexEquiv n l) = (↑(eigenvalue A l - eigenvalue A i) : ℂ) by
      simp [f,eigenvalue_equiv_order]]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hi l hl))
  let P := eigProjector A i
  let c := ∏ j ∈ Finset.univ.erase k, f j
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j hj => hnz j (Finset.ne_of_mem_erase hj))
  obtain ⟨hU,hU',_⟩ := unitary_spectral_relations A
  have hP : P = U * Matrix.diagonal (fun j => if j = k then (1:ℂ) else 0) * Uᴴ :=
    projection_equiv_order A i
  have hShift : shiftedEigenMatrix A i = U * Matrix.diagonal f * Uᴴ :=
    spectral_shifted_formula A i
  have hM : (shiftedEigenMatrix A i).adjugate = c • P := by
    rw [hShift, conjugate_adjugate U _ hU hU', simple_diagonal_adjugate f k hfk, hP,
      Matrix.mul_smul, Matrix.smul_mul]
  have ht : P.trace = 1 := hP ▸ traced_single_coordinate_projection U hU k
  dsimp only
  rw [hM, Matrix.trace_smul, ht, smul_eq_mul, mul_one]
  exact ⟨hc, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.smoothOrderedProjectorAt {n : ℕ} (A : HMatrix n) (i : Fin n)
    (hi : TVTechnicalCounting.simpleAt A i) :
    ContDiffAt ℝ ∞ (fun B : Square n => eigProjector (realHermitianPart B) i) A.val := by
  classical
  let B (X : Square n) := shiftedEigenMatrix (realHermitianPart X) i
  have hEigen := smoothOrderedEigenvalueAt A i hi
  have hB : ContDiffAt ℝ ∞ B A.val :=
    (realPartMatrixCLM n).contDiff.contDiffAt.sub
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp A.val hEigen).smul contDiffAt_const)
  have hAdj := smooth_adjugate_at hB
  have hTr := smooth_trace_at hAdj
  have hBase : (B A.val).adjugate.trace ≠ 0 := by
    simpa [B,realPart_of_hermitian] using (spectral_adjugate_trace A i hi).1
  have hP := (hTr.inv hBase).smul hAdj
  have hGap (j : Fin n) (hj : j ≠ i) : ∀ᶠ X in 𝓝 A.val,
      eigenvalue (realHermitianPart X) j ≠ eigenvalue (realHermitianPart X) i := by
    have hC : ContinuousAt (fun X => eigenvalue (realHermitianPart X) j -
        eigenvalue (realHermitianPart X) i) A.val := (ordered_continuous_on_real_part j).continuousAt.sub
          (ordered_continuous_on_real_part i).continuousAt
    have hAt : eigenvalue A j ≠ eigenvalue A i := hi j hj
    have hn : eigenvalue (realHermitianPart A.val) j - eigenvalue (realHermitianPart A.val) i ≠ 0 :=
      sub_ne_zero.mpr (by simpa [realPart_of_hermitian] using hAt)
    exact (hC.eventually_ne hn).mono (fun _ hX => sub_ne_zero.mp hX)
  apply hP.congr_of_eventuallyEq
  have hEvery : ∀ᶠ X in 𝓝 A.val, ∀ j ∈ Finset.univ.erase i,
      eigenvalue (realHermitianPart X) j ≠ eigenvalue (realHermitianPart X) i :=
    (Filter.eventually_all_finset (Finset.univ.erase i)).mpr
      (fun j hj => hGap j (Finset.ne_of_mem_erase hj))
  filter_upwards [hEvery] with X hX
  have hSimple : TVTechnicalCounting.simpleAt (realHermitianPart X) i := by
    intro j hj
    exact hX j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  exact (spectral_adjugate_trace (realHermitianPart X) i hSimple).2.symm

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
noncomputable def TVTechnicalDerivatives.spectralCoordinateMap {n : ℕ} (A : HMatrix n) :
    (Fin n → ℂ) →ₗ[ℂ] Square n where
  toFun f := let U := A.property.eigenvectorUnitary.val; U * Matrix.diagonal f * Uᴴ
  map_add' f g := by
    let U := A.property.eigenvectorUnitary.val
    change U * Matrix.diagonal (fun j => f j+g j) * Uᴴ = _
    rw [← Matrix.diagonal_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c f := by simp [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.spectralCoordinate_mul {n : ℕ} (A : HMatrix n) (f g : Fin n → ℂ) :
    spectralCoordinateMap A (f*g) = spectralCoordinateMap A f * spectralCoordinateMap A g := by
  let U := A.property.eigenvectorUnitary.val
  have hU : Uᴴ * U = 1 := (unitary_spectral_relations A).1
  change U * Matrix.diagonal (f*g) * Uᴴ =
    (U * Matrix.diagonal f * Uᴴ) * (U * Matrix.diagonal g * Uᴴ)
  rw [Matrix.mul_assoc (U * Matrix.diagonal f) Uᴴ, Matrix.mul_assoc U (Matrix.diagonal g) Uᴴ,
    ← Matrix.mul_assoc Uᴴ U, hU, one_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.diagonal f) (Matrix.diagonal g) Uᴴ, Matrix.diagonal_mul_diagonal']
  rfl

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.spectralCoordinate_one {n : ℕ} (A : HMatrix n) :
    spectralCoordinateMap A 1 = 1 := by
  let U := A.property.eigenvectorUnitary.val
  change U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ = 1
  rw [Matrix.diagonal_one, mul_one, show U * Uᴴ = 1 from (unitary_spectral_relations A).2.1]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.spectralCoordinate_trace {n : ℕ} (A : HMatrix n) (f : Fin n → ℂ) :
    (spectralCoordinateMap A f).trace = ∑ j, f j := by
  let U := A.property.eigenvectorUnitary.val
  change (U * Matrix.diagonal f * Uᴴ).trace = _
  rw [Matrix.trace_mul_cycle, show Uᴴ * U = 1 from (unitary_spectral_relations A).1, one_mul,
    Matrix.trace_diagonal]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
noncomputable def TVTechnicalDerivatives.reciprocalOnComplement {n : ℕ} (A : HMatrix n) (i : Fin n) :
    Fin n → ℂ := fun j =>
      if j = orderedIndexEquiv n i then 0
      else ((A.property.eigenvalues j : ℂ) - (eigenvalue A i : ℂ))⁻¹

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.reduced_is_spectralCoordinate {n : ℕ} (A : HMatrix n) (i : Fin n) :
    eigReduced A i = spectralCoordinateMap A (reciprocalOnComplement A i) := by
  classical
  let f (j : Fin n) : ℂ := ((eigenvalue A j-eigenvalue A i : ℝ) : ℂ)⁻¹
  let χ (j k : Fin n) : ℂ := if k = orderedIndexEquiv n j then 1 else 0
  have hP (j : Fin n) : eigProjector A j = spectralCoordinateMap A (χ j) :=
    projection_equiv_order A j
  unfold eigReduced
  change (∑ j ∈ Finset.univ.erase i, f j • eigProjector A j) = _
  simp only [hP, ← map_smul, ← map_sum]
  apply congrArg (spectralCoordinateMap A)
  funext k
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, χ, smul_eq_mul, mul_ite, mul_zero, mul_one]
  let j := (orderedIndexEquiv n).symm k
  have he (a : Fin n) : k = orderedIndexEquiv n a ↔ a = j :=
    (Equiv.symm_apply_eq (orderedIndexEquiv n)).symm.trans eq_comm
  simp only [he, Finset.sum_ite_eq', Finset.mem_erase, Finset.mem_univ, and_true]
  have hk : orderedIndexEquiv n j = k := Equiv.apply_symm_apply _ _
  by_cases hi : j = i
  · simp [hi,reciprocalOnComplement,← hk]
  · have hh : k ≠ orderedIndexEquiv n i := fun h => hi (by simpa [j,h])
    simp [hi,reciprocalOnComplement,hh,f, ← hk, eigenvalue_equiv_order]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
noncomputable def TVTechnicalDerivatives.regularizedShiftCoordinate {n : ℕ} (A : HMatrix n) (i : Fin n) :
    Fin n → ℂ := fun j => if j = orderedIndexEquiv n i then 1 else
      (A.property.eigenvalues j : ℂ) - (eigenvalue A i : ℂ)

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.regularized_shift_spectrum {n : ℕ} (A : HMatrix n) (i : Fin n) :
    shiftedEigenMatrix A i + eigProjector A i =
      spectralCoordinateMap A (regularizedShiftCoordinate A i) := by
  classical
  let f (j : Fin n) : ℂ := ((A.property.eigenvalues j - eigenvalue A i : ℝ) : ℂ)
  let χ (j : Fin n) : ℂ := if j = orderedIndexEquiv n i then 1 else 0
  have hS : shiftedEigenMatrix A i = spectralCoordinateMap A f := spectral_shifted_formula A i
  have hP : eigProjector A i = spectralCoordinateMap A χ := projection_equiv_order A i
  rw [hS,hP,← map_add]
  apply congrArg (spectralCoordinateMap A)
  funext j
  change f j + χ j = _
  by_cases hj : j = orderedIndexEquiv n i
  · subst j
    simp [f,χ,regularizedShiftCoordinate,eigenvalue_equiv_order]
  · simp [f,χ,hj,regularizedShiftCoordinate]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.regularized_shift_mul_reduced {n : ℕ} (A : HMatrix n) (i : Fin n)
    (hi : TVTechnicalCounting.simpleAt A i) :
    (shiftedEigenMatrix A i + eigProjector A i) * (eigReduced A i + eigProjector A i) = 1 := by
  classical
  rw [regularized_shift_spectrum,reduced_is_spectralCoordinate]
  let χ (j : Fin n) : ℂ := if j = orderedIndexEquiv n i then 1 else 0
  have hP : eigProjector A i = spectralCoordinateMap A χ := projection_equiv_order A i
  rw [hP, ← map_add, ← spectralCoordinate_mul, ← spectralCoordinate_one A]
  apply congrArg (spectralCoordinateMap A)
  funext j
  change regularizedShiftCoordinate A i j * (reciprocalOnComplement A i j + χ j) = 1
  by_cases hj : j = orderedIndexEquiv n i
  · simp [regularizedShiftCoordinate,χ,reciprocalOnComplement,hj]
  · let k := (orderedIndexEquiv n).symm j
    have hk : k ≠ i := by simpa [k, Equiv.symm_apply_eq] using hj
    have he : orderedIndexEquiv n k = j := Equiv.apply_symm_apply _ _
    have hf : (A.property.eigenvalues j : ℂ) - (eigenvalue A i : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, ← he, eigenvalue_equiv_order]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hi k hk))
    simp [regularizedShiftCoordinate,χ,reciprocalOnComplement,hj,hf]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.smooth_matrix_inverse_at {n : ℕ} {B : Square n → Square n}
    {A : Square n} (h : ContDiffAt ℝ ∞ B A) (hD : (B A).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun X => (B X)⁻¹) A := by
  have hDet : ContDiffAt ℝ ∞ (fun X => (B X).det) A :=
    smooth_det_from_entries (fun i j => (finiteEntryCLM i j).contDiff.contDiffAt.comp A h)
  have hSmooth := (hDet.inv hD).smul (smooth_adjugate_at h)
  have hFormula : ((fun X : Square n => (B X).det)⁻¹ • (fun X => (B X).adjugate)) =
      (fun X => (B X)⁻¹) := by
    funext X
    change (B X).det⁻¹ • (B X).adjugate = (B X)⁻¹
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
  exact hFormula ▸ hSmooth

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.smoothOrderedReducedAt {n : ℕ} (A : HMatrix n) (i : Fin n) (hi : TVTechnicalCounting.simpleAt A i) :
    ContDiffAt ℝ ∞ (fun B : Square n => eigReduced (realHermitianPart B) i) A.val := by
  classical
  let D (B : Square n) := shiftedEigenMatrix (realHermitianPart B) i + eigProjector (realHermitianPart B) i
  have hEigen := smoothOrderedEigenvalueAt A i hi
  have hP := smoothOrderedProjectorAt A i hi
  have hShift : ContDiffAt ℝ ∞ (fun B => shiftedEigenMatrix (realHermitianPart B) i) A.val :=
    (realPartMatrixCLM n).contDiff.contDiffAt.sub
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp A.val hEigen).smul contDiffAt_const)
  have hD : ContDiffAt ℝ ∞ D A.val := hShift.add hP
  have hInv : (D A.val).det ≠ 0 := by
    have hh := congrArg Matrix.det (regularized_shift_mul_reduced A i hi)
    rw [Matrix.det_mul, Matrix.det_one] at hh
    simpa [D,realPart_of_hermitian] using left_ne_zero_of_mul_eq_one hh
  have hSmooth := (smooth_matrix_inverse_at hD hInv).sub hP
  apply hSmooth.congr_of_eventuallyEq
  have hGap (j : Fin n) (hj : j ≠ i) : ∀ᶠ X in 𝓝 A.val,
      eigenvalue (realHermitianPart X) j ≠ eigenvalue (realHermitianPart X) i := by
    have hC : ContinuousAt (fun X => eigenvalue (realHermitianPart X) j -
        eigenvalue (realHermitianPart X) i) A.val := (ordered_continuous_on_real_part j).continuousAt.sub
          (ordered_continuous_on_real_part i).continuousAt
    have hAt : eigenvalue A j ≠ eigenvalue A i := hi j hj
    have hn : eigenvalue (realHermitianPart A.val) j - eigenvalue (realHermitianPart A.val) i ≠ 0 :=
      sub_ne_zero.mpr (by simpa [realPart_of_hermitian] using hAt)
    exact (hC.eventually_ne hn).mono (fun _ hX => sub_ne_zero.mp hX)
  have hEvery := (Filter.eventually_all_finset (Finset.univ.erase i)).mpr
    (fun j hj => hGap j (Finset.ne_of_mem_erase hj))
  filter_upwards [hEvery] with X hX
  have hLocal : TVTechnicalCounting.simpleAt (realHermitianPart X) i :=
    fun j hj => hX j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  have hExact := Matrix.inv_eq_right_inv (regularized_shift_mul_reduced (realHermitianPart X) i hLocal)
  change eigReduced (realHermitianPart X) i = (D X)⁻¹ - eigProjector (realHermitianPart X) i
  dsimp only [D]
  rw [hExact,add_sub_cancel_right]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.gap_sum_from_resolvent {n : ℕ} (A : HMatrix n) (i : Fin n) :
    ((eigReduced A i)^2).trace.re = TVReplacement.qValue A i := by
  classical
  rw [pow_two,reduced_is_spectralCoordinate,← spectralCoordinate_mul,spectralCoordinate_trace]
  change Complex.reCLM (∑ j, reciprocalOnComplement A i j * reciprocalOnComplement A i j) = _
  rw [map_sum, ← Equiv.sum_comp (orderedIndexEquiv n)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hn : Complex.reCLM
      (reciprocalOnComplement A i (orderedIndexEquiv n i) *
        reciprocalOnComplement A i (orderedIndexEquiv n i)) = 0 := by
    simp [reciprocalOnComplement]
  rw [hn,add_zero]
  unfold TVReplacement.qValue
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp only [reciprocalOnComplement, Equiv.apply_eq_iff_eq, if_neg hji, eigenvalue_equiv_order]
  rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re,
    ← pow_two, ← abs_inv, sq_abs]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.provePrintedLemma54 : printedLemma54 := by
  intro n A i hi
  have hEigen := smoothOrderedEigenvalueAt A i hi
  have hP := smoothOrderedProjectorAt A i hi
  have hR := smoothOrderedReducedAt A i hi
  refine ⟨hEigen,hP,hR,?_⟩
  have hSquare : ContDiffAt ℝ ∞ (fun X : Square n => (eigReduced (realHermitianPart X) i)^2) A.val := by
    simpa only [pow_two] using hR.mul hR
  have hTrace := smooth_trace_at hSquare
  have hQ := Complex.reCLM.contDiff.contDiffAt.comp A.val hTrace
  have he : (Complex.reCLM ∘ fun X : Square n => ((eigReduced (realHermitianPart X) i)^2).trace) =
      fun X => TVReplacement.qValue (realHermitianPart X) i := by
    funext X
    exact gap_sum_from_resolvent (realHermitianPart X) i
  rwa [he] at hQ

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.norm_reduced_le_inverse_gap {n : ℕ} (A : HMatrix n) (i : Fin n)
    {r : ℝ} (hr : 0 < r) (hGap : ∀ j ≠ i, r ≤ |eigenvalue A j-eigenvalue A i|) :
    ‖eigReduced A i‖ ≤ 1/r := by
  rw [reduced_is_spectralCoordinate]
  let U := A.property.eigenvectorUnitary
  change ‖U.val * Matrix.diagonal (reciprocalOnComplement A i) * (star U).val‖ ≤ _
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let k := (orderedIndexEquiv n).symm j
  by_cases hj : j = orderedIndexEquiv n i
  · simp [reciprocalOnComplement,hj,hr.le]
  · have hk : k ≠ i := by simpa [k, Equiv.symm_apply_eq] using hj
    have he : orderedIndexEquiv n k = j := Equiv.apply_symm_apply _ _
    rw [reciprocalOnComplement,if_neg hj, norm_inv, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, ← he, eigenvalue_equiv_order, one_div]
    exact inv_anti₀ hr (hGap k hk)

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.matrixEntry_norm_le_operator {n : ℕ} (B : Square n) (j k : Fin n) :
    ‖B j k‖ ≤ ‖B‖ := by
  classical
  let u := EuclideanSpace.single k (1 : ℂ)
  let w := (EuclideanSpace.equiv (Fin n) ℂ).symm (B *ᵥ u)
  have hB : ‖w‖ ≤ ‖B‖ := by
    have hb := Matrix.l2_opNorm_mulVec B u
    simpa [w,u,EuclideanSpace.single,PiLp.norm_single] using hb
  have hentry : w j = B j k := by
    simp [w,u,Matrix.mulVec,dotProduct,EuclideanSpace.single,PiLp.single_apply,eq_comm]
  rw [← hentry]
  exact (PiLp.norm_apply_le w j).trans hB

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.trace_rank_one_projection_bound {n : ℕ} (A : HMatrix n) (i : Fin n) (B : Square n) :
    ‖(B * eigProjector A i).trace‖ ≤ ‖B‖ := by
  classical
  let U := A.property.eigenvectorUnitary
  let j := orderedIndexEquiv n i
  let D : Square n := Matrix.diagonal (fun k => if k = j then (1:ℂ) else 0)
  let C : Square n := (star U).val * B * U.val
  have hC : ‖C‖ = ‖B‖ := by
    dsimp only [C]
    rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  have hP : eigProjector A i = U.val * D * (star U).val := projection_equiv_order A i
  have hTrace : (B * eigProjector A i).trace = C j j := by
    calc
      (B * eigProjector A i).trace = (B * U.val * D * (star U).val).trace := by
        rw [hP]
        simp only [Matrix.mul_assoc]
      _ = (C * D).trace := by
        rw [Matrix.trace_mul_comm]
        simp only [C,Matrix.mul_assoc]
      _ = _ := by simp [Matrix.trace,Matrix.diag,Matrix.mul_diagonal,D,mul_ite]
  rw [hTrace,← hC]
  exact matrixEntry_norm_le_operator C j j

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.trace_norm_le_dimension_mul_operator {n : ℕ} (B : Square n) :
    ‖B.trace‖ ≤ (n : ℝ)*‖B‖ := by
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  simpa [Matrix.diag,Finset.card_univ,Finset.sum_const,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => matrixEntry_norm_le_operator B j j))

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices MatrixSpectralReadback09060510 in
open Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff BigOperators Topology in
set_option maxRecDepth 2500 in
theorem TVTechnicalDerivatives.simpleSpectrumProjectionIdentities {n : ℕ} (A : HMatrix n) (i : Fin n)
    (hi : TVTechnicalCounting.simpleAt A i) :
    let P := eigProjector A i
    let B := shiftedEigenMatrix A i
    let R := eigReduced A i
    P.trace = 1 ∧ P*P = P ∧ B*P = 0 ∧ P*B = 0 ∧ B*R = 1-P ∧ R*B = 1-P ∧ P*R = 0 ∧ R*P = 0 := by
  classical
  dsimp only
  let k := orderedIndexEquiv n i
  let p (j : Fin n) : ℂ := if j=k then 1 else 0
  let f (j : Fin n) : ℂ := (A.property.eigenvalues j : ℂ) - (eigenvalue A i : ℂ)
  let r := reciprocalOnComplement A i
  let S := spectralCoordinateMap A
  have hP : eigProjector A i = S p := projection_equiv_order A i
  have hB : shiftedEigenMatrix A i = S f := by
    simpa [S,spectralCoordinateMap,f] using spectral_shifted_formula A i
  have hR : eigReduced A i = S r := reduced_is_spectralCoordinate A i
  have hTr : (S p).trace = 1 := by
    simpa [p,S] using spectralCoordinate_trace A p
  have hMul (u v : Fin n → ℂ) : S u * S v = S (u*v) :=
    (spectralCoordinate_mul A u v).symm
  have hz : f k = 0 := by simp [f,k,eigenvalue_equiv_order]
  have hDiff (j : Fin n) (hj : j ≠ k) : f j ≠ 0 := by
    let t := (orderedIndexEquiv n).symm j
    have ht : t ≠ i := by simpa [t,k,Equiv.symm_apply_eq] using hj
    have hEq : orderedIndexEquiv n t = j := Equiv.apply_symm_apply _ _
    rw [← hEq]
    simpa [f,eigenvalue_equiv_order] using Complex.ofReal_ne_zero.mpr
      (sub_ne_zero.mpr (show eigenvalue A t ≠ eigenvalue A i from hi t ht))
  have hSq : p*p=p := by
    funext j
    by_cases hj : j=k <;> simp [p,hj]
  have hFp : f*p=0 := by
    funext j
    by_cases hj : j=k
    · subst j
      simp [p,hz]
    · simp [hj,p]
  have hPr : p*r=0 := by
    funext j
    by_cases hj : j=k <;> simp [p,r,reciprocalOnComplement,k,hj]
  have hFr : f*r=1-p := by
    funext j
    by_cases hj : j=k
    · subst j
      simp [p,r,reciprocalOnComplement,k,hz]
    · have hk : j ≠ orderedIndexEquiv n i := hj
      have hr : r j = (f j)⁻¹ := by simp [r,f,reciprocalOnComplement,hk]
      change f j * r j = 1-p j
      rw [hr,mul_inv_cancel₀ (hDiff j hj)]
      simp [p,hj]
  rw [hP,hB,hR,hTr]
  simp only [hMul,hSq,hFp,hPr,hFr,map_zero,map_sub,
    show S 1 = 1 from spectralCoordinate_one A]
  rw [mul_comm p f,hFp,mul_comm r f,hFr,mul_comm r p,hPr]
  simp [S,spectralCoordinate_one]




open TVTechnicalDerivatives in
open Matrix TVBetterBound in
structure TVTechnicalDerivatives.SpectralJetRelations55 {n : ℕ} (P B R A₁ P₁ R₁ BP₀ PB₀ PP₀ RB₀ RP₀ : Square n)
    (eigenvalue₁ : ℂ) : Prop where
  idempotent : P*P = P
  rankTrace : P.trace = 1
  leftKernel : B*P = 0
  rightKernel : P*B = 0
  leftInverse : R*B = 1-P
  rightInverse : B*R = 1-P
  leftOrthogonal : R*P = 0
  rightOrthogonal : P*R = 0
  eigenLeft : B*P₁ + A₁*P + BP₀ = eigenvalue₁ • P
  eigenRight : P₁*B + P*A₁ + PB₀ = eigenvalue₁ • P
  projection : P₁*P + P*P₁ + PP₀ = P₁
  inverse : R₁*B + RB₀ = -P₁
  resolventProjection : R₁*P + RP₀ = 0


open TVTechnicalDerivatives in
open Matrix TVBetterBound in
theorem TVTechnicalDerivatives.spectralJetRecurrences55 {n : ℕ} {P B R A₁ P₁ R₁ BP₀ PB₀ PP₀ RB₀ RP₀ : Square n}
    {eigenvalue₁ : ℂ} (h : SpectralJetRelations55 P B R A₁ P₁ R₁ BP₀ PB₀ PP₀ RB₀ RP₀ eigenvalue₁) :
    eigenvalue₁ = ((A₁*P + BP₀)*P).trace ∧
    P₁ = -R*A₁*P - P*A₁*R - (R*BP₀*P + P*PB₀*R) + PP₀*(1-2 • P) ∧
    R₁*P = -RP₀ ∧
    R₁*(1-P) = -P₁*R - RB₀*R ∧
    R₁ = -P₁*R - RB₀*R - RP₀ := by
  have hTraceZero : (B*P₁*P).trace = 0 := by
    rw [Matrix.trace_mul_cycle, show P*B*P₁ = 0 by rw [h.rightKernel, zero_mul], Matrix.trace_zero]
  have hTraceEquation := congrArg (fun V : Square n => (V*P).trace) h.eigenLeft
  have hTraceEigenvalue : ((A₁*P+BP₀)*P).trace = eigenvalue₁ := by
    change (((B*P₁ + A₁*P + BP₀)*P).trace) = ((eigenvalue₁ • P)*P).trace at hTraceEquation
    rw [Matrix.smul_mul, h.idempotent, Matrix.trace_smul, h.rankTrace, smul_eq_mul, mul_one] at hTraceEquation
    rw [add_assoc, Matrix.add_mul, Matrix.trace_add, hTraceZero, zero_add] at hTraceEquation
    exact hTraceEquation
  have hMixedL : (1-P)*P₁*P = -R*A₁*P - R*BP₀*P := by
    have hl := congrArg (fun V : Square n => R*V*P) h.eigenLeft
    have hkill : R*(eigenvalue₁ • P)*P = 0 := by rw [Matrix.mul_smul, h.leftOrthogonal, smul_zero, zero_mul]
    rw [hkill] at hl
    simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, h.leftInverse] at hl
    rw [Matrix.mul_assoc (R*A₁) P P] at hl
    rw [h.idempotent] at hl
    linear_combination (norm := noncomm_ring) hl
  have hMixedR : P*P₁*(1-P) = -P*A₁*R - P*PB₀*R := by
    have hr := congrArg (fun V : Square n => P*V*R) h.eigenRight
    have hkill : P*(eigenvalue₁ • P)*R = 0 := by
      rw [Matrix.mul_smul, h.idempotent, Matrix.smul_mul, h.rightOrthogonal, smul_zero]
    rw [hkill] at hr
    simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc] at hr
    rw [Matrix.mul_assoc (P*P₁) B R, h.rightInverse, h.idempotent] at hr
    linear_combination (norm := noncomm_ring) hr
  have hDiagP : P*P₁*P = -PP₀*P := by
    have hp := congrArg (fun V : Square n => V*P) h.projection
    simp only [Matrix.add_mul, Matrix.mul_assoc P₁ P P, h.idempotent] at hp
    linear_combination (norm := noncomm_ring) hp
  have hDiagQ : (1-P)*P₁*(1-P) = PP₀*(1-P) := by
    have hkill : P*(1-P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h.idempotent, sub_self]
    have hq := congrArg (fun V : Square n => V*(1-P)) h.projection
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc P₁ P (1-P), hkill, Matrix.mul_zero,
      zero_add, Matrix.mul_assoc P P₁ (1-P)] at hq
    linear_combination (norm := noncomm_ring) -hq
  have hP₁ : P₁ = P*P₁*P + (1-P)*P₁*(1-P) + (1-P)*P₁*P + P*P₁*(1-P) := by
    noncomm_ring
  rw [hDiagP,hDiagQ,hMixedL,hMixedR] at hP₁
  have hRP : R₁*P = -RP₀ := by
    linear_combination (norm := noncomm_ring) h.resolventProjection
  have hRQ : R₁*(1-P) = -P₁*R - RB₀*R := by
    have hr := congrArg (fun V : Square n => V*R) h.inverse
    rw [Matrix.add_mul, Matrix.mul_assoc R₁ B R, h.rightInverse, Matrix.neg_mul] at hr
    linear_combination (norm := noncomm_ring) hr
  refine ⟨hTraceEigenvalue.symm, ?_, hRP, hRQ, ?_⟩
  · rw [two_smul]
    linear_combination (norm := noncomm_ring) hP₁
  · linear_combination (norm := noncomm_ring) hRP + hRQ






open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
noncomputable def TVTechnicalDerivatives.directional (v : X) (f : X → E) (x : X) : E :=
  fderiv ℝ f x v

open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
noncomputable def TVTechnicalDerivatives.repeatDirectional (v : X) : ℕ → (X → E) → X → E
  | 0, f => f
  | j+1, f => directional v (repeatDirectional v j f)

open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem TVTechnicalDerivatives.repeatDirectional_succ_inner (v : X) (j : ℕ) (f : X → E) :
    repeatDirectional v (j+1) f = repeatDirectional v j (directional v f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change directional v (repeatDirectional v (j+1) f) =
      directional v (repeatDirectional v j (directional v f))
    rw [ih]

open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem TVTechnicalDerivatives.smooth_directional {D : Set X} (hD : IsOpen D) {f : X → E}
    (hf : ContDiffOn ℝ ∞ f D) (v : X) :
    ContDiffOn ℝ ∞ (directional v f) D :=
  (hf.fderiv_of_isOpen hD (by simp)).clm_apply contDiffOn_const

open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem TVTechnicalDerivatives.smooth_repeat_directional {D : Set X} (hD : IsOpen D) {f : X → E}
    (hf : ContDiffOn ℝ ∞ f D) (v : X) (j : ℕ) :
    ContDiffOn ℝ ∞ (repeatDirectional v j f) D := by
  induction j with
  | zero => exact hf
  | succ j ih => exact smooth_directional hD ih v

open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem TVTechnicalDerivatives.differentiable_iterate_on {D : Set X} (hD : IsOpen D)
    {f : X → E} (hf : ContDiffOn ℝ ∞ f D) (j : ℕ) {x : X} (hx : x ∈ D) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
  ((hf.contDiffAt (hD.mem_nhds hx)).iteratedFDeriv_right (m:=1) (by simp)).differentiableAt (by simp)

open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem TVTechnicalDerivatives.constAxisIterated55 {D : Set X} (hD : IsOpen D) {f : X → E}
    (hf : ContDiffOn ℝ ∞ f D) (v : X) (j : ℕ) :
    EqOn (fun x => iteratedFDeriv ℝ j f x (fun _ => v)) (repeatDirectional v j f) D := by
  induction j with
  | zero =>
    intro x _
    exact iteratedFDeriv_zero_apply _
  | succ j ih =>
    intro x hx
    calc
      _ = fderiv ℝ (fun y => iteratedFDeriv ℝ j f y (fun _ => v)) x v :=
        (differentiable_iterate_on hD hf j hx).iteratedFDeriv_succ_apply_left'
      _ = _ := by
        change _ = fderiv ℝ (repeatDirectional v j f) x v
        rw [(ih.eventuallyEq_of_mem (hD.mem_nhds hx)).fderiv_eq]

open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem TVTechnicalDerivatives.twoAxisIterated55 {D : Set X} (hD : IsOpen D) {f : X → E}
    (hf : ContDiffOn ℝ ∞ f D) (v w : X) (a b : ℕ) :
    EqOn (fun x => iteratedFDeriv ℝ (a+b) f x (fun j => if j.val < a then v else w))
      (repeatDirectional v a (repeatDirectional w b f)) D := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    simpa only [repeatDirectional,Nat.not_lt_zero,ite_false] using constAxisIterated55 hD hf w b
  | succ a ih =>
    intro x hx
    change iteratedFDeriv ℝ (a+1+b) f x (fun j => if j.val < a+1 then v else w) = _
    rw [show a+1+b=a+b+1 by omega]
    rw [(differentiable_iterate_on hD hf (a+b) hx).iteratedFDeriv_succ_apply_left']
    have htail : Fin.tail (fun j : Fin (a+b+1) => if j.val < a+1 then v else w) =
        (fun j : Fin (a+b) => if j.val < a then v else w) := by
      funext j
      simp only [Fin.tail,Fin.val_succ,Nat.add_lt_add_iff_right]
    simp only [htail,Fin.val_zero,Nat.zero_lt_succ,ite_true,repeatDirectional,directional]
    rw [(ih.eventuallyEq_of_mem (hD.mem_nhds hx)).fderiv_eq]

open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem TVTechnicalDerivatives.repeat_directional_congr {D : Set X} (hD : IsOpen D)
    {f g : X → E} (h : EqOn f g D) (v : X) (j : ℕ) :
    EqOn (repeatDirectional v j f) (repeatDirectional v j g) D := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro x hx
    exact congrArg (fun F : X →L[ℝ] E => F v) (ih.eventuallyEq_of_mem (hD.mem_nhds hx)).fderiv_eq

open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem TVTechnicalDerivatives.repeat_directional_add {D : Set X} (hD : IsOpen D)
    {f g : X → E} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D) (v : X) (j : ℕ) :
    EqOn (repeatDirectional v j (fun x => f x + g x))
      (fun x => repeatDirectional v j f x + repeatDirectional v j g x) D := by
  induction j with
  | zero => intro x _; rfl
  | succ j ih =>
    intro x hx
    have hf' := ((smooth_repeat_directional hD hf v j).contDiffAt (hD.mem_nhds hx)).differentiableAt
      (by simp)
    have hg' := ((smooth_repeat_directional hD hg v j).contDiffAt (hD.mem_nhds hx)).differentiableAt
      (by simp)
    change directional v _ x = directional v _ x + directional v _ x
    unfold directional
    rw [(ih.eventuallyEq_of_mem (hD.mem_nhds hx)).fderiv_eq, fderiv_fun_add hf' hg']
    rfl

open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem TVTechnicalDerivatives.repeat_directional_zero (v : X) (j : ℕ) :
    repeatDirectional v j (fun _ : X => (0:E)) = fun _ => 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change directional v (repeatDirectional v j fun _ => 0) = _
    rw [ih]
    funext x
    simp [directional]

open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem TVTechnicalDerivatives.repeat_directional_nsmul {D : Set X} (hD : IsOpen D)
    {f : X → E} (hf : ContDiffOn ℝ ∞ f D) (v : X) (j a : ℕ) :
    EqOn (repeatDirectional v j (fun x => a • f x))
      (fun x => a • repeatDirectional v j f x) D := by
  induction a with
  | zero => simp only [zero_nsmul,repeat_directional_zero]; exact Set.eqOn_refl _ _
  | succ a ia =>
    intro x hx
    have hs : (fun x => (a+1) • f x) = (fun x => a • f x+f x) := by
      funext t
      simp only [succ_nsmul]
    have ha : ContDiffOn ℝ ∞ (fun x => a • f x) D := by
      simpa only [Nat.cast_smul_eq_nsmul] using hf.const_smul (a:ℝ)
    rw [hs,repeat_directional_add hD ha hf v j hx]
    dsimp only
    rw [ia hx,succ_nsmul]

open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem TVTechnicalDerivatives.repeat_directional_sum {ι : Type} {D : Set X} (hD : IsOpen D)
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) D) (v : X) (j : ℕ) :
    EqOn (repeatDirectional v j (fun x => ∑ i ∈ s, f i x))
      (fun x => ∑ i ∈ s, repeatDirectional v j (f i) x) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,repeat_directional_zero]; exact Set.eqOn_refl _ _
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) D := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    intro x hx
    simp only [Finset.sum_insert ha]
    rw [repeat_directional_add hD (hf _ (Finset.mem_insert_self _ _)) (ContDiffOn.sum hs) v j hx]
    dsimp only
    rw [ih hs hx]


open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] in
theorem TVTechnicalDerivatives.directionalLeibniz55 {D : Set X} (hD : IsOpen D)
    {f g : X → A} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D) (v : X) (j : ℕ)
    {x : X} (hx : x ∈ D) :
    repeatDirectional v j (fun y => f y * g y) x =
      ∑ i ∈ Finset.range (j+1), j.choose i •
        (repeatDirectional v i f x * repeatDirectional v (j-i) g x) := by
  induction j generalizing f g with
  | zero => simp [repeatDirectional]
  | succ j ih =>
    have hp : EqOn (directional v (fun y => f y * g y))
        (fun y => f y * directional v g y + directional v f y * g y) D := by
      intro y hy
      have h₁ := ((hf.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp))
      have h₂ := ((hg.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp))
      unfold directional
      rw [fderiv_fun_mul' h₁ h₂]
      rfl
    rw [repeatDirectional_succ_inner]
    rw [repeat_directional_congr hD hp v j hx]
    rw [repeat_directional_add hD (hf.mul (smooth_directional hD hg v))
      ((smooth_directional hD hf v).mul hg) v j hx]
    dsimp only
    rw [ih hf (smooth_directional hD hg v), ih (smooth_directional hD hf v) hg]
    simp_rw [← repeatDirectional_succ_inner]
    rw [Finset.sum_choose_succ_nsmul (fun a b =>
      repeatDirectional v a f x * repeatDirectional v b g x) j]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.succ_sub hle]


open TVTechnicalDerivatives in
open Set Filter in
open scoped Topology ContDiff in
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] in
theorem TVTechnicalDerivatives.twoAxisLeibniz55 {D : Set X} (hD : IsOpen D)
    {f g : X → A} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    (v w : X) (a b : ℕ) {x : X} (hx : x ∈ D) :
    repeatDirectional v a (repeatDirectional w b (fun y => f y * g y)) x =
      ∑ q ∈ Finset.range (a+1), ∑ r ∈ Finset.range (b+1),
        (a.choose q * b.choose r) •
          (repeatDirectional v q (repeatDirectional w r f) x *
            repeatDirectional v (a-q) (repeatDirectional w (b-r) g) x) := by
  let term := fun r y => b.choose r •
    (repeatDirectional w r f y * repeatDirectional w (b-r) g y)
  have hterm (r : ℕ) : ContDiffOn ℝ ∞ (term r) D := by
    change ContDiffOn ℝ ∞ (fun y => b.choose r •
      (repeatDirectional w r f y * repeatDirectional w (b-r) g y)) D
    simpa only [Nat.cast_smul_eq_nsmul] using ((smooth_repeat_directional hD hf w r).mul
      (smooth_repeat_directional hD hg w (b-r))).const_smul (b.choose r : ℝ)
  rw [repeat_directional_congr hD
    (show EqOn (repeatDirectional w b (fun y => f y * g y))
      (fun y => ∑ r ∈ Finset.range (b+1), term r y) D
      from fun _ hy => directionalLeibniz55 hD hf hg w b hy) v a hx]
  rw [repeat_directional_sum hD _ term (fun r _ => hterm r) v a hx]
  dsimp only
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  change repeatDirectional v a (fun y => b.choose r •
      (repeatDirectional w r f y * repeatDirectional w (b-r) g y)) x = _
  rw [repeat_directional_nsmul hD ((smooth_repeat_directional hD hf w r).mul
    (smooth_repeat_directional hD hg w (b-r))) v a _ hx]
  dsimp only
  rw [directionalLeibniz55 hD (smooth_repeat_directional hD hf w r)
    (smooth_repeat_directional hD hg w (b-r)) v a hx, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [smul_smul, Nat.mul_comm (b.choose r)]





open TVTechnicalDerivatives in
theorem TVTechnicalDerivatives.sum_mixed_star_index {E : Type} [AddCommMonoid E] (a b : ℕ)
    (T : ℕ → ℕ → E) :
    (∑ m ∈ Finset.range (a+b+1), ∑ r ∈ Finset.Icc (a+m-(a+b)) (min a m), T r (m-r)) =
      ∑ r ∈ Finset.range (a+1), ∑ s ∈ Finset.range (b+1), T r s := by
  rw [Finset.sum_sigma' (Finset.range (a+b+1))
    (fun m => Finset.Icc (a+m-(a+b)) (min a m)) (fun m r => T r (m-r)),
    ← Finset.sum_product' (Finset.range (a+1)) (Finset.range (b+1)) T]
  refine Finset.sum_bij (fun mr _ => (mr.2,mr.1-mr.2)) ?_ ?_ ?_ ?_
  · intro ⟨m,r⟩ hmr
    rcases Finset.mem_sigma.mp hmr with ⟨hm,hr⟩
    rcases Finset.mem_Icc.mp hr with ⟨hmin,hmax⟩
    have ha := (le_min_iff.mp hmax).1
    have hb := (le_min_iff.mp hmax).2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · intro ⟨m,r⟩ hmr ⟨m',r'⟩ hmr' h
    have hr := (le_min_iff.mp (Finset.mem_Icc.mp (Finset.mem_sigma.mp hmr).2).2).2
    have hr' := (le_min_iff.mp (Finset.mem_Icc.mp (Finset.mem_sigma.mp hmr').2).2).2
    simp only [Prod.mk.injEq] at h
    dsimp only at hr hr' h
    have hh : m=m' := by omega
    cases hh
    cases h.1
    rfl
  · intro ⟨r,s⟩ h
    rcases Finset.mem_product.mp h with ⟨hr,hs⟩
    have h₁ := Finset.mem_range.mp hr
    have h₂ := Finset.mem_range.mp hs
    refine ⟨⟨r+s,r⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨by dsimp only; omega,
        le_min (by dsimp only; omega) (by dsimp only; omega)⟩
    · simp
  · intro _ _
    rfl




open TVTechnicalDerivatives in
open Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff in
theorem TVTechnicalDerivatives.mixed_eq_twoAxis55 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set Z} (hD : IsOpen D) {f : Z → E} (hf : ContDiffOn ℝ ∞ f D)
    {z : Z} (hz : z ∈ D) {k l : ℕ} (hl : l ≤ k) :
    mixed f z k l = repeatDirectional (1,0) l (repeatDirectional (0,1) (k-l) f) z := by
  have hk : l+(k-l)=k := Nat.add_sub_of_le hl
  have hh := twoAxisIterated55 hD hf ((1,0):Z) ((0,1):Z) l (k-l) hz
  rw [hk] at hh
  exact hh

open TVTechnicalDerivatives in
open Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff in
theorem TVTechnicalDerivatives.mixedLeibniz55 {n : ℕ} {D : Set Z} (hD : IsOpen D)
    {f g : Z → Square n} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    {z : Z} (hz : z ∈ D) {k l : ℕ} (hl : l ≤ k) :
    mixed (fun y => f y * g y) z k l =
      ∑ m ∈ Finset.range (k+1), starMatrix f g z k m l := by
  rw [mixed_eq_twoAxis55 hD (hf.mul hg) hz hl]
  rw [twoAxisLeibniz55 hD hf hg _ _ l (k-l) hz]
  unfold starMatrix
  let T (r s : ℕ) := (l.choose r * (k-l).choose s) •
    (repeatDirectional (1,0) r (repeatDirectional (0,1) s f) z *
      repeatDirectional (1,0) (l-r) (repeatDirectional (0,1) ((k-l)-s) g) z)
  change (∑ r ∈ Finset.range (l+1), ∑ s ∈ Finset.range (k-l+1), T r s) = _
  rw [← sum_mixed_star_index l (k-l) T,Nat.add_sub_of_le hl]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hmin,hmax⟩ := Finset.mem_Icc.mp hr
  have hrl := (le_min_iff.mp hmax).1
  have hrm := (le_min_iff.mp hmax).2
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h₁ : l-r ≤ k-m := by omega
  rw [mixed_eq_twoAxis55 hD hf hz hrm,mixed_eq_twoAxis55 hD hg hz h₁]
  have h₂ : k-l-(m-r)=k-m-(l-r) := by omega
  simp only [T,h₂,Nat.cast_smul_eq_nsmul]

open TVTechnicalDerivatives in
open Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff in
theorem TVTechnicalDerivatives.starMatrix_zero55 {n : ℕ} (f g : Z → Square n) (z : Z) {k l : ℕ} (hl : l ≤ k) :
    starMatrix f g z k 0 l = f z * mixed g z k l := by
  simp [starMatrix, Nat.sub_eq_zero_of_le hl, mixed, iteratedFDeriv_zero_apply]

open TVTechnicalDerivatives in
open Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff in
theorem TVTechnicalDerivatives.starMatrix_top55 {n : ℕ} (f g : Z → Square n) (z : Z) {k l : ℕ} (hl : l ≤ k) :
    starMatrix f g z k k l = mixed f z k l * g z := by
  simp only [starMatrix,Nat.add_sub_cancel,min_eq_left hl,Finset.Icc_self,Finset.sum_singleton,
    Nat.choose_self,Nat.sub_self,Nat.choose_zero_right,Nat.mul_one,Nat.cast_one,one_smul]
  exact congrArg (fun B : Square n => mixed f z k l * B) (iteratedFDeriv_zero_apply _)

open TVTechnicalDerivatives in
open Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff in
theorem TVTechnicalDerivatives.mixedLeibnizMiddle55 {n : ℕ} {D : Set Z} (hD : IsOpen D)
    {f g : Z → Square n} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    {z : Z} (hz : z ∈ D) {k l : ℕ} (hk : 1 ≤ k) (hl : l ≤ k) :
    mixed (fun y => f y * g y) z k l =
      f z * mixed g z k l + mixed f z k l * g z +
        ∑ m ∈ Finset.Ico 1 k, starMatrix f g z k m l := by
  rw [mixedLeibniz55 hD hf hg hz hl,Finset.sum_range_succ,starMatrix_top55 _ _ _ hl]
  have hRange : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hRange,Finset.sum_insert (by simp),starMatrix_zero55 _ _ _ hl]
  ac_rfl




open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
structure TVTechnicalDerivatives.SpectralPointRelations55 {n : ℕ} (P B R : Square n) : Prop where
  idempotent : P * P = P
  rankTrace : P.trace = 1
  leftKernel : B * P = 0
  rightKernel : P * B = 0
  leftInverse : R * B = 1 - P
  rightInverse : B * R = 1 - P
  leftOrthogonal : R * P = 0
  rightOrthogonal : P * R = 0

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVTechnicalDerivatives.spectralPointRelations55 {n : ℕ} (D : Set Z) (A U : Z → Square n)
    (lam : Z → Fin n → ℝ) (i : Fin n) (h : chartOn A U lam D i) {z : Z} (hz : z ∈ D) :
    SpectralPointRelations55 (projection (U z) (fun j => j=i))
      (A z - identityLift (fun w => lam w i) z) (R lam U i z) := by
  obtain ⟨_,hsep,hUₗ,hUᵣ,hA⟩ := h z hz
  let p : Fin n → ℂ := fun j => if j=i then 1 else 0
  let b : Fin n → ℂ := fun j => (lam z j : ℂ) - lam z i
  let r : Fin n → ℂ := fun j => if j=i then 0 else (b j)⁻¹
  let C : (Fin n → ℂ) → Square n := fun a => U z * diagonal a * (U z)ᴴ
  have hCmul (x y : Fin n → ℂ) : C x * C y = C (fun j => x j * y j) := by
    simp only [C, mul_assoc]
    rw [← mul_assoc (U z)ᴴ (U z),hUₗ,one_mul,← mul_assoc (diagonal x),diagonal_mul_diagonal]
  have hCsub (x y : Fin n → ℂ) : C x - C y = C (fun j => x j - y j) := by
    change _ = U z * diagonal (fun j => x j - y j) * (U z)ᴴ
    rw [← Matrix.diagonal_sub]
    simp only [C,mul_sub,sub_mul]
  have hCzero : C (fun _ => 0) = 0 := by simp [C]
  have hCone : C (fun _ => 1) = 1 := by simp [C,hUᵣ]
  have hCscalar (a : ℂ) : C (fun _ => a) = a • (1 : Square n) := by
    have hdiag : diagonal (fun _ : Fin n => a) = a • (1 : Square n) := by
      ext j k
      by_cases hjk : j = k <;> simp [Matrix.one_apply,hjk]
    simp only [C,hdiag,Matrix.mul_smul,Matrix.smul_mul,mul_one,hUᵣ]
  have hb : A z - identityLift (fun w => lam w i) z = C b := by
    change A z - (lam z i : ℂ) • (1 : Square n) = _
    rw [← hCscalar, ← hCsub]
    exact congrArg (fun X : Square n => X - C (fun _ => (lam z i : ℂ))) hA
  have hp : projection (U z) (fun j => j=i) = C p := rfl
  have hr : R lam U i z = C r := rfl
  rw [hp,hb,hr]
  constructor
  · rw [hCmul]
    congr 1
    funext j
    by_cases hj : j=i <;> simp [p,hj]
  · calc
      (C p).trace = (diagonal p).trace := by
        dsimp only [C]
        rw [Matrix.trace_mul_cycle,hUₗ,one_mul]
      _ = 1 := by simp [Matrix.trace,p]
  · rw [hCmul,← hCzero]
    congr 1
    funext j
    by_cases hj : j=i <;> simp [p,b,hj]
  · rw [hCmul,← hCzero]
    congr 1
    funext j
    by_cases hj : j=i <;> simp [p,b,hj]
  · rw [hCmul,← hCone,hCsub]
    congr 1
    funext j
    by_cases hj : j=i
    · simp [r,p,hj]
    · have hNZ : b j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hsep j hj)
      simp [r,p,hj,hNZ]
  · rw [hCmul,← hCone,hCsub]
    congr 1
    funext j
    by_cases hj : j=i
    · simp [r,p,hj]
    · have hNZ : b j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hsep j hj)
      simp [r,p,hj,hNZ]
  · rw [hCmul,← hCzero]
    congr 1
    funext j
    by_cases hj : j=i <;> simp [r,p,hj]
  · rw [hCmul,← hCzero]
    congr 1
    funext j
    by_cases hj : j=i <;> simp [r,p,hj]

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVTechnicalDerivatives.chartMatchesHermitianSpectrumOfDiagonalization55 {n : ℕ}
    (A U : Z → Square n) (lam : Z → Fin n → ℝ) {z : Z}
    (hMono : Monotone (lam z)) (hUₗ : (U z)ᴴ * U z = 1)
    (hA : A z = U z * diagonal (fun j => (lam z j : ℂ)) * (U z)ᴴ) :
    (realHermitianPart (A z)).val = A z ∧
      ∀ j, TVRandomMatrices.eigenvalue (realHermitianPart (A z)) j = lam z j := by
  classical
  let d := diagonal (fun j => (lam z j : ℂ))
  have hD₀ : dᴴ=d := by
    dsimp [d]
    rw [Matrix.diagonal_conjTranspose]
    simp
  have hAH : (A z)ᴴ = A z := by
    rw [hA]
    change (U z * d * (U z)ᴴ)ᴴ = U z * d * (U z)ᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,hD₀,mul_assoc]
  let G : HMatrix n := ⟨A z,hAH⟩
  have hPart : realHermitianPart (A z) = G := realPart_of_hermitian G
  refine ⟨congrArg Subtype.val hPart,?_⟩
  have hχ : (A z).charpoly = d.charpoly := by
    rw [hA]
    change (U z * d * (U z)ᴴ).charpoly = _
    rw [Matrix.charpoly_mul_comm,← mul_assoc,hUₗ,one_mul]
  have hRoots : Multiset.map Complex.re (A z).charpoly.roots =
      List.ofFn (lam z) := by
    rw [hχ]
    unfold d
    rw [Matrix.charpoly_diagonal,Polynomial.roots_prod]
    · simp_rw [Polynomial.roots_X_sub_C]
      simp [Fin.univ_val_map,Function.comp_def]
    · exact Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.X_sub_C_ne_zero _)
  have hRoots₀ : Multiset.map Complex.re (A z).charpoly.roots =
      List.ofFn (fun j => TVRandomMatrices.eigenvalue G j) := by
    rw [show A z = G.val from rfl, G.property.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    change Multiset.map (fun j => (Complex.ofReal (G.property.eigenvalues j)).re) _ = _
    simp only [Complex.ofReal_re]
    have hperm := Finset.map_univ_equiv (orderedIndexEquiv n)
    have hvals : Multiset.map (TVRandomMatrices.eigenvalue G) (Finset.univ : Finset (Fin n)).val =
        Multiset.map G.property.eigenvalues (Finset.univ : Finset (Fin n)).val := by
      conv_lhs =>
        arg 1
        ext j
        rw [← eigenvalue_equiv_order G j]
      change Multiset.map (G.property.eigenvalues ∘ (orderedIndexEquiv n)) _ = _
      rw [← Multiset.map_map]
      congr 1
      exact congrArg Finset.val hperm
    rw [← hvals,Fin.univ_val_map]
  have hMono₀ : Monotone (TVRandomMatrices.eigenvalue G) := by
    intro j k hjk
    exact G.property.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hjk)
  have hEqList : List.ofFn (TVRandomMatrices.eigenvalue G) = List.ofFn (lam z) := by
    have hPerm : List.Perm (List.ofFn (TVRandomMatrices.eigenvalue G)) (List.ofFn (lam z)) :=
      Multiset.coe_eq_coe.mp (hRoots₀.symm.trans hRoots)
    exact hPerm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => le_antisymm)
      (List.pairwise_ofFn.mpr (fun j k hjk => hMono₀ hjk.le))
      (List.pairwise_ofFn.mpr (fun j k hjk => hMono hjk.le))
  rw [hPart]
  exact congrFun (List.ofFn_inj.mp hEqList)

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVTechnicalDerivatives.chartMatchesHermitianSpectrum55 {n : ℕ} (D : Set Z)
    (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n)
    (h : chartOn A U lam D i) {z : Z} (hz : z ∈ D) :
    (realHermitianPart (A z)).val = A z ∧
      ∀ j, TVRandomMatrices.eigenvalue (realHermitianPart (A z)) j = lam z j := by
  obtain ⟨hMono,_,hUₗ,_,hA⟩ := h z hz
  exact chartMatchesHermitianSpectrumOfDiagonalization55 A U lam hMono hUₗ hA

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVTechnicalDerivatives.spectralChartCanonical55 {n : ℕ} (D : Set Z)
    (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n)
    (h : chartOn A U lam D i) {z : Z} (hz : z ∈ D) :
    let G := realHermitianPart (A z)
    G.val = A z ∧ TVTechnicalCounting.simpleAt G i ∧
      TVRandomMatrices.eigenvalue G i = lam z i ∧
      eigProjector G i = projection (U z) (fun j => j=i) ∧ eigReduced G i = R lam U i z := by
  dsimp only
  obtain ⟨hPart,hLam⟩ := chartMatchesHermitianSpectrum55 D A U lam i h hz
  let G := realHermitianPart (A z)
  have hs : TVTechnicalCounting.simpleAt G i := by
    intro j hj
    change TVRandomMatrices.eigenvalue (realHermitianPart (A z)) j ≠
      TVRandomMatrices.eigenvalue (realHermitianPart (A z)) i
    rw [hLam,hLam]
    exact (h z hz).2.1 j hj
  let P := projection (U z) (fun j => j=i)
  let r := R lam U i z
  let P₀ := eigProjector G i
  let r₀ := eigReduced G i
  let B := A z - identityLift (fun w => lam w i) z
  have hB₀ : shiftedEigenMatrix G i = B := by
    change G.val - (TVRandomMatrices.eigenvalue G i : ℂ) • 1 = _
    rw [hLam,hPart]
    rfl
  obtain ⟨_,_,_,hPB₀,hBR₀,hRB₀,hPR₀,_⟩ := simpleSpectrumProjectionIdentities G i hs
  change P₀ * shiftedEigenMatrix G i = 0 at hPB₀
  change shiftedEigenMatrix G i * r₀ = 1 - P₀ at hBR₀
  change r₀ * shiftedEigenMatrix G i = 1 - P₀ at hRB₀
  change P₀ * r₀ = 0 at hPR₀
  rw [hB₀] at hPB₀ hBR₀ hRB₀
  have hr : SpectralPointRelations55 P B r := spectralPointRelations55 D A U lam i h hz
  have hPP : P₀=P := by
    calc
      _ = P₀*(1-B*r) := by rw [Matrix.mul_sub,mul_one,← mul_assoc,hPB₀,zero_mul,sub_zero]
      _ = P₀*P := by rw [hr.rightInverse]; noncomm_ring
      _ = (1-r₀*B)*P := by rw [hRB₀]; noncomm_ring
      _ = P := by rw [Matrix.sub_mul,one_mul,mul_assoc,hr.leftKernel,mul_zero,sub_zero]
  have hRR : r₀=r := by
    calc
      _ = (1-P₀)*r₀ := by rw [Matrix.sub_mul,one_mul,hPR₀,sub_zero]
      _ = (r*B)*r₀ := by rw [hr.leftInverse,hPP]
      _ = r*(1-P₀) := by rw [mul_assoc,hBR₀]
      _ = r := by rw [hPP,Matrix.mul_sub,mul_one,hr.leftOrthogonal,sub_zero]
  exact ⟨hPart,hs,hLam i,hPP,hRR⟩

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound TVRandomMatrices in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVTechnicalDerivatives.spectralChartSmooth55 {n : ℕ} (D : Set Z)
    (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n)
    (hD : IsOpen D) (hSmooth : ContDiffOn ℝ ∞ A D) (h : chartOn A U lam D i) :
    ContDiffOn ℝ ∞ (fun z => lam z i) D ∧
    ContDiffOn ℝ ∞ (fun z => projection (U z) (fun j => j=i)) D ∧
    ContDiffOn ℝ ∞ (R lam U i) D := by
  have hEq := fun z hz => spectralChartCanonical55 D A U lam i h (z:=z) hz
  have hAt (z : Z) (hz : z ∈ D) :
      ContDiffAt ℝ ∞ (fun w => lam w i) z ∧
      ContDiffAt ℝ ∞ (fun w => projection (U w) (fun j => j=i)) z ∧
      ContDiffAt ℝ ∞ (R lam U i) z := by
    obtain ⟨hPart,hs,_,_,_⟩ := hEq z hz
    have hAd := hSmooth.contDiffAt (hD.mem_nhds hz)
    have hf := provePrintedLemma54 (realHermitianPart (A z)) i hs
    rw [hPart] at hf
    obtain ⟨hEigen,hP,hR,_⟩ := hf
    refine ⟨(hEigen.comp z hAd).congr_of_eventuallyEq ?_,(hP.comp z hAd).congr_of_eventuallyEq ?_,
      (hR.comp z hAd).congr_of_eventuallyEq ?_⟩
    · filter_upwards [hD.mem_nhds hz] with w hw
      exact (hEq w hw).2.2.1.symm
    · filter_upwards [hD.mem_nhds hz] with w hw
      exact (hEq w hw).2.2.2.1.symm
    · filter_upwards [hD.mem_nhds hz] with w hw
      exact (hEq w hw).2.2.2.2.symm
  exact ⟨fun z hz => (hAt z hz).1.contDiffWithinAt,
    fun z hz => (hAt z hz).2.1.contDiffWithinAt,
    fun z hz => (hAt z hz).2.2.contDiffWithinAt⟩




open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
noncomputable def TVTechnicalDerivatives.identityLiftCLM (n : ℕ) : ℝ →L[ℝ] Square n :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight 1

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
theorem TVTechnicalDerivatives.identityLift_eq_clm {n : ℕ} (f : Z → ℝ) :
    (identityLift f : Z → Square n) = identityLiftCLM n ∘ f := by
  rfl

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
theorem TVTechnicalDerivatives.mixed_identityLift55 {n : ℕ} {f : Z → ℝ} {z : Z}
    (hf : ContDiffAt ℝ ∞ f z) (k l : ℕ) :
    mixed (identityLift f : Z → Square n) z k l =
      ((mixed f z k l : ℝ) : ℂ) • (1 : Square n) := by
  unfold mixed
  rw [identityLift_eq_clm,(identityLiftCLM n).iteratedFDeriv_comp_left hf (by simp)]
  rfl

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
theorem TVTechnicalDerivatives.mixed_eqOn55 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set Z} (hD : IsOpen D) {f g : Z → E} (h : Set.EqOn f g D)
    {z : Z} (hz : z ∈ D) (k l : ℕ) : mixed f z k l = mixed g z k l := by
  unfold mixed
  rw [((h.eventuallyEq_of_mem (hD.mem_nhds hz)).iteratedFDeriv ℝ k).eq_of_nhds]

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
theorem TVTechnicalDerivatives.mixed_sub55 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Z → E} {z : Z} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (k l : ℕ) :
    mixed (fun y => f y - g y) z k l = mixed f z k l - mixed g z k l := by
  unfold mixed
  rw [fun_iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hg.of_le (by simp))]
  rfl

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
theorem TVTechnicalDerivatives.mixed_const55 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : Z} {k : ℕ} (hk : 1 ≤ k) (l : ℕ) (a : E) : mixed (fun _ : Z => a) z k l = 0 := by
  unfold mixed
  rw [iteratedFDeriv_const_of_ne (show k ≠ 0 by omega)]
  rfl

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
noncomputable def TVTechnicalDerivatives.starMiddle55 {n : ℕ} (f g : Z → Square n) (z : Z) (k l : ℕ) : Square n :=
  ∑ m ∈ Finset.Ico 1 k, starMatrix f g z k m l

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
noncomputable def TVTechnicalDerivatives.starLower55 {n : ℕ} (f g : Z → Square n) (z : Z) (k l : ℕ) : Square n :=
  ∑ m ∈ Finset.range k, starMatrix f g z k m l

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
theorem TVTechnicalDerivatives.spectralChartJetRelations55 {n : ℕ} (D : Set Z) (A U : Z → Square n)
    (lam : Z → Fin n → ℝ) (i : Fin n) (hD : IsOpen D)
    (hSmooth : ContDiffOn ℝ ∞ A D) (hChart : chartOn A U lam D i)
    {z : Z} (hz : z ∈ D) {k l : ℕ} (hk : 1 ≤ k) (hl : l ≤ k) :
    let f := fun w => lam w i
    let P := fun w => projection (U w) (fun j => j=i)
    let Ri := R lam U i
    let B := fun w => A w - identityLift f w
    SpectralJetRelations55 (P z) (B z) (Ri z) (mixed A z k l) (mixed P z k l) (mixed Ri z k l)
      (starMiddle55 B P z k l) (starMiddle55 P B z k l) (starMiddle55 P P z k l)
      (starLower55 Ri B z k l) (starLower55 Ri P z k l) ((mixed f z k l : ℝ) : ℂ) := by
  let f := fun w => lam w i
  let P := fun w => projection (U w) (fun j => j=i)
  let Ri := R lam U i
  let F := (identityLift f : Z → Square n)
  let B := fun w => A w - F w
  obtain ⟨hf,hP,hR⟩ := spectralChartSmooth55 D A U lam i hD hSmooth hChart
  have hF : ContDiffOn ℝ ∞ F D := by
    change ContDiffOn ℝ ∞ (identityLift f : Z → Square n) D
    rw [identityLift_eq_clm]
    exact (identityLiftCLM n).contDiff.comp_contDiffOn hf
  have hB : ContDiffOn ℝ ∞ B D := hSmooth.sub hF
  have hpoint (w : Z) (hw : w ∈ D) : SpectralPointRelations55 (P w) (B w) (Ri w) :=
    spectralPointRelations55 D A U lam i hChart hw
  have hbase := hpoint z hz
  have hDiffB : mixed B z k l = mixed A z k l - ((mixed f z k l : ℝ) : ℂ) • (1 : Square n) := by
    change mixed (fun w => A w - identityLift f w) z k l = _
    rw [mixed_sub55 (hSmooth.contDiffAt (hD.mem_nhds hz)) (hF.contDiffAt (hD.mem_nhds hz))]
    rw [mixed_identityLift55 (hf.contDiffAt (hD.mem_nhds hz))]
  have hBP : mixed (fun w => B w * P w) z k l = 0 := by
    rw [mixed_eqOn55 hD (show Set.EqOn _ (fun _ => (0:Square n)) D from
      fun w hw => (hpoint w hw).leftKernel) hz,mixed_const55 hk]
  have hPB : mixed (fun w => P w * B w) z k l = 0 := by
    rw [mixed_eqOn55 hD (show Set.EqOn _ (fun _ => (0:Square n)) D from
      fun w hw => (hpoint w hw).rightKernel) hz,mixed_const55 hk]
  have hPP : mixed (fun w => P w * P w) z k l = mixed P z k l :=
    mixed_eqOn55 hD (fun w hw => (hpoint w hw).idempotent) hz k l
  have hRB : mixed (fun w => Ri w * B w) z k l = -mixed P z k l := by
    rw [mixed_eqOn55 hD (show Set.EqOn _ (fun w => 1-P w) D from
      fun w hw => (hpoint w hw).leftInverse) hz]
    rw [mixed_sub55 contDiffAt_const (hP.contDiffAt (hD.mem_nhds hz)),mixed_const55 hk,zero_sub]
  have hRP : mixed (fun w => Ri w * P w) z k l = 0 := by
    rw [mixed_eqOn55 hD (show Set.EqOn _ (fun _ => (0:Square n)) D from
      fun w hw => (hpoint w hw).leftOrthogonal) hz,mixed_const55 hk]
  have hDiffBP : mixed B z k l * P z =
      mixed A z k l * P z - ((mixed f z k l : ℝ) : ℂ) • P z := by
    rw [hDiffB,Matrix.sub_mul,Matrix.smul_mul,one_mul]
  have hDiffPB : P z * mixed B z k l =
      P z * mixed A z k l - ((mixed f z k l : ℝ) : ℂ) • P z := by
    rw [hDiffB,Matrix.mul_sub,Matrix.mul_smul,mul_one]
  rw [mixedLeibnizMiddle55 hD hB hP hz hk hl,hDiffBP] at hBP
  rw [mixedLeibnizMiddle55 hD hP hB hz hk hl,hDiffPB] at hPB
  rw [mixedLeibnizMiddle55 hD hP hP hz hk hl] at hPP
  rw [mixedLeibniz55 hD hR hB hz hl,Finset.sum_range_succ,starMatrix_top55 _ _ _ hl] at hRB
  rw [mixedLeibniz55 hD hR hP hz hl,Finset.sum_range_succ,starMatrix_top55 _ _ _ hl] at hRP
  refine ⟨hbase.idempotent,hbase.rankTrace,hbase.leftKernel,hbase.rightKernel,
    hbase.leftInverse,hbase.rightInverse,hbase.leftOrthogonal,hbase.rightOrthogonal,?_,?_,?_,?_,?_⟩
  · change _ + _ + (∑ m ∈ Finset.Ico 1 k, starMatrix B P z k m l) = _
    linear_combination (norm := abel) hBP
  · change _ + _ + (∑ m ∈ Finset.Ico 1 k, starMatrix P B z k m l) = _
    linear_combination (norm := abel) hPB
  · change (mixed P z k l * P z + P z * mixed P z k l) +
        (∑ m ∈ Finset.Ico 1 k, starMatrix P P z k m l) = mixed P z k l
    rw [add_comm (mixed P z k l * P z) (P z * mixed P z k l)]
    exact hPP
  · simpa only [starLower55,add_comm] using hRB
  · simpa only [starLower55,add_comm] using hRP

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
theorem TVTechnicalDerivatives.starMatrix_sub_left55 {n : ℕ} {f g h : Z → Square n} {z : Z}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (k m l : ℕ) :
    starMatrix (fun w => f w - g w) h z k m l =
      starMatrix f h z k m l - starMatrix g h z k m l := by
  unfold starMatrix
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [mixed_sub55 hf hg,Matrix.sub_mul,smul_sub]

open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
theorem TVTechnicalDerivatives.sum_Ico_mirror55 {E : Type} [AddCommMonoid E] (k : ℕ) (F : ℕ → E) :
    (∑ m ∈ Finset.Ico 1 k, F m) = ∑ m ∈ Finset.Ico 1 k, F (k-m) := by
  refine Finset.sum_bij (fun j _ => k-j) ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨ha,hb⟩
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · intro j hj q hq hy
    have hj' := (Finset.mem_Ico.mp hj).2
    have hq' := (Finset.mem_Ico.mp hq).2
    omega
  · intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨ha,hb⟩
    exact ⟨k-j,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro j hj
    have hj' := (Finset.mem_Ico.mp hj).2
    exact congrArg F (by omega)


open TVTechnicalDerivatives in
open Filter Matrix TVBetterBound in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
theorem TVTechnicalDerivatives.provePrintedProposition55 : printedProposition55 := by
  intro n D A U lam i hD hSmooth hChart z hz k l hk hl
  let f := fun w => lam w i
  let P := fun w => projection (U w) (fun j => j=i)
  let Ri := R lam U i
  let F := (identityLift f : Z → Square n)
  let B := fun w => A w - F w
  let dP := mixed P z k l
  let dR := mixed Ri z k l
  have hj : SpectralJetRelations55 (P z) (B z) (Ri z) (mixed A z k l) dP dR
      (starMiddle55 B P z k l) (starMiddle55 P B z k l) (starMiddle55 P P z k l)
      (starLower55 Ri B z k l) (starLower55 Ri P z k l) ((mixed f z k l : ℝ) : ℂ) :=
    spectralChartJetRelations55 D A U lam i hD hSmooth hChart hz hk hl
  obtain ⟨hEig,hProj,hRP,hRCo,hR⟩ := spectralJetRecurrences55 hj
  have hlt (G : ℕ → ℂ) :
      (∑ m ∈ Finset.Icc 1 k, G m) = (∑ m ∈ Finset.Ico 1 k, G m) + G k := by
    have ht : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
      ext j
      simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_Ico]
      omega
    rw [ht,Finset.sum_insert (by simp),add_comm]
  have hF : ContDiffAt ℝ ∞ F z := by
    have hf := (spectralChartSmooth55 D A U lam i hD hSmooth hChart).1.contDiffAt (hD.mem_nhds hz)
    change ContDiffAt ℝ ∞ (identityLift f : Z → Square n) z
    rw [identityLift_eq_clm]
    exact (identityLiftCLM n).contDiff.contDiffAt.comp z hf
  have hStar (m : ℕ) : starMatrix B P z k m l =
      starMatrix A P z k m l - starMatrix F P z k m l :=
    starMatrix_sub_left55 (hSmooth.contDiffAt (hD.mem_nhds hz)) hF k m l
  refine ⟨?_,?_,?_,?_,?_⟩
  · change ((mixed f z k l : ℝ) : ℂ) =
      (∑ m ∈ Finset.Icc 1 k, (starMatrix A P z k m l * P z).trace) -
        ∑ m ∈ Finset.Ico 1 k, (starMatrix F P z k m l * P z).trace
    convert hEig using 1
    rw [hlt,starMatrix_top55 _ _ _ hl,starMiddle55]
    simp only [hStar,Matrix.add_mul,Matrix.trace_add,Finset.sum_mul,Matrix.trace_sum,
      Matrix.sub_mul,Matrix.trace_sub,Finset.sum_sub_distrib,Matrix.mul_assoc,hj.idempotent]
    abel
  · change dP = -Ri z * mixed A z k l * P z - P z * mixed A z k l * Ri z -
      (∑ m ∈ Finset.Ico 1 k, (Ri z * starMatrix B P z k m l * P z +
        P z * starMatrix P B z k (k-m) l * Ri z)) +
      ∑ m ∈ Finset.Ico 1 k, starMatrix P P z k m l * (1-(2:ℂ) • P z)
    rw [hProj]
    simp only [starMiddle55,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
    rw [← sum_Ico_mirror55 k (fun m => P z * starMatrix P B z k m l * Ri z)]
    rw [show (2 : ℂ) • P z = (2 : ℕ) • P z from Nat.cast_smul_eq_nsmul ℂ 2 (P z)]
  · exact hRP
  · simpa only [starLower55,Finset.sum_mul] using hRCo
  · simpa only [starLower55,Finset.sum_mul] using hR




open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix in
open scoped Matrix.Norms.L2Operator in
theorem TVTechnicalDerivatives.norm_ordered_projection_le_one {n : ℕ} (A : HMatrix n) (i : Fin n) :
    ‖eigProjector A i‖ ≤ 1 := by
  classical
  let U := A.property.eigenvectorUnitary
  rw [projection_equiv_order]
  change ‖U.val * Matrix.diagonal _ * (star U).val‖ ≤ 1
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => by split <;> simp)

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix in
open scoped Matrix.Norms.L2Operator in
set_option maxHeartbeats 500000 in
theorem TVTechnicalDerivatives.crudeJetNormStep {n : ℕ} [Nonempty (Fin n)]
    {P B R A₁ P₁ R₁ BP₀ PB₀ PP₀ RB₀ RP₀ : Square n} {lambda₁ : ℂ} {r : ℝ}
    (hr : 0 < r) (hP : ‖P‖ ≤ 1) (hR : ‖R‖ ≤ 1/r)
    (hTrace : ∀ M : Square n, ‖(M * P).trace‖ ≤ ‖M‖)
    (hJet : SpectralJetRelations55 P B R
      A₁ P₁ R₁ BP₀ PB₀ PP₀ RB₀ RP₀ lambda₁) :
    ‖lambda₁‖ ≤ ‖A₁‖ + ‖BP₀‖ ∧
      ‖P₁‖ ≤ (2*‖A₁‖ + ‖BP₀‖ + ‖PB₀‖) / r + 3 * ‖PP₀‖ ∧
      ‖R₁‖ ≤ (‖P₁‖ + ‖RB₀‖) / r + ‖RP₀‖ := by
  have hAP (M : Square n) : ‖M*P‖ ≤ ‖M‖ := by
    exact (Matrix.l2_opNorm_mul M P).trans
      (by simpa using mul_le_mul_of_nonneg_left hP (norm_nonneg M))
  have hPA (M : Square n) : ‖P*M‖ ≤ ‖M‖ := by
    exact (Matrix.l2_opNorm_mul P M).trans
      (by simpa using mul_le_mul_of_nonneg_right hP (norm_nonneg M))
  have hAR (M : Square n) : ‖M*R‖ ≤ ‖M‖/r := by
    exact (Matrix.l2_opNorm_mul M R).trans
      (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hR (norm_nonneg M))
  have hRA (M : Square n) : ‖R*M‖ ≤ ‖M‖/r := by
    exact (Matrix.l2_opNorm_mul R M).trans
      (by simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right hR (norm_nonneg M))
  obtain ⟨hLambda,hProjector,_,_,hResolvent⟩ := spectralJetRecurrences55 hJet
  have hS : ‖(1:Square n)-2 • P‖ ≤ 3 := by
    have hh := norm_sub_le (1 : Square n) (2 • P)
    have hOne : ‖(1 : Square n)‖ = (1:ℝ) := CStarRing.norm_one
    rw [two_smul] at hh ⊢
    linarith only [hh, norm_add_le P P, hOne,hP]
  refine ⟨?_,?_,?_⟩
  · rw [hLambda]
    calc
      _ ≤ ‖A₁ * P + BP₀‖ := hTrace _
      _ ≤ ‖A₁ * P‖ + ‖BP₀‖ := norm_add_le _ _
      _ ≤ ‖A₁‖ + ‖BP₀‖ := add_le_add (hAP A₁) (le_refl ‖BP₀‖)
  · rw [hProjector]
    have h1 : ‖R * A₁ * P‖ ≤ ‖A₁‖/r := (hAP (R*A₁)).trans (hRA A₁)
    have h2 : ‖P * A₁ * R‖ ≤ ‖A₁‖/r := (hAR (P*A₁)).trans (div_le_div_of_nonneg_right (hPA A₁) hr.le)
    have h3 : ‖R * BP₀ * P‖ ≤ ‖BP₀‖/r := (hAP (R*BP₀)).trans (hRA BP₀)
    have h4 : ‖P * PB₀ * R‖ ≤ ‖PB₀‖/r := (hAR (P*PB₀)).trans (div_le_div_of_nonneg_right (hPA PB₀) hr.le)
    have h5 : ‖PP₀ * (1-2 • P)‖ ≤ 3*‖PP₀‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hS (norm_nonneg PP₀))
    change ‖-R*A₁*P-P*A₁*R-(R*BP₀*P+P*PB₀*R)+PP₀*(1-2 • P)‖ ≤ _
    have hNeg : ‖-R*A₁*P‖ = ‖R*A₁*P‖ := by simp [Matrix.neg_mul]
    have hTop := norm_add_le (-R*A₁*P-P*A₁*R-(R*BP₀*P+P*PB₀*R)) (PP₀*(1-2 • P))
    have hMid := norm_sub_le (-R*A₁*P-P*A₁*R) (R*BP₀*P+P*PB₀*R)
    have hLeft := norm_sub_le (-R*A₁*P) (P*A₁*R)
    have hRight := norm_add_le (R*BP₀*P) (P*PB₀*R)
    rw [hNeg] at hLeft
    simp only [add_div,mul_div_assoc,two_mul]
    linarith only [hTop,hMid,hLeft,hRight,h1,h2,h3,h4,h5]
  · rw [hResolvent]
    change ‖-P₁*R - RB₀*R - RP₀‖ ≤ _
    have hNeg : ‖-P₁*R‖ = ‖P₁*R‖ := by simp [Matrix.neg_mul]
    have hTop := norm_sub_le (-P₁*R - RB₀*R) RP₀
    have hMid := norm_sub_le (-P₁*R) (RB₀*R)
    rw [hNeg] at hMid
    rw [add_div]
    linarith only [hTop,hMid,hAR P₁,hAR RB₀]

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix in
open scoped Matrix.Norms.L2Operator in
theorem TVTechnicalDerivatives.starMatrix_norm_le {n : ℕ} (F G : Z → Square n) (z : Z)
    (k m l : ℕ) (hm : m ≤ k) (hl : l ≤ k) {a b s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hf : ∀ j ≤ m, ‖mixed F z m j‖ ≤ a*s^m)
    (hg : ∀ j ≤ k-m, ‖mixed G z (k-m) j‖ ≤ b*s^(k-m)) :
    ‖starMatrix F G z k m l‖ ≤ (((k+1 : ℕ) : ℝ) * (2:ℝ)^k) * (a*b*s^k) := by
  classical
  let T := Finset.Icc (l+m-k) (min l m)
  let I (j : ℕ) := ((l.choose j * (k-l).choose (m-j) : ℕ) : ℂ) •
    (mixed F z m j * mixed G z (k-m) (l-j))
  have hI (j : ℕ) (hj : j ∈ T) : ‖I j‖ ≤ (2:ℝ)^k*(a*b*s^k) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
    have hfm : j ≤ m := h₂.trans (min_le_right _ _)
    have hgm : l-j ≤ k-m := by omega
    have hC : ((l.choose j * (k-l).choose (m-j) : ℕ) : ℝ) ≤ (2:ℝ)^k := by
      have hc : l.choose j * (k-l).choose (m-j) ≤ 2^l*2^(k-l) :=
        Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)
      rw [← pow_add, Nat.add_sub_of_le hl] at hc
      exact_mod_cast hc
    change ‖((l.choose j * (k-l).choose (m-j) : ℕ) : ℂ) •
      (mixed F z m j * mixed G z (k-m) (l-j))‖ ≤ _
    rw [norm_smul,Complex.norm_natCast]
    calc
      _ ≤ (2:ℝ)^k * (‖mixed F z m j‖ * ‖mixed G z (k-m) (l-j)‖) :=
        mul_le_mul hC (Matrix.l2_opNorm_mul _ _) (norm_nonneg _) (by positivity)
      _ ≤ (2:ℝ)^k * ((a*s^m)*(b*s^(k-m))) := by
        gcongr
        · exact hf j hfm
        · exact hg _ hgm
      _ = _ := by rw [show (a*s^m)*(b*s^(k-m)) = a*b*(s^m*s^(k-m)) by ring,
          ← pow_add, Nat.add_sub_of_le hm]
  have hCard : T.card ≤ k+1 := by
    have hsub : T ⊆ Finset.range (k+1) := by
      intro j hj
      have he := (Finset.mem_Icc.mp hj).2.trans (min_le_right _ _)
      exact Finset.mem_range.mpr (by omega)
    simpa using Finset.card_le_card hsub
  change ‖∑ j ∈ T, I j‖ ≤ _
  calc
    _ ≤ ∑ j ∈ T, ‖I j‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ T, (2:ℝ)^k*(a*b*s^k) := Finset.sum_le_sum hI
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      calc
        _ ≤ ((k+1 : ℕ):ℝ) * ((2:ℝ)^k*(a*b*s^k)) := by
          have hc : (T.card : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast hCard
          exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix in
open scoped Matrix.Norms.L2Operator in
theorem TVTechnicalDerivatives.starMatrix_sum_norm_le {n : ℕ} (F G : Z → Square n) (z : Z)
    (k l : ℕ) (hl : l ≤ k) (M : Finset ℕ) (hM : M ⊆ Finset.range (k+1))
    {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hf : ∀ m ∈ M, ∀ j ≤ m, ‖mixed F z m j‖ ≤ a*s^m)
    (hg : ∀ m ∈ M, ∀ j ≤ k-m, ‖mixed G z (k-m) j‖ ≤ b*s^(k-m)) :
    ‖∑ m ∈ M, starMatrix F G z k m l‖ ≤
      (((k+1 : ℕ) : ℝ)^2 * (2:ℝ)^k) * (a*b*s^k) := by
  have hTerm (m : ℕ) (hm : m ∈ M) :=
    starMatrix_norm_le F G z k m l (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hM hm))) hl
      ha hb hs (hf m hm) (hg m hm)
  have hCard : (M.card : ℝ) ≤ ((k+1 : ℕ):ℝ) := by
    have h := Finset.card_le_card hM
    exact_mod_cast (show M.card ≤ k+1 by simpa using h)
  calc
    _ ≤ ∑ m ∈ M, ‖starMatrix F G z k m l‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ M, (((k+1 : ℕ):ℝ) * (2:ℝ)^k) * (a*b*s^k) := Finset.sum_le_sum hTerm
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ ((k+1 : ℕ):ℝ) * ((((k+1 : ℕ):ℝ) * (2:ℝ)^k) * (a*b*s^k)) :=
          mul_le_mul_of_nonneg_right hCard (by positivity)
        _ = _ := by ring

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix in
open scoped Matrix.Norms.L2Operator in
noncomputable def TVTechnicalDerivatives.affinePerturbationLinear {n : ℕ} (B C : Square n) :
    Z →L[ℝ] Square n :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight B).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((ContinuousLinearMap.id ℝ ℝ).smulRight C).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix in
open scoped Matrix.Norms.L2Operator in
theorem TVTechnicalDerivatives.mixed_affine_higher_zero {n : ℕ} (A B C : Square n) (z : Z) (m l : ℕ) (hm : 2 ≤ m) :
    mixed (perturbation A B C) z m l = 0 := by
  let L := affinePerturbationLinear B C
  have hEq : perturbation A B C = fun z => A + L z := by
    funext w
    change A + w.1 • B + w.2 • C = A + (w.1 • B + w.2 • C)
    exact add_assoc _ _ _
  have hD : fderiv ℝ (perturbation A B C) = fun _ => L := by
    funext w
    rw [hEq]
    exact (L.hasFDerivAt.const_add A).fderiv
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, m = j+1 := ⟨m-1, by omega⟩
  unfold mixed
  rw [iteratedFDeriv_succ_apply_right, hD, iteratedFDeriv_const_of_ne (by omega : j ≠ 0)]
  simp

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix in
open scoped Matrix.Norms.L2Operator in
theorem TVTechnicalDerivatives.mixed_affine_scaled_bound {n : ℕ} (A B C : Square n) (z : Z) (m l : ℕ)
    (hm : 1 ≤ m) (hl : l ≤ m) {V r : ℝ} (hV : 0 < V) (hr : 0 < r)
    (h : operatorDerivNorm (perturbation A B C) z 1 ≤ V) :
    ‖mixed (perturbation A B C) z m l‖ ≤ r * (V/r)^m := by
  by_cases he : m = 1
  · subst m
    have hSquare : ‖mixed (perturbation A B C) z 1 l‖^2 ≤
        ∑ j ∈ Finset.range (1+1), ‖mixed (perturbation A B C) z 1 j‖^2 :=
      Finset.single_le_sum (f := fun j : ℕ => ‖mixed (perturbation A B C) z 1 j‖^2)
        (fun j _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
    have hRoot := (Real.sqrt_le_left hV.le).mp h
    have hLe := (sq_le_sq₀ (norm_nonneg _) hV.le).mp (hSquare.trans hRoot)
    simpa [hr.ne',div_eq_mul_inv,mul_left_comm] using hLe
  · rw [mixed_affine_higher_zero A B C z m l (by omega),norm_zero]
    positivity

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix in
open scoped Matrix.Norms.L2Operator in
theorem TVTechnicalDerivatives.finiteNormArrayBound {E : Type} [SeminormedAddCommGroup E]
    (k : ℕ) (f : ℕ → E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ l ≤ k, ‖f l‖ ≤ C) :
    Real.sqrt (∑ l ∈ Finset.range (k+1), ‖f l‖^2) ≤ ((k+1 : ℕ):ℝ)*C := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  have hBound : (∑ l ∈ Finset.range (k+1), ‖f l‖^2) ≤ ((k+1 : ℕ):ℝ)*C^2 := by
    have h' : (∑ l ∈ Finset.range (k+1), ‖f l‖^2) ≤ ∑ _ ∈ Finset.range (k+1), C^2 :=
      Finset.sum_le_sum (fun l hl => (sq_le_sq₀ (norm_nonneg _) hC).mpr
        (h l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))))
    simpa [Finset.sum_const,nsmul_eq_mul] using h'
  refine hBound.trans ?_
  have hK : (1:ℝ) ≤ ((k+1 : ℕ):ℝ) := by exact_mod_cast (show 1≤k+1 by omega)
  rw [mul_pow]
  gcongr
  nlinarith

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix in
open scoped Matrix.Norms.L2Operator in
theorem TVTechnicalDerivatives.operatorDerivativeNorm_from_components {n : ℕ} (F : Z → Square n) (z : Z)
    (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ l ≤ k, ‖mixed F z k l‖ ≤ C) :
    operatorDerivNorm F z k ≤ ((k+1 : ℕ):ℝ)*C :=
  finiteNormArrayBound k (mixed F z k) hC h

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix in
open scoped Matrix.Norms.L2Operator in
theorem TVTechnicalDerivatives.realDerivativeNorm_from_components (F : Z → ℝ) (z : Z)
    (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ l ≤ k, ‖mixed F z k l‖ ≤ C) :
    derivNorm k F z ≤ ((k+1 : ℕ):ℝ)*C := by
  have hEq : derivNorm k F z = Real.sqrt (∑ l ∈ Finset.range (k+1), ‖mixed F z k l‖^2) := by
    unfold derivNorm
    rw [← Fin.sum_univ_eq_sum_range (fun l => ‖mixed F z k l‖^2) (k+1)]
    congr 1
    exact Finset.sum_congr rfl (fun l _ => by simp [mixed,component,Real.norm_eq_abs,sq_abs])
  rw [hEq]
  exact finiteNormArrayBound k (mixed F z k) hC h

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix in
open scoped Matrix.Norms.L2Operator in
theorem TVTechnicalDerivatives.chart_q_eq_resolvent_trace {n : ℕ} (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (z : Z) (hU : (U z)ᴴ * U z = 1) :
    Q lam i z = ((R lam U i z)^2).trace.re := by
  classical
  let f (j : Fin n) : ℂ := if j=i then 0 else ((lam z j : ℂ) - lam z i)⁻¹
  let D := Matrix.diagonal f
  have hSquare : (R lam U i z)^2 = U z * (D*D) * (U z)ᴴ := by
    change ((U z) * D * (U z)ᴴ)^2 = _
    rw [pow_two,Matrix.mul_assoc (U z * D) (U z)ᴴ, Matrix.mul_assoc (U z) D (U z)ᴴ,
      ← Matrix.mul_assoc (U z)ᴴ (U z), hU, one_mul]
    simp only [Matrix.mul_assoc]
  rw [hSquare,Matrix.trace_mul_cycle,hU,one_mul,Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  change Q lam i z = Complex.reCLM (∑ j, f j*f j)
  rw [map_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hi : f i = 0 := by simp [f]
  rw [hi,zero_mul,map_zero,add_zero]
  unfold Q
  apply Finset.sum_congr rfl
  intro j hj
  simp only [f,if_neg (Finset.ne_of_mem_erase hj)]
  rw [← Complex.ofReal_sub,← Complex.ofReal_inv, ← Complex.ofReal_mul,Complex.reCLM_apply,Complex.ofReal_re,
    ← pow_two, ← abs_inv, sq_abs]




open TVTechnicalDerivatives in
open TVBetterBound Matrix in
open scoped Matrix.Norms.L2Operator in
noncomputable def TVTechnicalDerivatives.lowerJetSum {n : ℕ} (F G : Z → Square n)
    (z : Z) (k l : ℕ) (indices : Finset ℕ) : Square n :=
  ∑ m ∈ indices, starMatrix F G z k m l

open TVTechnicalDerivatives in
open TVBetterBound Matrix in
open scoped Matrix.Norms.L2Operator in
structure TVTechnicalDerivatives.SpectralCrudeInputs {n : ℕ} (A B P R : Z → Square n)
    (lambda : Z → ℝ) (z : Z) (r s : ℝ) : Prop where
  positive_r : 0 < r
  positive_s : 0 < s
  projector_bound : ‖P z‖ ≤ 1
  resolvent_bound : ‖R z‖ ≤ 1/r
  projector_trace_bound : ∀ M : Square n, ‖(M * P z).trace‖ ≤ ‖M‖
  affine_matrix_bound : ∀ m l : ℕ, 1 ≤ m → l ≤ m → ‖mixed A z m l‖ ≤ r*s^m
  shifted_matrix_bound : ∀ m l : ℕ, 1 ≤ m → l ≤ m →
    ‖mixed B z m l‖ ≤ ‖mixed A z m l‖ + ‖mixed lambda z m l‖
  jets : ∀ k l : ℕ, 1 ≤ k → l ≤ k →
    SpectralJetRelations55 (P z) (B z) (R z) (mixed A z k l) (mixed P z k l) (mixed R z k l)
      (lowerJetSum B P z k l (Finset.Ico 1 k))
      (lowerJetSum P B z k l (Finset.Ico 1 k))
      (lowerJetSum P P z k l (Finset.Ico 1 k))
      (lowerJetSum R B z k l (Finset.range k))
      (lowerJetSum R P z k l (Finset.range k)) ((mixed lambda z k l : ℝ) : ℂ)

open TVTechnicalDerivatives in
open TVBetterBound Matrix in
open scoped Matrix.Norms.L2Operator in
set_option maxHeartbeats 1000000 in
theorem TVTechnicalDerivatives.scaledCrudeJetBounds (k : ℕ) :
    ∃ D ≥ (1 : ℝ), ∀ {n : ℕ} [Nonempty (Fin n)] (A B P R : Z → Square n)
      (lambda : Z → ℝ) (z : Z) (r s : ℝ),
      SpectralCrudeInputs A B P R lambda z r s → ∀ l ≤ k,
      (1 ≤ k → ‖mixed lambda z k l‖ ≤ D*(r*s^k)) ∧
      ‖mixed P z k l‖ ≤ D*s^k ∧
      ‖mixed R z k l‖ ≤ D*(s^k/r) := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k
      refine ⟨1,le_rfl,fun A B P R lambda z r s H l hl => ⟨fun hn => (by omega : False).elim,?_,?_⟩⟩
      · simpa [mixed] using H.projector_bound
      · simpa [mixed] using H.resolvent_bound
    have hk1 : 1 ≤ k := by omega
    choose D hD hIH using fun t : Fin k => ih t.val t.isLt
    let M := (∑ t : Fin k, D t)
    have hM (m : ℕ) (hm : m < k) : D ⟨m,hm⟩ ≤ M := by
      let t : Fin k := ⟨m,hm⟩
      exact Finset.single_le_sum (f := D) (fun w _ => zero_le_one.trans (hD w)) (Finset.mem_univ t)
    let first : Fin k := ⟨0,by omega⟩
    have hM1 : 1 ≤ M := (hD first).trans (hM 0 first.isLt)
    have hM0 : 0 ≤ M := zero_le_one.trans hM1
    let L := (((k+1 : ℕ):ℝ)^2) * (2:ℝ)^k
    let W := L * ((1+M)*M)
    let X := 1+W
    let Y := 2 + 2*W + 3*(L*M^2)
    let Z' := Y + L*(M*(1+X+M)) + L*(M*(Y+M))
    let D' := 1+X+Y+Z'
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hW : 0 ≤ W := by dsimp [W]; positivity
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hY : 0 ≤ Y := by dsimp [Y]; positivity
    have hZ : 0 ≤ Z' := by dsimp [Z']; positivity
    refine ⟨D', by dsimp [D']; linarith, ?_⟩
    intro n _ A B P R lambda z r s H l hl
    have hr := H.positive_r
    have hs := H.positive_s
    have hPrev (m : ℕ) (hm : m < k) (a : ℕ) (ha : a ≤ m) :
        (1 ≤ m → ‖mixed lambda z m a‖ ≤ M*(r*s^m)) ∧
        ‖mixed P z m a‖ ≤ M*s^m ∧ ‖mixed R z m a‖ ≤ M*(s^m/r) := by
      obtain ⟨hLambdaPrev,hP,hR⟩ := hIH ⟨m,hm⟩ A B P R lambda z r s H a ha
      exact ⟨fun h => (hLambdaPrev h).trans (mul_le_mul_of_nonneg_right (hM m hm) (by positivity)),
        hP.trans (mul_le_mul_of_nonneg_right (hM m hm) (by positivity)),
        hR.trans (mul_le_mul_of_nonneg_right (hM m hm) (by positivity))⟩
    have hPrevB (m a : ℕ) (h1 : 1 ≤ m) (hm : m < k) (ha : a ≤ m) :
        ‖mixed B z m a‖ ≤ ((1+M)*r)*s^m := by
      refine (H.shifted_matrix_bound m a h1 ha).trans ?_
      calc
        _ ≤ r*s^m+M*(r*s^m) := add_le_add
          (H.affine_matrix_bound m a h1 ha) ((hPrev m hm a ha).1 h1)
        _ = _ := by ring
    let small := Finset.Ico 1 k
    have hSmall : small ⊆ Finset.range (k+1) :=
      fun j hj => Finset.mem_range.mpr (by have h := (Finset.mem_Ico.mp hj).2; omega)
    have hSmallM (j : ℕ) (hj : j ∈ small) : 1 ≤ j ∧ j < k := Finset.mem_Ico.mp hj
    have hBP (a : ℕ) (ha : a ≤ k) :
        ‖lowerJetSum B P z k a small‖ ≤ W*(r*s^k) := by
      have hv := starMatrix_sum_norm_le B P z k a ha small hSmall
        (a := (1+M)*r) (b := M) (s := s) (by positivity) hM0 hs.le
        (fun m hm j hj => hPrevB m j (hSmallM m hm).1 (hSmallM m hm).2 hj)
        (fun m hm j hj => (hPrev (k-m) (by have h := (hSmallM m hm).1; omega) j hj).2.1)
      calc
        _ ≤ L*(((1+M)*r)*M*s^k) := hv
        _ = _ := by dsimp [W]; ring
    have hPB (a : ℕ) (ha : a ≤ k) :
        ‖lowerJetSum P B z k a small‖ ≤ W*(r*s^k) := by
      have hv := starMatrix_sum_norm_le P B z k a ha small hSmall
        (a := M) (b := (1+M)*r) (s := s) hM0 (by positivity) hs.le
        (fun m hm j hj => (hPrev m (hSmallM m hm).2 j hj).2.1)
        (fun m hm j hj => hPrevB (k-m) j (by have h := (hSmallM m hm).2; omega)
          (by have h := (hSmallM m hm).1; omega) hj)
      calc
        _ ≤ L*(M*((1+M)*r)*s^k) := hv
        _ = _ := by dsimp [W]; ring
    have hPP (a : ℕ) (ha : a ≤ k) :
        ‖lowerJetSum P P z k a small‖ ≤ (L*M^2)*s^k := by
      have hv := starMatrix_sum_norm_le P P z k a ha small hSmall
        (a := M) (b := M) (s := s) hM0 hM0 hs.le
        (fun m hm j hj => (hPrev m (hSmallM m hm).2 j hj).2.1)
        (fun m hm j hj => (hPrev (k-m) (by have h := (hSmallM m hm).1; omega) j hj).2.1)
      calc
        _ ≤ L*(M*M*s^k) := hv
        _ = _ := by ring
    have hStep (a : ℕ) (ha : a ≤ k) :=
      crudeJetNormStep hr H.projector_bound H.resolvent_bound H.projector_trace_bound (H.jets k a hk1 ha)
    have hLambda (a : ℕ) (ha : a ≤ k) : ‖mixed lambda z k a‖ ≤ X*(r*s^k) := by
      have hNorm := (hStep a ha).1
      rw [Complex.norm_real] at hNorm
      calc
        _ ≤ _ := hNorm
        _ ≤ r*s^k+W*(r*s^k) := add_le_add (H.affine_matrix_bound k a hk1 ha) (hBP a ha)
        _ = _ := by dsimp [X]; ring
    have hProj (a : ℕ) (ha : a ≤ k) : ‖mixed P z k a‖ ≤ Y*s^k := by
      refine (hStep a ha).2.1.trans ?_
      calc
        _ ≤ (2*(r*s^k)+W*(r*s^k)+W*(r*s^k))/r + 3*((L*M^2)*s^k) := by
          gcongr
          · exact H.affine_matrix_bound k a hk1 ha
          · exact hBP a ha
          · exact hPB a ha
          · exact hPP a ha
        _ = _ := by dsimp [Y]; field_simp; ring
    have hCurrB (m a : ℕ) (hm : m ≤ k) (h1 : 1 ≤ m) (ha : a ≤ m) :
        ‖mixed B z m a‖ ≤ ((1+X+M)*r)*s^m := by
      by_cases he : m = k
      · subst m
        calc
          _ ≤ r*s^k+X*(r*s^k) := (H.shifted_matrix_bound k a hk1 ha).trans
            (add_le_add (H.affine_matrix_bound k a hk1 ha) (hLambda a ha))
          _ ≤ _ := by nlinarith [mul_nonneg hM0 (mul_nonneg hr.le (pow_nonneg hs.le k))]
      · exact (hPrevB m a h1 (lt_of_le_of_ne hm he) ha).trans (by
          gcongr; linarith)
    have hCurrP (m a : ℕ) (hm : m ≤ k) (ha : a ≤ m) :
        ‖mixed P z m a‖ ≤ (Y+M)*s^m := by
      by_cases he : m = k
      · subst m
        exact (hProj a ha).trans (by gcongr; linarith)
      · exact (hPrev m (lt_of_le_of_ne hm he) a ha).2.1.trans (by gcongr; linarith)
    let base := Finset.range k
    have hBase : base ⊆ Finset.range (k+1) :=
      fun m hm => Finset.mem_range.mpr (by have h := Finset.mem_range.mp hm; omega)
    have hB (m : ℕ) (hm : m ∈ base) : m < k := Finset.mem_range.mp hm
    have hRB : ‖lowerJetSum R B z k l base‖ ≤ (L*(M*(1+X+M)))*s^k := by
      have hv := starMatrix_sum_norm_le R B z k l hl base hBase
        (a := M/r) (b := (1+X+M)*r) (s := s) (by positivity) (by positivity) hs.le
        (fun m hm j hj => by
          simpa only [mul_div_assoc,div_mul_eq_mul_div] using (hPrev m (hB m hm) j hj).2.2)
        (fun m hm j hj => hCurrB (k-m) j (Nat.sub_le _ _)
          (by have h := hB m hm; omega) hj)
      calc
        _ ≤ L*((M/r)*((1+X+M)*r)*s^k) := hv
        _ = _ := by field_simp
    have hRP : ‖lowerJetSum R P z k l base‖ ≤ (L*(M*(Y+M)))*(s^k/r) := by
      have hv := starMatrix_sum_norm_le R P z k l hl base hBase
        (a := M/r) (b := Y+M) (s := s) (by positivity) (by positivity) hs.le
        (fun m hm j hj => by
          simpa only [mul_div_assoc,div_mul_eq_mul_div] using (hPrev m (hB m hm) j hj).2.2)
        (fun m _ j hj => hCurrP (k-m) j (Nat.sub_le _ _) hj)
      calc
        _ ≤ L*((M/r)*(Y+M)*s^k) := hv
        _ = _ := by ring
    have hRes : ‖mixed R z k l‖ ≤ Z'*(s^k/r) := by
      refine (hStep l hl).2.2.trans ?_
      calc
        _ ≤ (Y*s^k+(L*(M*(1+X+M)))*s^k)/r + (L*(M*(Y+M)))*(s^k/r) := by
          gcongr
          exact hProj l hl
        _ = _ := by dsimp [Z']; ring
    exact ⟨fun _ => (hLambda l hl).trans
        (mul_le_mul_of_nonneg_right (by dsimp [D']; linarith) (by positivity)),
      (hProj l hl).trans
        (mul_le_mul_of_nonneg_right (by dsimp [D']; linarith) (by positivity)),
      hRes.trans
        (mul_le_mul_of_nonneg_right (by dsimp [D']; linarith) (by positivity))⟩




open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
theorem TVTechnicalDerivatives.simple_ordered_chart_on_neighborhood {n : ℕ}
    (A B C : Square n) (z : Z) (U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n)
    (hChart : orderedChart A B C z lam U) {r : ℝ} (hr : 0 < r)
    (hGap : ∀ j ≠ i, r ≤ |lam z j - lam z i|) :
    ∃ D : Set Z, IsOpen D ∧ z ∈ D ∧ chartOn (perturbation A B C) U lam D i := by
  let F := perturbation A B C
  let L := affinePerturbationLinear B C
  have hF : F = fun w => A + L w := by
    funext w
    change A + w.1 • B + w.2 • C = A + (w.1 • B + w.2 • C)
    exact add_assoc _ _ _
  have hCont : Continuous F := by rw [hF]; exact continuous_const.add L.continuous
  have hMatch : ∀ᶠ w in 𝓝 z, ∀ j, eigenvalue (realHermitianPart (F w)) j = lam w j := by
    filter_upwards [hChart] with w hw
    exact (chartMatchesHermitianSpectrumOfDiagonalization55 F U lam hw.1 hw.2.1 hw.2.2.2).2
  have hSep (j : Fin n) (hj : j ≠ i) : ∀ᶠ w in 𝓝 z, lam w j ≠ lam w i := by
    have hC : ContinuousAt (fun w =>
        eigenvalue (realHermitianPart (F w)) j - eigenvalue (realHermitianPart (F w)) i) z :=
      (((ordered_continuous_on_real_part j).comp hCont).sub
        ((ordered_continuous_on_real_part i).comp hCont)).continuousAt
    have hN : eigenvalue (realHermitianPart (F z)) j - eigenvalue (realHermitianPart (F z)) i ≠ 0 := by
      rw [hMatch.self_of_nhds,hMatch.self_of_nhds]
      intro h
      have hh := hGap j hj
      rw [h,abs_zero] at hh
      exact hr.not_ge hh
    filter_upwards [hMatch,hC.eventually_ne hN] with w hM hN
    exact sub_ne_zero.mp (by simpa only [hM] using hN)
  have hAll := (Filter.eventually_all_finset ((Finset.univ : Finset (Fin n)).erase i)).mpr
    (fun j hj => hSep j (Finset.ne_of_mem_erase hj))
  have hEv : ∀ᶠ w in 𝓝 z, Monotone (lam w) ∧ (∀ j ≠ i, lam w j ≠ lam w i) ∧
      (U w)ᴴ*U w=1 ∧ U w*(U w)ᴴ=1 ∧ F w = U w*Matrix.diagonal (fun j => (lam w j : ℂ))*(U w)ᴴ := by
    filter_upwards [hChart,hAll] with w hw hGood
    exact ⟨hw.1,fun j hj => hGood j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩),hw.2⟩
  obtain ⟨D,hD,hOpen,hz⟩ := mem_nhds_iff.mp hEv
  exact ⟨D,hOpen,hz,fun w hw => hD hw⟩

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
noncomputable def TVTechnicalDerivatives.realTraceCLM (n : ℕ) : Square n →L[ℝ] ℝ :=
  Complex.reCLM.comp
    (Matrix.traceLinearMap (α := ℝ) (R := ℂ) (n := Fin n)).toContinuousLinearMap

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
theorem TVTechnicalDerivatives.realTraceCLM_bound {n : ℕ} (A : Square n) :
    ‖realTraceCLM n A‖ ≤ (n : ℝ) * ‖A‖ := by
  change |(A.trace).re| ≤ _
  exact (Complex.abs_re_le_norm A.trace).trans (trace_norm_le_dimension_mul_operator A)

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
theorem TVTechnicalDerivatives.qMixed_bound_from_resolvent {n : ℕ} {D : Set Z} (hD : IsOpen D)
    (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n)
    (hChart : chartOn A U lam D i) (hR : ContDiffOn ℝ ∞ (R lam U i) D)
    {z : Z} (hz : z ∈ D) (k l : ℕ) (hl : l ≤ k) {M r s : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) (hs : 0 < s)
    (hMix : ∀ m ≤ k, ∀ a ≤ m, ‖mixed (R lam U i) z m a‖ ≤ M*(s^m/r)) :
    ‖mixed (Q lam i) z k l‖ ≤ (n : ℝ)*
      ((((k+1 : ℕ) : ℝ)^2 * (2:ℝ)^k)*M^2) * (s^k/r^2) := by
  let T := R lam U i
  have hEq : Set.EqOn (Q lam i) (realTraceCLM n ∘ fun w => T w * T w) D := by
    intro w hw
    change Q lam i w = (T w * T w).trace.re
    simpa only [pow_two] using chart_q_eq_resolvent_trace lam U i w (hChart w hw).2.2.1
  rw [mixed_eqOn55 hD hEq hz]
  have hDiff : ContDiffAt ℝ ∞ (fun w => T w * T w) z :=
    (hR.mul hR).contDiffAt (hD.mem_nhds hz)
  have hTrace : mixed (realTraceCLM n ∘ fun w => T w*T w) z k l =
      realTraceCLM n (mixed (fun w => T w*T w) z k l) := by
    unfold mixed
    rw [(realTraceCLM n).iteratedFDeriv_comp_left hDiff (by simp)]
    rfl
  rw [hTrace,mixedLeibniz55 hD hR hR hz hl]
  have hTerms := starMatrix_sum_norm_le T T z k l hl (Finset.range (k+1)) (fun _ hm => hm)
    (a := M/r) (b := M/r) (s := s) (by positivity) (by positivity) hs.le
    (fun m hm a ha => by
      simpa only [mul_div_assoc,div_mul_eq_mul_div] using
        hMix m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) a ha)
    (fun m _ a ha => by
      simpa only [mul_div_assoc,div_mul_eq_mul_div] using hMix (k-m) (Nat.sub_le _ _) a ha)
  refine (realTraceCLM_bound _).trans ?_
  calc
    _ ≤ (n : ℝ) * ((((k+1 : ℕ) : ℝ)^2 * (2:ℝ)^k) * ((M/r)*(M/r)*s^k)) :=
      mul_le_mul_of_nonneg_left hTerms (Nat.cast_nonneg n)
    _ = _ := by ring

open TVTechnicalDerivatives in
open TVBetterBound TVRandomMatrices Matrix Filter in
open scoped Matrix.Norms.L2Operator ContDiff Topology in
set_option maxHeartbeats 1200000 in
theorem TVTechnicalDerivatives.provePrintedLemma56 : printedLemma56 := by
  intro k hk
  let K := (((k+1 : ℕ) : ℝ)^2)*(2:ℝ)^k
  choose D hD hBound using fun m : Fin (k+1) => scaledCrudeJetBounds m.val
  let M := ∑ m : Fin (k+1), D m
  have hM (m : ℕ) (hm : m ≤ k) : D ⟨m,Nat.lt_succ_of_le hm⟩ ≤ M := by
    let t : Fin (k+1) := ⟨m,Nat.lt_succ_of_le hm⟩
    exact Finset.single_le_sum (f := D) (fun j _ => zero_le_one.trans (hD j)) (Finset.mem_univ t)
  let first : Fin (k+1) := ⟨0,by omega⟩
  have hM0 : 0 < M := zero_lt_one.trans_le ((hD first).trans (hM 0 (by omega)))
  let D' := ((k+1 : ℕ) : ℝ) * (M+K*M^2)
  refine ⟨D',by dsimp [D',K]; positivity,?_⟩
  intro n A B C z U lam i V r hA hB hC hChart hV hr hOp hGap
  letI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨S,hS,hz,hSChart⟩ := simple_ordered_chart_on_neighborhood A B C z U lam i hChart hr hGap
  let F := perturbation A B C
  let P := fun w => projection (U w) (fun j => j=i)
  let Ri := R lam U i
  let a := fun w => lam w i
  let G := fun w => F w - identityLift a w
  let s := V/r
  have hs : 0 < s := div_pos hV hr
  have hF : ContDiffOn ℝ ∞ F S := by
    apply ContDiff.contDiffOn
    change ContDiff ℝ ∞ (fun w : Z => A + w.1 • B + w.2 • C)
    fun_prop
  obtain ⟨ha,_,hRi⟩ := spectralChartSmooth55 S F U lam i hS hF hSChart
  have hG := spectralChartCanonical55 S F U lam i hSChart hz
  let T := realHermitianPart (F z)
  have hAll := (chartMatchesHermitianSpectrum55 S F U lam i hSChart hz).2
  have hGap' (j : Fin n) (hj : j ≠ i) : r ≤ |eigenvalue T j - eigenvalue T i| := by
    simpa only [T,hAll] using hGap j hj
  have hCanP : eigProjector T i = P z := hG.2.2.2.1
  have hCanR : eigReduced T i = Ri z := hG.2.2.2.2
  have hLift : ContDiffAt ℝ ∞ (identityLift a : Z → Square n) z := by
    rw [identityLift_eq_clm]
    exact (identityLiftCLM n).contDiff.contDiffAt.comp z (ha.contDiffAt (hS.mem_nhds hz))
  have hInputs : SpectralCrudeInputs F G P Ri a z r s := by
    refine ⟨hr,hs,?_,?_,?_,?_,?_,?_⟩
    · rw [← hCanP]
      exact norm_ordered_projection_le_one T i
    · rw [← hCanR]
      exact norm_reduced_le_inverse_gap T i hr hGap'
    · intro X
      rw [← hCanP]
      exact trace_rank_one_projection_bound T i X
    · intro m l hm hl
      exact mixed_affine_scaled_bound A B C z m l hm hl hV hr hOp
    · intro m l hm hl
      change ‖mixed (fun w => F w - identityLift a w) z m l‖ ≤ _
      rw [mixed_sub55 (hF.contDiffAt (hS.mem_nhds hz)) hLift,
        mixed_identityLift55 (ha.contDiffAt (hS.mem_nhds hz))]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Complex.norm_real,CStarRing.norm_one,mul_one]
    · intro m l hm hl
      exact spectralChartJetRelations55 S F U lam i hS hF hSChart hz hm hl
  have hMix (m : ℕ) (hm : m ≤ k) (l : ℕ) (hl : l ≤ m) :
      (1 ≤ m → ‖mixed a z m l‖ ≤ M*(r*s^m)) ∧
      ‖mixed P z m l‖ ≤ M*s^m ∧ ‖mixed Ri z m l‖ ≤ M*(s^m/r) := by
    obtain ⟨hLa,hP,hR⟩ := hBound ⟨m,Nat.lt_succ_of_le hm⟩ F G P Ri a z r s hInputs l hl
    exact ⟨fun h => (hLa h).trans (mul_le_mul_of_nonneg_right (hM m hm) (by positivity)),
      hP.trans (mul_le_mul_of_nonneg_right (hM m hm) (by positivity)),
      hR.trans (mul_le_mul_of_nonneg_right (hM m hm) (by positivity))⟩
  have h1 : r*s^k = V^k*r^((1:ℤ)-k) := by
    dsimp [s]
    rw [div_pow,zpow_sub₀ hr.ne',zpow_one,zpow_natCast]
    ring
  have h2 : s^k = V^k*r^(-(k:ℤ)) := by
    dsimp [s]
    have hNeg : r^(-(k:ℤ)) = (r^(k:ℤ))⁻¹ := zpow_neg r (k:ℤ)
    rw [div_pow,hNeg,zpow_natCast,div_eq_mul_inv]
  have h3 : s^k/r = V^k*r^(-(k:ℤ)-1) := by
    rw [h2,zpow_sub₀ hr.ne',zpow_one,mul_div_assoc]
  have h4 : s^k/r^2 = V^k*r^(-(k:ℤ)-2) := by
    rw [h2,zpow_sub₀ hr.ne',mul_div_assoc]
    norm_num
  have hD1 : ((k+1 : ℕ):ℝ)*M ≤ D' := by
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by dsimp [K]; positivity))
      (Nat.cast_nonneg _)
  have hD2 : ((k+1 : ℕ):ℝ)*(K*M^2) ≤ D' := by dsimp [D']; gcongr; linarith
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ ≤ ((k+1 : ℕ):ℝ)*(M*(r*s^k)) :=
        realDerivativeNorm_from_components a z k (by positivity)
          (fun l hl => (hMix k le_rfl l hl).1 hk)
      _ ≤ D'*(r*s^k) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hD1 (by positivity)
      _ = _ := by rw [h1]; ring
  · calc
      _ ≤ ((k+1 : ℕ):ℝ)*(M*s^k) :=
        operatorDerivativeNorm_from_components P z k (by positivity)
          (fun l hl => (hMix k le_rfl l hl).2.1)
      _ ≤ D'*s^k := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hD1 (by positivity)
      _ = _ := by rw [h2]; ring
  · calc
      _ ≤ ((k+1 : ℕ):ℝ)*(M*(s^k/r)) :=
        operatorDerivativeNorm_from_components Ri z k (by positivity)
          (fun l hl => (hMix k le_rfl l hl).2.2)
      _ ≤ D'*(s^k/r) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hD1 (by positivity)
      _ = _ := by rw [h3]; ring
  · have hQ (l : ℕ) (hl : l ≤ k) :=
      qMixed_bound_from_resolvent hS F U lam i hSChart hRi hz k l hl hM0.le hr hs
        (fun m hm a ha => (hMix m hm a ha).2.2)
    refine (realDerivativeNorm_from_components (Q lam i) z k
      (C := (n : ℝ)*(K*M^2)*(s^k/r^2)) (by dsimp [K]; positivity) hQ).trans ?_
    calc
      _ = (((k+1 : ℕ):ℝ)*(K*M^2))*(n:ℝ)*(s^k/r^2) := by ring
      _ ≤ D'*(n:ℝ)*(s^k/r^2) := by gcongr
      _ = _ := by rw [h4]; ring




open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.momentOne : Prop :=
  ∀ (n : ℕ) (μ ν : Measure (TVMomentMatching.Mat n)),
    TVMomentMatching.C0 μ → TVMomentMatching.C0 ν → TVMomentMatching.Matches μ ν 1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveMomentOne : momentOne :=
  fun n μ ν hμ hν => (TVMomentMatching.proved n μ ν hμ hν).1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.momentTwo : Prop :=
  ∀ (n : ℕ) (μ ν : Measure (TVMomentMatching.Mat n)),
    TVMomentMatching.C0 μ → TVMomentMatching.C0 ν →
    TVMomentMatching.Wigner μ → TVMomentMatching.Wigner ν → TVMomentMatching.Matches μ ν 2

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveMomentTwo : momentTwo :=
  fun n μ ν hμ hν hwμ hwν => (TVMomentMatching.proved n μ ν hμ hν).2 hwμ hwν |>.1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.momentThree : Prop :=
  ∀ (n : ℕ) (μ ν : Measure (TVMomentMatching.Mat n)),
    TVMomentMatching.C0 μ → TVMomentMatching.C0 ν →
    TVMomentMatching.Wigner μ → TVMomentMatching.Wigner ν →
    TVMomentMatching.Symmetric μ → TVMomentMatching.Symmetric ν → TVMomentMatching.Matches μ ν 3

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveMomentThree : momentThree := by
  intro n μ ν hμ hν hwμ hwν hsμ hsν
  exact ((TVMomentMatching.proved n μ ν hμ hν).2 hwμ hwν).2 hsμ hsν

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.momentNecessity : Prop :=
  ∀ (μ : Measure ℝ) (a b : ℝ), TVTruncatedMoments.HasMoments μ a b →
    0 ≤ b - a ^ 2 - 1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveMomentNecessity : momentNecessity :=
  fun μ a b h => (TVTruncatedMoments.proved.1 μ a b h).1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.momentEquality : Prop :=
  ∀ (μ : Measure ℝ) (a b : ℝ), TVTruncatedMoments.HasMoments μ a b →
    (b - a ^ 2 - 1 = 0 ↔ TVTruncatedMoments.ExactlyTwoPoints μ)

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveMomentEquality : momentEquality :=
  fun μ a b h => (TVTruncatedMoments.proved.1 μ a b h).2

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.momentSufficiency : Prop :=
  ∀ a b : ℝ, 0 ≤ b - a ^ 2 - 1 → ∃ μ : Measure ℝ, TVTruncatedMoments.HasMoments μ a b

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveMomentSufficiency : momentSufficiency := TVTruncatedMoments.proved.2

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
open MatrixGapCorrelationReadback09060510 in
def TVAuditedParts.invariantDensityNormalization : Prop :=
  ∀ (n : ℕ) (V : Coordinates n → ℝ),
    let w := invariantEnsembleFormula V 1
    Integrable w → 0 < (∫ x, w x) →
    ∃ c > (0 : ℝ), (∫ x, invariantEnsembleFormula V c x) = 1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveInvariantDensityNormalization : invariantDensityNormalization :=
  MatrixGapCorrelationReadback09060510.prove_printedEquation13WithScaling.1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
open MatrixGapCorrelationReadback09060510 in
def TVAuditedParts.invariantQuadraticCorrespondence : Prop :=
  ∀ (n : ℕ) (Z : ℝ), 0 < n → 0 < Z →
    let s := Real.sqrt (2*n)
    ∃ c > (0 : ℝ), ∀ y : Coordinates n,
      s^n * ginibreFormula Z (fun j => s*y j) = invariantEnsembleFormula quadraticPotential c y

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveInvariantQuadraticCorrespondence : invariantQuadraticCorrespondence :=
  MatrixGapCorrelationReadback09060510.prove_printedEquation13WithScaling.2

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
open MatrixSpectralReadback09060510 in
def TVAuditedParts.positiveInterlacing : Prop :=
  ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian), B.rank = 1 →
    (∀ x, 0 ≤ spectralQuadratic B x) → ∀ i j : Fin n, j.val = i.val+1 →
      increasingEigenvalue hA i ≤ increasingEigenvalue (hA.add hB) i ∧
      increasingEigenvalue (hA.add hB) i ≤ increasingEigenvalue hA j

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.provePositiveInterlacing : positiveInterlacing :=
  fun A B hA hB hRank => (MatrixSpectralReadback09060510.prove_printedRankOneSigns A B hA hB hRank).1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
open MatrixSpectralReadback09060510 in
def TVAuditedParts.negativeInterlacing : Prop :=
  ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian), B.rank = 1 →
    (∀ x, spectralQuadratic B x ≤ 0) → ∀ i j : Fin n, j.val = i.val+1 →
      increasingEigenvalue hA i ≤ increasingEigenvalue (hA.add hB) j ∧
      increasingEigenvalue (hA.add hB) j ≤ increasingEigenvalue hA j

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveNegativeInterlacing : negativeInterlacing :=
  fun A B hA hB hRank => (MatrixSpectralReadback09060510.prove_printedRankOneSigns A B hA hB hRank).2

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.smoothEigenvalue : Prop :=
  ∀ {n : ℕ} (A₀ : HMatrix n) (i : Fin n), TVTechnicalCounting.simpleAt A₀ i →
    ContDiffAt ℝ ∞ (fun A => eigenvalue (realHermitianPart A) i) A₀.val

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveSmoothEigenvalue : smoothEigenvalue :=
  fun A i h => (provePrintedLemma54 A i h).1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.smoothProjection : Prop :=
  ∀ {n : ℕ} (A₀ : HMatrix n) (i : Fin n), TVTechnicalCounting.simpleAt A₀ i →
    ContDiffAt ℝ ∞ (fun A => eigProjector (realHermitianPart A) i) A₀.val

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveSmoothProjection : smoothProjection :=
  fun A i h => (provePrintedLemma54 A i h).2.1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.smoothReduced : Prop :=
  ∀ {n : ℕ} (A₀ : HMatrix n) (i : Fin n), TVTechnicalCounting.simpleAt A₀ i →
    ContDiffAt ℝ ∞ (fun A => eigReduced (realHermitianPart A) i) A₀.val

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveSmoothReduced : smoothReduced :=
  fun A i h => (provePrintedLemma54 A i h).2.2.1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.smoothQ : Prop :=
  ∀ {n : ℕ} (A₀ : HMatrix n) (i : Fin n), TVTechnicalCounting.simpleAt A₀ i →
    ContDiffAt ℝ ∞ (fun A => TVReplacement.qValue (realHermitianPart A) i) A₀.val

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveSmoothQ : smoothQ :=
  fun A i h => (provePrintedLemma54 A i h).2.2.2

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.lambdaJet : Prop :=
  ∀ {n : ℕ} (D : Set Z) (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n),
    IsOpen D → ContDiffOn ℝ ∞ A D → chartOn A U lam D i →
    ∀ z ∈ D, ∀ k l : ℕ, 1 ≤ k → l ≤ k →
      let f := fun w => lam w i
      let P := fun w => projection (U w) (fun j => j = i)
      ((mixed f z k l : ℝ) : ℂ) =
        (∑ m ∈ Finset.Icc 1 k, trace (starMatrix A P z k m l * P z)) -
        (∑ m ∈ Finset.Ico 1 k, trace (starMatrix (identityLift f) P z k m l * P z))

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveLambdaJet : lambdaJet :=
  fun D A U lam i hD hA hChart z hz k l hk hl =>
    (provePrintedProposition55 D A U lam i hD hA hChart z hz k l hk hl).1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.projectionJet : Prop :=
  ∀ {n : ℕ} (D : Set Z) (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n),
    IsOpen D → ContDiffOn ℝ ∞ A D → chartOn A U lam D i →
    ∀ z ∈ D, ∀ k l : ℕ, 1 ≤ k → l ≤ k →
      let f := fun w => lam w i
      let P := fun w => projection (U w) (fun j => j = i)
      let Ri := R lam U i
      let B := fun w => A w - identityLift f w
      mixed P z k l = -Ri z * mixed A z k l * P z - P z * mixed A z k l * Ri z -
        (∑ m ∈ Finset.Ico 1 k, (Ri z * starMatrix B P z k m l * P z +
          P z * starMatrix P B z k (k-m) l * Ri z)) +
        (∑ m ∈ Finset.Ico 1 k, starMatrix P P z k m l * (1 - (2 : ℂ) • P z))

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveProjectionJet : projectionJet :=
  fun D A U lam i hD hA hChart z hz k l hk hl =>
    (provePrintedProposition55 D A U lam i hD hA hChart z hz k l hk hl).2.1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.reducedOnPJet : Prop :=
  ∀ {n : ℕ} (D : Set Z) (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n),
    IsOpen D → ContDiffOn ℝ ∞ A D → chartOn A U lam D i →
    ∀ z ∈ D, ∀ k l : ℕ, 1 ≤ k → l ≤ k →
      let P := fun w => projection (U w) (fun j => j = i)
      let Ri := R lam U i
      mixed Ri z k l * P z = -(∑ m ∈ Finset.range k, starMatrix Ri P z k m l)

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveReducedOnPJet : reducedOnPJet :=
  fun D A U lam i hD hA hChart z hz k l hk hl =>
    (provePrintedProposition55 D A U lam i hD hA hChart z hz k l hk hl).2.2.1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.reducedOnComplementJet : Prop :=
  ∀ {n : ℕ} (D : Set Z) (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n),
    IsOpen D → ContDiffOn ℝ ∞ A D → chartOn A U lam D i →
    ∀ z ∈ D, ∀ k l : ℕ, 1 ≤ k → l ≤ k →
      let f := fun w => lam w i
      let P := fun w => projection (U w) (fun j => j = i)
      let Ri := R lam U i
      let B := fun w => A w - identityLift f w
      mixed Ri z k l * (1 - P z) = -mixed P z k l * Ri z -
        (∑ m ∈ Finset.range k, starMatrix Ri B z k m l * Ri z)

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveReducedOnComplementJet : reducedOnComplementJet :=
  fun D A U lam i hD hA hChart z hz k l hk hl =>
    (provePrintedProposition55 D A U lam i hD hA hChart z hz k l hk hl).2.2.2.1

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.reducedJet : Prop :=
  ∀ {n : ℕ} (D : Set Z) (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n),
    IsOpen D → ContDiffOn ℝ ∞ A D → chartOn A U lam D i →
    ∀ z ∈ D, ∀ k l : ℕ, 1 ≤ k → l ≤ k →
      let f := fun w => lam w i
      let P := fun w => projection (U w) (fun j => j = i)
      let Ri := R lam U i
      let B := fun w => A w - identityLift f w
      mixed Ri z k l = -mixed P z k l * Ri z - (∑ m ∈ Finset.range k, starMatrix Ri B z k m l * Ri z) -
        (∑ m ∈ Finset.range k, starMatrix Ri P z k m l)

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveReducedJet : reducedJet :=
  fun D A U lam i hD hA hChart z hz k l hk hl =>
    (provePrintedProposition55 D A U lam i hD hA hChart z hz k l hk hl).2.2.2.2

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.lambdaBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D > (0 : ℝ),
    ∀ {n : ℕ} (A B C : Square n) (z : Z) (U : Z → Square n) (lam : Z → Fin n → ℝ)
      (i : Fin n) (V r : ℝ),
      A.IsHermitian → B.IsHermitian → C.IsHermitian → orderedChart A B C z lam U →
      0 < V → 0 < r → operatorDerivNorm (perturbation A B C) z 1 ≤ V →
      (∀ j ≠ i, r ≤ |lam z j - lam z i|) →
      derivNorm k (fun w => lam w i) z ≤ D*V^k*r^((1:ℤ)-k)

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveLambdaBound : lambdaBound := by
  intro k hk
  obtain ⟨D,hD,h⟩ := provePrintedLemma56 k hk
  exact ⟨D,hD,fun A B C z U lam i V r hA hB hC hChart hV hr hOp hGap =>
    (h A B C z U lam i V r hA hB hC hChart hV hr hOp hGap).1⟩

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.projectionBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D > (0 : ℝ),
    ∀ {n : ℕ} (A B C : Square n) (z : Z) (U : Z → Square n) (lam : Z → Fin n → ℝ)
      (i : Fin n) (V r : ℝ),
      A.IsHermitian → B.IsHermitian → C.IsHermitian → orderedChart A B C z lam U →
      0 < V → 0 < r → operatorDerivNorm (perturbation A B C) z 1 ≤ V →
      (∀ j ≠ i, r ≤ |lam z j - lam z i|) →
      operatorDerivNorm (fun w => projection (U w) (fun j => j = i)) z k ≤ D*V^k*r^(-(k:ℤ))

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveProjectionBound : projectionBound := by
  intro k hk
  obtain ⟨D,hD,h⟩ := provePrintedLemma56 k hk
  exact ⟨D,hD,fun A B C z U lam i V r hA hB hC hChart hV hr hOp hGap =>
    (h A B C z U lam i V r hA hB hC hChart hV hr hOp hGap).2.1⟩

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.reducedBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D > (0 : ℝ),
    ∀ {n : ℕ} (A B C : Square n) (z : Z) (U : Z → Square n) (lam : Z → Fin n → ℝ)
      (i : Fin n) (V r : ℝ),
      A.IsHermitian → B.IsHermitian → C.IsHermitian → orderedChart A B C z lam U →
      0 < V → 0 < r → operatorDerivNorm (perturbation A B C) z 1 ≤ V →
      (∀ j ≠ i, r ≤ |lam z j - lam z i|) →
      operatorDerivNorm (R lam U i) z k ≤ D*V^k*r^(-(k:ℤ)-1)

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveReducedBound : reducedBound := by
  intro k hk
  obtain ⟨D,hD,h⟩ := provePrintedLemma56 k hk
  exact ⟨D,hD,fun A B C z U lam i V r hA hB hC hChart hV hr hOp hGap =>
    (h A B C z U lam i V r hA hB hC hChart hV hr hOp hGap).2.2.1⟩

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
def TVAuditedParts.qBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D > (0 : ℝ),
    ∀ {n : ℕ} (A B C : Square n) (z : Z) (U : Z → Square n) (lam : Z → Fin n → ℝ)
      (i : Fin n) (V r : ℝ),
      A.IsHermitian → B.IsHermitian → C.IsHermitian → orderedChart A B C z lam U →
      0 < V → 0 < r → operatorDerivNorm (perturbation A B C) z 1 ≤ V →
      (∀ j ≠ i, r ≤ |lam z j - lam z i|) →
      derivNorm k (Q lam i) z ≤ D*n*V^k*r^(-(k:ℤ)-2)

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
theorem TVAuditedParts.proveQBound : qBound := by
  intro k hk
  obtain ⟨D,hD,h⟩ := provePrintedLemma56 k hk
  exact ⟨D,hD,fun A B C z U lam i V r hA hB hC hChart hV hr hOp hGap =>
    (h A B C z U lam i V r hA hB hC hChart hV hr hOp hGap).2.2.2⟩



open MatrixAudit09060510DerivativeReadback in
open Filter MeasureTheory Set Matrix in
open scoped BigOperators Matrix ComplexConjugate Topology ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.allBands59 {m : ℕ} (lam : Fin (Dim m) → ℝ) (i : Fin (Dim m)) (a : ℝ) :
    Finset (Fin (Dim m)) := by
  classical
  exact Finset.univ.filter (fun j => ∃ p : Fin (Dim m), lam j = lam p ∧
    (2:ℝ)^a ≤ |(p.val:ℝ)-i.val| ∧ |(p.val:ℝ)-i.val| < (2:ℝ)^(a+1))

open MatrixAudit09060510DerivativeReadback in
open Filter MeasureTheory Set Matrix in
open scoped BigOperators Matrix ComplexConjugate Topology ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.allProjection59 {m : ℕ} (U : M m) (lam : Fin (Dim m) → ℝ)
    (i : Fin (Dim m)) : M m := by
  classical
  exact bandProj59 U (Finset.univ.filter (fun j => lam j = lam i))

open MatrixAudit09060510DerivativeReadback in
open Filter MeasureTheory Set Matrix in
open scoped BigOperators Matrix ComplexConjugate Topology ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.qIndex59 {m : ℕ} (lam : Fin (Dim m) → ℝ) (i : Fin (Dim m)) : ℝ :=
  ∑ j ∈ (Finset.univ : Finset (Fin (Dim m))).erase i, 1/|lam j-lam i|^2

open MatrixAudit09060510DerivativeReadback in
open Filter MeasureTheory Set Matrix in
open scoped BigOperators Matrix ComplexConjugate Topology ContDiff in
def MatrixAudit09060510DerivativeReadback.goodChart59 {m k : ℕ} (ε C : ℝ) (A : ℂ → M m)
    (e f : Fin (Dim m) → ℂ) (lam : ℂ → Fin (Dim m) → ℝ)
    (U : ℂ → M m) (idx : Fin k → Fin (Dim m)) : Prop :=
  euclid59 (m := m) e = 1 ∧ euclid59 (m := m) f = 1 ∧
  (∀ z : ℂ, A z = A 0 + z • Matrix.vecMulVec e (fun i => conj (f i)) +
    conj z • Matrix.vecMulVec f (fun i => conj (e i))) ∧
  (∀ z, (A z).IsHermitian) ∧
  (∀ z, ball59 m ε z → Monotone (lam z) ∧ (U z)ᴴ * U z = 1 ∧ U z * (U z)ᴴ = 1 ∧
    A z = U z * Matrix.diagonal (fun i => (lam z i : ℂ)) * (U z)ᴴ) ∧
  (∀ z, ball59 m ε z → grid59 m C z → ∀ h : Fin k,
    let i := idx h
    (∀ j : Fin (Dim m), (Dim m:ℝ)^ε ≤ |(j.val:ℝ)-i.val| →
      (Dim m:ℝ)^(-ε)*|(j.val:ℝ)-i.val| ≤ |lam z j-lam z i|) ∧
    (euclid59 (m := m) (allProjection59 (U z) (lam z) i *ᵥ e) ≤ (Dim m:ℝ)^(-1/2+ε) ∧
     euclid59 (m := m) (allProjection59 (U z) (lam z) i *ᵥ f) ≤ (Dim m:ℝ)^(-1/2+ε)) ∧
    ∀ a : ℝ, 0 ≤ a →
      euclid59 (m := m) (bandProj59 (U z) (allBands59 (lam z) i a) *ᵥ e) ≤
        (2:ℝ)^(a/2)*(Dim m:ℝ)^(-1/2+ε) ∧
      euclid59 (m := m) (bandProj59 (U z) (allBands59 (lam z) i a) *ᵥ f) ≤
        (2:ℝ)^(a/2)*(Dim m:ℝ)^(-1/2+ε))

open MatrixAudit09060510DerivativeReadback in
open Filter MeasureTheory Set Matrix in
open scoped BigOperators Matrix ComplexConjugate Topology ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.spectralTestInput59 {m k : ℕ} (lam : ℂ → Fin (Dim m) → ℝ)
    (idx : Fin k → Fin (Dim m)) (z : ℂ) : TVReplacement.TestInput k :=
  Sum.elim (fun j => lam z (idx j)) (fun j => qIndex59 (lam z) (idx j))


open MatrixAudit09060510DerivativeReadback in
open Filter MeasureTheory Set Matrix in
open scoped BigOperators Matrix ComplexConjugate Topology ContDiff in
def MatrixAudit09060510DerivativeReadback.printedLemma59OnChart : Prop :=
  ∀ ε > (0:ℝ), ∃ C₁ > (0:ℝ), ∀ k : ℕ, 1 ≤ k →
  ∀ r : ℕ, r ≤ 10 → ∃ B > (0:ℝ), ∃ N : ℕ, ∀ m : ℕ, N ≤ Dim m →
    ∀ (A : ℂ → M m) (e f : Fin (Dim m) → ℂ) (lam : ℂ → Fin (Dim m) → ℝ) (U : ℂ → M m)
      (idx : Fin k → Fin (Dim m)) (G : TVReplacement.TestInput k → ℝ),
      StrictMono idx → goodChart59 ε C₁ A e f lam U idx →
      TVReplacement.SwapTest (Dim m) ε G (fun _ => (Dim m:ℝ)^ε) →
      (∃ z₀ : ℂ, ball59 m ε z₀ ∧ G (spectralTestInput59 lam idx z₀) ≠ 0) →
      ∀ z : ℂ, ball59 m ε z → ∀ j : Fin k,
        ‖grad59 (fun y => lam ⟨y.1,y.2⟩ (idx j)) r (z.re,z.im)‖ ≤
            B*(Dim m:ℝ)^(5*ε*r)*(Dim m:ℝ)^(-(r:ℝ)) ∧
        ‖grad59 (fun y => qIndex59 (lam ⟨y.1,y.2⟩) (idx j)) r (z.re,z.im)‖ ≤
            B*(Dim m:ℝ)^(5*ε*(r+2))*(Dim m:ℝ)^(-(r:ℝ))

open MatrixAudit09060510DerivativeReadback in
open Filter MeasureTheory Set Matrix in
open scoped BigOperators Matrix ComplexConjugate Topology ContDiff in
theorem MatrixAudit09060510DerivativeReadback.witnessChart59 (m : ℕ) (hε : 0 < (1/4 : ℝ)) (C : ℝ)
    (hn : 2 ≤ (Dim m:ℝ)^((1/4:ℝ))) :
    goodChart59 (1/4) C (AEx59 m) (eEx59 m) (eEx59 m) (lamEx59 m) (fun _ => 1)
      (fun _ : Fin 1 => 0) := by
  obtain ⟨he,hf,hA,hh,hSpec,hGood⟩ := good59_family m (1/4) C hε (by norm_num) hn
  refine ⟨he,hf,hA,hh,?_,?_⟩
  · intro z hz
    obtain ⟨hMono,h₁,h₂,h₃⟩ := hSpec z hz
    exact ⟨hMono.monotone,h₁,h₂,h₃⟩
  · intro z hz hGrid l
    obtain ⟨hGap,hLocal,hBands⟩ := hGood z hz hGrid
    have hInj := (hSpec z hz).1.injective
    change (∀ j : Fin (Dim m), (Dim m:ℝ)^((1/4:ℝ)) ≤ |(j.val:ℝ)-(0:Fin (Dim m)).val| → _) ∧ _
    have hP : allProjection59 (1:M m) (lamEx59 m z) 0 = bandProj59 (1:M m) {0} := by
      unfold allProjection59
      congr 1
      ext j
      simp [hInj.eq_iff]
    have hBa (a : ℝ) : allBands59 (lamEx59 m z) 0 a = band59 m a := by
      unfold allBands59 band59
      ext j
      simp [hInj.eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hAbs : |(j.val:ℝ)-(0:Fin (Dim m)).val| = (j.val:ℝ) := by
        simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.val)]
      rw [hAbs] at hj ⊢
      exact hGap j hj
    · simpa only [hP] using hLocal
    · intro a ha
      simpa only [hBa a] using hBands a ha

open MatrixAudit09060510DerivativeReadback in
open Filter MeasureTheory Set Matrix in
open scoped BigOperators Matrix ComplexConjugate Topology ContDiff in
theorem MatrixAudit09060510DerivativeReadback.cutoffOrthantUnique (k : ℕ) :
    UniqueDiffOn ℝ {x : TVReplacement.TestInput k | ∀ j : Fin k, 0 ≤ x (.inr j)} := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb _ j
    change 0 ≤ a*x (.inr j) + b*y (.inr j)
    exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))
  · let x : TVReplacement.TestInput k := fun _ => 1
    refine ⟨x, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x zero_lt_one) ?_
    intro y hy j
    have hj := (dist_pi_lt_iff zero_lt_one).mp hy (.inr j)
    change dist (y (.inr j)) 1 < 1 at hj
    rw [Real.dist_eq] at hj
    exact (by linarith [(abs_lt.mp hj).1])

open MatrixAudit09060510DerivativeReadback in
open Filter MeasureTheory Set Matrix in
open scoped BigOperators Matrix ComplexConjugate Topology ContDiff in
noncomputable def MatrixAudit09060510DerivativeReadback.chartCutoff59 : TVReplacement.TestInput 1 → ℝ :=
  fun x => qBump59 (x (.inr 0))

open MatrixAudit09060510DerivativeReadback in
open Filter MeasureTheory Set Matrix in
open scoped BigOperators Matrix ComplexConjugate Topology ContDiff in
theorem MatrixAudit09060510DerivativeReadback.chartCutoffTest59 : ∃ D : ℝ, ∀ m : ℕ, D ≤ (Dim m:ℝ)^((1/4:ℝ)) →
    TVReplacement.SwapTest (Dim m) (1/4) chartCutoff59 (fun _ => (Dim m:ℝ)^((1/4:ℝ))) := by
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 => ℝ) (.inr 0)
  have hG : chartCutoff59 = (qBump59 : ℝ → ℝ) ∘ p := rfl
  have hBump : ContDiff ℝ ∞ (qBump59 : ℝ → ℝ) := qBump59.contDiff
  have hSmooth : ContDiff ℝ ∞ chartCutoff59 := hG.symm ▸ hBump.comp p.contDiff
  have hnorm : ‖p‖ ≤ 1 := by
    apply p.opNorm_le_bound zero_le_one
    intro x
    simpa only [p, ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm x (.inr 0)
  obtain ⟨D,hD,hBound⟩ := qBump59.hasCompactSupport.exists_bound_iteratedFDeriv hBump 5
  refine ⟨max 2 D, fun m hm => ⟨hSmooth.contDiffOn, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨j,hj⟩ := hx
    have hh : 2 ≤ x (.inr 0) := by
      rw [Fin.eq_zero j] at hj
      exact (le_max_left _ _).trans (hm.trans hj.le)
    exact qBump59.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact hh.trans (le_abs_self _))
  · intro r hr x axes hx
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (cutoffOrthantUnique 1)
      (hSmooth.of_le (by simp)).contDiffAt hx]
    have hOp : ‖iteratedFDeriv ℝ r chartCutoff59 x‖ ≤ D := by
      rw [hG,p.iteratedFDeriv_comp_right hBump x (by simp)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc
        _ ≤ D * ‖p‖^r := mul_le_mul_of_nonneg_right (hBound r hr (p x)) (by positivity)
        _ ≤ D := by
          have hp := pow_le_pow_left₀ (norm_nonneg _) hnorm r
          simpa using mul_le_mul_of_nonneg_left hp hD
    have hb := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ r chartCutoff59 x)
      (fun l => Pi.single (axes l) (1:ℝ))
    have hp : (∏ l : Fin r, ‖(Pi.single (axes l) 1 : TVReplacement.TestInput 1)‖) = 1 := by
      exact Finset.prod_eq_one (fun i _ => by rw [Pi.norm_single, norm_one])
    rw [hp,mul_one] at hb
    exact (by simpa only [Real.norm_eq_abs] using hb.trans (hOp.trans ((le_max_right _ _).trans hm)))

open MatrixAudit09060510DerivativeReadback in
open Filter MeasureTheory Set Matrix in
open scoped BigOperators Matrix ComplexConjugate Topology ContDiff in
set_option maxHeartbeats 600000 in
theorem MatrixAudit09060510DerivativeReadback.refute_printedLemma59OnChart : ¬ printedLemma59OnChart := by
  intro h
  obtain ⟨C,_,hC⟩ := h (1/4) (by norm_num)
  obtain ⟨B,_,N,hN⟩ := hC 1 (by norm_num) 0 (by norm_num)
  obtain ⟨D,hD⟩ := chartCutoffTest59
  let T := max 2 D
  have hT : 0 ≤ T := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left (2:ℝ) D)
  obtain ⟨t,ht⟩ := exists_nat_gt (max B (T^((1/4:ℝ)⁻¹)))
  let m := max N t
  have hm : t ≤ Dim m := by dsimp [Dim,m]; omega
  have hmN : N ≤ Dim m := by dsimp [Dim,m]; omega
  have hTL : T^((1/4:ℝ)⁻¹) ≤ (Dim m:ℝ) := (le_max_right _ _).trans ht.le |>.trans (by exact_mod_cast hm)
  have hTR := Real.rpow_le_rpow (show 0 ≤ T^((1/4:ℝ)⁻¹) by positivity) hTL (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_mul hT, show (1/4:ℝ)⁻¹*(1/4)=1 by norm_num, Real.rpow_one] at hTR
  have hmD : D ≤ (Dim m:ℝ)^((1/4:ℝ)) := (le_max_right _ _).trans hTR
  have hε2 : 2 ≤ (Dim m:ℝ)^((1/4:ℝ)) := (le_max_left _ _).trans hTR
  have hmB : B < (Dim m:ℝ) := (le_max_left _ _).trans_lt ht |>.trans_le (by exact_mod_cast hm)
  have hz : ball59 m (1/4) 0 := by simp [ball59]; positivity
  let idx : Fin 1 → Fin (Dim m) := fun _ => 0
  have hidx : StrictMono idx := by intro i j hij; exact (Fin.not_lt_zero i (Fin.eq_zero j ▸ hij)).elim
  have hQ0 : 0 ≤ q59 (m := m) (lamEx59 m 0) := by dsimp [q59]; positivity
  have hF : chartCutoff59 (spectralTestInput59 (lamEx59 m) idx 0) = 1 := by
    change qBump59 (q59 (m := m) (lamEx59 m 0)) = 1
    apply qBump59.one_of_mem_closedBall
    simpa [qBump59,Real.dist_eq,abs_of_nonneg hQ0] using qEx59_small m
  have hbad := (hN m hmN (AEx59 m) (eEx59 m) (eEx59 m) (lamEx59 m) (fun _ => 1)
    idx chartCutoff59 hidx (witnessChart59 m (by norm_num) C hε2) (hD m hmD)
    ⟨0,hz,by rw [hF]; norm_num⟩ 0 hz 0).1
  rw [grad59_zero] at hbad
  change |lamEx59 m 0 0| ≤ _ at hbad
  rw [lamEx59_zero, abs_of_nonneg (Nat.cast_nonneg _)] at hbad
  linarith only [hmB, show (Dim m:ℝ) ≤ B by simpa using hbad]





open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
noncomputable def TVTechnicalPropagation.regularizedGap {d : ℕ} (A : HMatrix d) (n₀ i l : ℕ) (C₁ : ℝ) : ℝ :=
  sInf {q | ∃ p r : Fin d, p.val+1 ≤ i-l ∧ i ≤ r.val+1 ∧
    q = (eigenvalue A r-eigenvalue A p) /
      (min ((r.val : ℝ)-p.val) ((Real.log n₀)^C₁))^((Real.log n₀)^(0.9 : ℝ))}

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.upperLeft {n : ℕ} (A : HMatrix (n+1)) : HMatrix n :=
  ⟨A.val.submatrix Fin.castSucc Fin.castSucc, A.property.submatrix _⟩

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.lastColumn {n : ℕ} (A : HMatrix (n+1)) : Fin n → ℂ :=
  fun j => A.val j.castSucc (Fin.last n)

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.eigenbasisFor {n : ℕ} (A : HMatrix n) (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    A.val = U * diagonal (fun i => (eigenvalue A i : ℂ)) * Uᴴ

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
noncomputable def TVTechnicalPropagation.basisInnerSquared {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (X : Fin n → ℂ) (j : Fin n) : ℝ :=
  ‖∑ v, conj (U v j) * X v‖ ^ 2

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.indexIn {n : ℕ} (j : Fin n) (a b : ℝ) : Prop := a ≤ (j.val+1 : ℝ) ∧ (j.val+1 : ℝ) ≤ b

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.eventI {n : ℕ} (A : HMatrix (n+1)) (δ C₁ : ℝ) : Prop :=
  ∃ a b : Fin (n+1), a < b ∧ (Real.log n)^(C₁/2) ≤ (b.val:ℝ)-a.val ∧
    |eigenvalue A b-eigenvalue A a| ≤ δ^(1/4:ℝ) * Real.exp ((Real.log n)^(0.95:ℝ)) *
      ((b.val:ℝ)-a.val)

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.eventII {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (X : Fin n → ℂ)
    (i₀ l : ℕ) (eps C₁ m : ℝ) : Prop :=
  ∃ a b : Fin n, indexIn a (eps*n/2) (i₀-l:ℕ) ∧ indexIn b i₀ ((1-eps/2)*n) ∧
    a < b ∧ ((b.val:ℝ)-a.val) ≤ (Real.log n)^(C₁/2) ∧
    (∑ j ∈ Finset.Ico a b, basisInnerSquared U X j) ≤
      (n:ℝ)*((b.val:ℝ)-a.val) / ((2:ℝ)^(m/2) * (Real.log n)^(0.01:ℝ))

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.eventIII {n : ℕ} (ζ : ℂ) : Prop := (n:ℝ)^(0.4:ℝ) ≤ ‖ζ‖

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.eventIV {n : ℕ} (A : HMatrix (n+1)) (δ : ℝ) : Prop :=
  ∃ j : Fin (n+1), (n:ℝ)*Real.exp (-((Real.log n)^(0.95:ℝ))) / Real.sqrt δ ≤ |eigenvalue A j|

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.eventV {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (X : Fin n → ℂ) (eps δ : ℝ) : Prop :=
  ∃ j : Fin n, indexIn j (eps*n/10) ((1-eps/10)*n) ∧
    (n:ℝ)*Real.exp (-((Real.log n)^(0.96:ℝ))) / Real.sqrt δ ≤ basisInnerSquared U X j

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.eventVI {n : ℕ} (X : Fin n → ℂ) (δ : ℝ) : Prop :=
  (n:ℝ)^2*Real.exp (-((Real.log n)^(0.96:ℝ))) / Real.sqrt δ ≤ ∑ j, ‖X j‖^2

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.eventVII {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (X : Fin n → ℂ) (i₀ : ℕ)
    (eps C₁ m : ℝ) : Prop :=
  ∃ j : Fin n, indexIn j (eps*n/10) ((1-eps/10)*n) ∧
    |(j.val+1:ℝ)-i₀| ≤ (Real.log n)^C₁ ∧
    (2:ℝ)^(m/2)*(n:ℝ)*(Real.log n)^(0.8:ℝ) ≤ basisInnerSquared U X j

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.transitionRange (n₀ n i₀ l : ℕ) (eps : ℝ) : Prop :=
  (n₀:ℝ)/2 ≤ n ∧ n < n₀ ∧ 1 ≤ l ∧ (l:ℝ) ≤ eps*n/10 ∧
  eps*n₀ ≤ (i₀:ℝ) ∧ (i₀:ℝ) ≤ (1-eps)*n₀ ∧ 1 ≤ i₀-(l+1) ∧ i₀ ≤ n

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.genericTransition {n : ℕ} (A : HMatrix (n+1)) : Prop :=
  StrictMono (eigenvalue A) ∧ StrictMono (eigenvalue (upperLeft A)) ∧
    ∀ i j, eigenvalue A i ≠ eigenvalue (upperLeft A) j

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.backwardPropagation51 (generic : Bool) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ Cmin > (1 : ℝ), ∀ C₁ ≥ Cmin, ∃ N : ℕ, ∀ n₀ ≥ N,
    ∀ n i₀ l : ℕ, transitionRange n₀ n i₀ l eps →
    ∀ (A : HMatrix (n+1)) (U : Matrix (Fin n) (Fin n) ℂ) (ζ : ℂ) (m δ : ℝ),
      eigenbasisFor (upperLeft A) U →
      A.val (Fin.last n) (Fin.last n) = Real.sqrt n • ζ →
      (generic = true → genericTransition A) →
      0 < δ → δ ≤ 1 → 0 ≤ m → (2:ℝ)^m ≤ δ^(-1/2:ℝ) →
      regularizedGap A n₀ i₀ l C₁ ≤ δ →
      (2:ℝ)^m * regularizedGap A n₀ i₀ l C₁ ≤ regularizedGap (upperLeft A) n₀ i₀ (l+1) C₁ →
      eventI A δ C₁ ∨ eventII U (lastColumn A) i₀ l eps C₁ m ∨ eventIII (n:=n) ζ ∨
      eventIV A δ ∨ eventV U (lastColumn A) eps δ ∨ eventVI (lastColumn A) δ ∨
      eventVII U (lastColumn A) i₀ eps C₁ m


open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.printedLemma51 : Prop := backwardPropagation51 true

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.lemma51WithoutGenericReduction : Prop := backwardPropagation51 false

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.delocalizedBasis {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (eps C' : ℝ) : Prop :=
  ∀ j : Fin n, indexIn j (eps*n/2) ((1-eps/2)*n) → ∀ p : Fin n,
    ‖U p j‖ ≤ (n:ℝ)^(-1/2:ℝ)*(Real.log n)^C'


open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
noncomputable def TVTechnicalPropagation.transitionFine {n : ℕ} (M : HMatrix (n+1)) : HMatrix (n+1) :=
  ⟨(Real.sqrt n : ℝ) • M.val, M.property.smul (isSelfAdjoint_iff.mpr (star_trivial _))⟩

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
def TVTechnicalPropagation.printedProposition53 : Prop :=
  ∀ eps C Ctail : ℝ, 0 < eps → 0 < C → 0 < Ctail →
  ∃ Cmin > (1 : ℝ), ∀ C₁ ≥ Cmin,
  ∃ κmax > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κmax →
  ∃ C' > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ a > (0 : ℝ), ∃ B > (0 : ℝ),
    ∀ b > (0 : ℝ), ∃ B' > (0 : ℝ), ∃ N : ℕ, ∀ n₀ ≥ N,
    ∀ n i₀ l : ℕ, transitionRange n₀ n i₀ l eps →
    ∀ (m : ℝ), 0 ≤ m →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → HMatrix (n+1))
      (U : Ω → Matrix (Fin n) (Fin n) ℂ),
      C0 P M C Ctail → UniformBoundedAtoms P M ((Real.log (n+1))^(C+1)) →
      (∀ ω, eigenbasisFor (upperLeft (transitionFine (M ω))) (U ω)) →
      let δ := (n₀:ℝ)^(-κ)
      let A := fun ω => transitionFine (M ω)
      let X := fun ω => lastColumn (A ω)
      (P.real {ω | eventI (A ω) δ C₁ ∨ eventIII (n:=n) ((M ω).val (Fin.last n) (Fin.last n)) ∨
        eventIV (A ω) δ ∨ eventV (U ω) (X ω) eps δ ∨ eventVI (X ω) δ} ≤ B*(n:ℝ)^(-a)) ∧
      (P.real {ω | ¬ delocalizedBasis (U ω) eps C'} ≤ B'*(n:ℝ)^(-b)) ∧
      ∀ (minor : HMatrix n) (basis : Matrix (Fin n) (Fin n) ℂ),
        eigenbasisFor minor basis → delocalizedBasis basis eps C' →
        let condII := P.real {ω | eventII basis (X ω) i₀ l eps C₁ m}
        let condVII := P.real {ω | eventVII basis (X ω) i₀ eps C₁ m}
        max condII condVII ≤ (2:ℝ)^(-κ*m)+(n:ℝ)^(-κ) ∧
        (C₂ ≤ (l:ℝ) → max condII condVII ≤ (2:ℝ)^(-κ*m)*(Real.log n)^(-2*C₁)+(n:ℝ)^(-κ))




open TVTechnicalPropagation in
open Filter Set TVRandomMatrices in
open scoped Asymptotics Topology in
theorem TVTechnicalPropagation.regularizedGap_attained {d : ℕ} (A : HMatrix d) (n₀ i l : ℕ) (C₁ : ℝ)
    (hLeft : 1 ≤ i-l) (hRight : i ≤ d) :
    ∃ p r : Fin d, p.val+1 ≤ i-l ∧ i ≤ r.val+1 ∧
      regularizedGap A n₀ i l C₁ = (eigenvalue A r-eigenvalue A p) /
        (min ((r.val : ℝ)-p.val) ((Real.log n₀)^C₁))^((Real.log n₀)^(0.9 : ℝ)) := by
  classical
  let gap := fun (pr : Fin d × Fin d) => (eigenvalue A pr.2 - eigenvalue A pr.1) /
      (min ((pr.2.val:ℝ)-pr.1.val) ((Real.log n₀)^C₁))^((Real.log n₀)^(0.9 : ℝ))
  let matched := {pr : Fin d × Fin d | pr.1.val+1 ≤ i-l ∧ i ≤ pr.2.val+1}
  have hset : {q | ∃ p r : Fin d, p.val+1 ≤ i-l ∧ i ≤ r.val+1 ∧
      q = (eigenvalue A r-eigenvalue A p) /
       (min ((r.val : ℝ)-p.val) ((Real.log n₀)^C₁))^((Real.log n₀)^(0.9 : ℝ))} = gap '' matched := by
    ext q
    constructor
    · rintro ⟨p,r,hp,hr,hq⟩
      exact ⟨(p,r),⟨hp,hr⟩,hq.symm⟩
    · rintro ⟨⟨p,r⟩, ⟨hp,hr⟩, rfl⟩
      exact ⟨p,r,hp,hr,rfl⟩
  have hfinite : (gap '' matched).Finite := (Set.toFinite matched).image gap
  let p : Fin d := ⟨0,by omega⟩
  let r : Fin d := ⟨i-1,by omega⟩
  have hnon : (gap '' matched).Nonempty :=
    ⟨gap (p,r), (p,r), ⟨hLeft, by dsimp [r]; omega⟩, rfl⟩
  have hm := hfinite.isClosed.csInf_mem hnon hfinite.bddBelow
  rw [← hset] at hm
  exact hm

open TVTechnicalPropagation in
open Filter Set TVRandomMatrices in
open scoped Asymptotics Topology in
theorem TVTechnicalPropagation.logCapEventually51 (C₁ : ℝ) (hC : 0 < C₁) :
    ∃ N : ℕ, ∀ n₀ ≥ N, ∀ n : ℕ, (n₀:ℝ)/2 ≤ n →
      ((Real.log n₀)^C₁)^((Real.log n₀)^(0.9 : ℝ)) ≤
        Real.exp ((Real.log n)^(0.95 : ℝ)) := by
  have lo := (isLittleO_log_rpow_atTop (show 0 < (0.05 : ℝ) by norm_num)).comp_tendsto
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have he := lo.bound (c := (2*C₁)⁻¹) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨max N 4, fun n₀ hn₀ n hhalf => ?_⟩
  have hn04 : 4 ≤ n₀ := (le_max_right N 4).trans hn₀
  have hn2 : (2:ℝ) ≤ n := by linarith [show (4:ℝ) ≤ n₀ by exact_mod_cast hn04]
  have hL0 : 0 < Real.log (n₀:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n₀ by omega))
  have hL : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have hA := hN n₀ ((le_max_left N 4).trans hn₀)
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hA
  have hSmall : Real.log (Real.log (n₀:ℝ)) ≤ (2*C₁)⁻¹ * (Real.log (n₀:ℝ))^(0.05:ℝ) :=
    (le_abs_self _).trans hA
  have hn0n : (n₀:ℝ) ≤ (n:ℝ)^2 := by
    nlinarith only [hhalf, mul_nonneg (show (0:ℝ) ≤ n by positivity) (sub_nonneg.mpr hn2)]
  have hLogs : Real.log (n₀:ℝ) ≤ 2*Real.log (n:ℝ) := by
    have h := Real.log_le_log (show (0:ℝ) < n₀ by positivity) hn0n
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have hRat : (Real.log (n₀:ℝ))^(0.95:ℝ) ≤ 2*(Real.log (n:ℝ))^(0.95:ℝ) := by
    apply (Real.rpow_le_rpow hL0.le hLogs (by norm_num : 0 ≤ (0.95:ℝ))).trans
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hL.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nth_rewrite 2 [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hPow : (Real.log (n₀:ℝ))^(0.9:ℝ) * (Real.log (n₀:ℝ))^(0.05:ℝ) =
      (Real.log (n₀:ℝ))^(0.95:ℝ) := by rw [← Real.rpow_add hL0]; norm_num
  rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hL0 _), Real.log_rpow hL0]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (C₁*((2*C₁)⁻¹*(Real.log (n₀:ℝ))^(0.05:ℝ))) * (Real.log (n₀:ℝ))^(0.9:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall hC.le) (by positivity)
    _ = (1/2:ℝ)*(Real.log (n₀:ℝ))^(0.95:ℝ) := by
      rw [← hPow]
      field_simp
    _ ≤ (Real.log (n:ℝ))^(0.95:ℝ) := by linarith only [hRat]


open TVTechnicalPropagation in
open Filter Set TVRandomMatrices in
open scoped Asymptotics Topology in
theorem TVTechnicalPropagation.eventI_of_wide_gap_minimizer {C₁ : ℝ} (hC : 0 < C₁) :
    ∃ N : ℕ, ∀ n₀ ≥ N, ∀ (n i l : ℕ) (A : HMatrix (n+1)) (δ : ℝ),
      (n₀:ℝ)/2 ≤ n → 0 < δ → δ ≤ 1 → regularizedGap A n₀ i l C₁ ≤ δ →
      (∃ p r : Fin (n+1), p < r ∧ p.val+1 ≤ i-l ∧ i ≤ r.val+1 ∧
        regularizedGap A n₀ i l C₁ = (eigenvalue A r-eigenvalue A p) /
          (min ((r.val : ℝ)-p.val) ((Real.log n₀)^C₁))^((Real.log n₀)^(0.9 : ℝ)) ∧
        (Real.log n)^(C₁/2) ≤ (r.val : ℝ)-p.val) → eventI A δ C₁ := by
  obtain ⟨N,hN⟩ := logCapEventually51 C₁ hC
  refine ⟨max N 4, ?_⟩
  intro n₀ hn₀ n i l A δ hHalf hδ hδ₁ hGap hWide
  obtain ⟨p,r,hpr,_,_,hEq,hWidth⟩ := hWide
  have hm : 0 < (r.val : ℝ)-p.val := sub_pos.mpr (by exact_mod_cast hpr)
  have hm₁ : (1:ℝ) ≤ (r.val : ℝ)-p.val := by
    have h : p.val+1 ≤ r.val := Nat.succ_le_of_lt hpr
    have := (by exact_mod_cast h : (p.val:ℝ)+1 ≤ r.val)
    linarith
  have hLog : 0 < Real.log (n₀:ℝ) := Real.log_pos (by
    have h := (le_max_right N 4).trans hn₀
    exact_mod_cast (show 1 < n₀ by omega))
  let D := (min ((r.val : ℝ)-p.val) ((Real.log n₀)^C₁))^((Real.log n₀)^(0.9 : ℝ))
  have hD : 0 < D := Real.rpow_pos_of_pos (lt_min hm (Real.rpow_pos_of_pos hLog _)) _
  have hDL : D ≤ Real.exp ((Real.log n)^(0.95 : ℝ)) :=
    (Real.rpow_le_rpow (le_of_lt (lt_min hm (Real.rpow_pos_of_pos hLog _))) (min_le_right _ _)
      (Real.rpow_nonneg hLog.le _)).trans (hN n₀ ((le_max_left N 4).trans hn₀) n hHalf)
  have hMon : Monotone (eigenvalue A) := by
    intro x y hxy
    exact A.property.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hxy)
  have hGap' : eigenvalue A r-eigenvalue A p ≤ δ*D := by
    rw [hEq] at hGap
    exact (div_le_iff₀ hD).mp hGap
  have he : δ ≤ δ^(1/4:ℝ) := by
    nth_rewrite 1 [← Real.rpow_one δ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by norm_num)
  refine ⟨p,r,hpr,hWidth,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (hMon hpr.le))]
  calc
    _ ≤ δ*D := hGap'
    _ ≤ δ^(1/4:ℝ) * Real.exp ((Real.log n)^(0.95:ℝ)) :=
      mul_le_mul he hDL hD.le (Real.rpow_nonneg hδ.le _)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hm₁


open TVTechnicalPropagation in
open Filter Set TVRandomMatrices in
open scoped Asymptotics Topology in
theorem TVTechnicalPropagation.gapPropagationRatioImpossible51 (q α p s : ℝ)
    (hq : 1 ≤ q) (hα : 0 < α) (hp : 1 ≤ p) (hs : s < p) :
    ¬ q*(1+α)^p ≤ 1+q*α*s := by
  have hp' : 1 + p*α ≤ (1+α)^p := by
    simpa only [mul_comm] using one_add_mul_self_le_rpow_one_add
      (show -1 ≤ α by linarith) hp
  have hq' : 0 < q := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hp' hq'.le
  have hstrict := mul_lt_mul_of_pos_left hs (mul_pos hq' hα)
  intro h
  nlinarith only [h,hscaled,hstrict,hq]




open TVTechnicalPropagation in
open Matrix TVRandomMatrices MatrixSpectralReadback09060510 in
open scoped InnerProductSpace in
theorem TVTechnicalPropagation.ordered_eigenvalue_of_eigenvector51 {n : ℕ} (A : HMatrix n)
    (t : ℝ) (v : EuclideanSpace ℂ (Fin n)) (hv : v ≠ 0)
    (h : A.val *ᵥ ⇑v = (t : ℂ) • ⇑v) :
    ∃ j : Fin n, eigenvalue A j = t := by
  have hh : A.val.toEuclideanLin v = (t:ℂ) • v := by
    change WithLp.toLp 2 (A.val *ᵥ ⇑v) = _
    rw [h]
    rfl
  have hs : (t:ℂ) ∈ spectrum ℂ A.val := by
    rw [← Matrix.spectrum_toLpLin 2]
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector A.val.toEuclideanLin (t:ℂ) v from
        ⟨Module.End.mem_eigenspace_iff.mpr hh,hv⟩)).mem_spectrum
  rw [A.property.spectrum_eq_image_range] at hs
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := hs
  let r := (TVTechnicalDerivatives.orderedIndexEquiv n).symm j
  have hEq : TVTechnicalDerivatives.orderedIndexEquiv n r = j := Equiv.apply_symm_apply _ _
  refine ⟨r,?_⟩
  rw [← TVTechnicalDerivatives.eigenvalue_equiv_order A r,hEq]
  exact Complex.ofReal_inj.mp hj

open TVTechnicalPropagation in
open Matrix TVRandomMatrices MatrixSpectralReadback09060510 in
open scoped InnerProductSpace in
theorem TVTechnicalPropagation.gap_nonorthogonal_of_disjoint51 {n : ℕ} (A : HMatrix (n+1))
    (hd : ∀ i j, eigenvalue A i ≠ eigenvalue (upperLeft A) j) :
    nonorthogonalToEveryEigenvector (topMinor A.val) (truncatedLastCol A.val) := by
  intro t v hv hEig hOrth
  let w : EuclideanSpace ℂ (Fin (n+1)) := WithLp.toLp 2 (fun i => Fin.lastCases 0 (fun j => v j) i)
  have hw : w ≠ 0 := by
    intro h0
    apply hv
    ext j
    have hh := congrArg (fun a : EuclideanSpace ℂ (Fin (n+1)) => a j.castSucc) h0
    simpa [w] using hh
  have hFull : A.val *ᵥ ⇑w = (t:ℂ) • ⇑w := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hXv : ⟪truncatedLastCol A.val,v⟫_ℂ = 0 := by
        rw [← inner_conj_symm,hOrth]
        simp
      have hconj (j : Fin n) : star (A.val j.castSucc (Fin.last n)) =
          A.val (Fin.last n) j.castSucc := A.property.apply (Fin.last n) j.castSucc
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct] at hXv
      have hSum : (∑ j : Fin n, A.val (Fin.last n) j.castSucc * v j) = 0 := by
        change (∑ j : Fin n, v j * star (A.val j.castSucc (Fin.last n))) = 0 at hXv
        simpa only [hconj,mul_comm (v _)] using hXv
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,w] using hSum
    · have hh := congrFun hEig j
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,w,topMinor,Matrix.submatrix] using hh
  obtain ⟨i,hi⟩ := ordered_eigenvalue_of_eigenvector51 A t w hw hFull
  obtain ⟨j,hj⟩ := ordered_eigenvalue_of_eigenvector51 (upperLeft A) t v hv hEig
  exact hd i j (hi.trans hj.symm)

open TVTechnicalPropagation in
open Matrix TVRandomMatrices MatrixSpectralReadback09060510 in
open scoped InnerProductSpace in
theorem TVTechnicalPropagation.existsBasisOfUnitary51 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hUₗ : Uᴴ * U = 1) : ∃ basis : SpectralBasis n, ∀ j k, basis j k = U k j := by
  classical
  let V (j : Fin n) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun k => U k j)
  have hOrtho : Orthonormal ℂ V := by
    rw [orthonormal_iff_ite]
    intro j k
    have h := congrFun (congrFun hUₗ j) k
    simpa [V,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Matrix.mul_apply,
      Matrix.one_apply,mul_comm] using h
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range V) := by
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hOrtho.linearIndependent,finrank_euclideanSpace]
  let basis : SpectralBasis n := OrthonormalBasis.mk hOrtho hspan
  refine ⟨basis,?_⟩
  intro j k
  change (OrthonormalBasis.mk hOrtho hspan) j k = _
  rw [OrthonormalBasis.coe_mk]

open TVTechnicalPropagation in
open Matrix TVRandomMatrices MatrixSpectralReadback09060510 in
open scoped InnerProductSpace in
theorem TVTechnicalPropagation.basisRecognition51 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (basis : SpectralBasis n) (hCol : ∀ j k, basis j k = U k j) (X : Fin n → ℂ) (j : Fin n) :
    ‖⟪basis j,(WithLp.toLp 2 X : EuclideanSpace ℂ (Fin n))⟫_ℂ‖^2 = basisInnerSquared U X j := by
  rw [basisInnerSquared]
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  change X k * star (basis j k) = star (U k j) * X k
  rw [hCol,mul_comm]

open TVTechnicalPropagation in
open Matrix TVRandomMatrices MatrixSpectralReadback09060510 in
open scoped InnerProductSpace in
theorem TVTechnicalPropagation.basisParseval51 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hUₗ : Uᴴ * U = 1)
    (X : Fin n → ℂ) : (∑ j, basisInnerSquared U X j) = ∑ j, ‖X j‖^2 := by
  obtain ⟨basis,hCol⟩ := existsBasisOfUnitary51 U hUₗ
  simp_rw [← basisRecognition51 U basis hCol X]
  rw [basis.sum_sq_norm_inner_right]
  exact EuclideanSpace.norm_sq_eq (WithLp.toLp 2 X)


open TVTechnicalPropagation in
open Matrix TVRandomMatrices MatrixSpectralReadback09060510 in
open scoped InnerProductSpace in
set_option maxHeartbeats 900000 in
theorem TVTechnicalPropagation.secularSum51 {n : ℕ} (A : HMatrix (n+1)) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : eigenbasisFor (upperLeft A) U)
    (hd : ∀ i j, eigenvalue A i ≠ eigenvalue (upperLeft A) j) (i : Fin (n+1)) :
    (∑ j, basisInnerSquared U (lastColumn A) j /
      (eigenvalue (upperLeft A) j - eigenvalue A i)) =
      (A.val (Fin.last n) (Fin.last n)).re - eigenvalue A i := by
  classical
  obtain ⟨hUₗ,_,hUeq⟩ := hU
  obtain ⟨basis,hCol⟩ := existsBasisOfUnitary51 U hUₗ
  have he : (upperLeft A).val * U = U * diagonal (fun j => (eigenvalue (upperLeft A) j : ℂ)) := by
    rw [hUeq,mul_assoc _ (Uᴴ),hUₗ,mul_one]
  have hBasis : basisEigenvectors (upperLeft A).property basis := by
    intro j
    change (upperLeft A).val *ᵥ ⇑(basis j) =
      ((increasingEigenvalue (upperLeft A).property j : ℝ) : ℂ) • ⇑(basis j)
    rw [TVTechnicalDerivatives.increasingEigenvalue_eq_ordered]
    ext k
    have he' := congrFun (congrFun he k) j
    rw [Matrix.mul_diagonal] at he'
    simpa only [topMinor,upperLeft,Matrix.mulVec,dotProduct,Matrix.mul_apply,
      Pi.smul_apply,smul_eq_mul,hCol,mul_comm] using he'
  have hWeight (j : Fin n) :
      ‖⟪basis j,truncatedLastCol A.val⟫_ℂ‖^2 = basisInnerSquared U (lastColumn A) j :=
    basisRecognition51 U basis hCol (lastColumn A) j
  obtain ⟨_,hEq⟩ := prove_printedLemma40AllEigenvectors n A.val A.property
    (upperLeft A).property basis hBasis (gap_nonorthogonal_of_disjoint51 A hd) i
  change (∑ j, ‖⟪basis j,truncatedLastCol A.val⟫_ℂ‖^2 /
      (increasingEigenvalue (upperLeft A).property j-increasingEigenvalue A.property i)) =
      (A.val (Fin.last n) (Fin.last n)).re-increasingEigenvalue A.property i at hEq
  simpa only [hWeight,TVTechnicalDerivatives.increasingEigenvalue_eq_ordered] using hEq




open TVTechnicalPropagation in
open Matrix TVRandomMatrices MatrixSpectralReadback09060510 in
def TVTechnicalPropagation.zeroExtend51 (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ) where
  toFun x := fun i => Fin.lastCases 0 x i
  map_add' x y := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  map_smul' a x := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp

open TVTechnicalPropagation in
open Matrix TVRandomMatrices MatrixSpectralReadback09060510 in
theorem TVTechnicalPropagation.zeroExtend51_injective (n : ℕ) : Function.Injective (zeroExtend51 n) := by
  intro x y h
  funext j
  simpa [zeroExtend51] using congrFun h j.castSucc

open TVTechnicalPropagation in
open Matrix TVRandomMatrices MatrixSpectralReadback09060510 in
theorem TVTechnicalPropagation.zeroExtend51_rank {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ (V.map (zeroExtend51 n)) = Module.finrank ℂ V := by
  let F := (zeroExtend51 n).comp V.subtype
  have hF : Function.Injective F := (zeroExtend51_injective n).comp Subtype.val_injective
  have hMap : LinearMap.range F = V.map (zeroExtend51 n) := by
    dsimp [F]
    rw [LinearMap.range_comp,Submodule.range_subtype]
  rw [← hMap]
  exact (LinearEquiv.ofInjective F hF).finrank_eq.symm

open TVTechnicalPropagation in
open Matrix TVRandomMatrices MatrixSpectralReadback09060510 in
theorem TVTechnicalPropagation.zeroExtend51_mass {n : ℕ} (x : Fin n → ℂ) :
    spectralMass (zeroExtend51 n x) = spectralMass x := by
  simp [spectralMass,zeroExtend51,Fin.sum_univ_castSucc]

open TVTechnicalPropagation in
open Matrix TVRandomMatrices MatrixSpectralReadback09060510 in
theorem TVTechnicalPropagation.zeroExtend51_quadratic {n : ℕ} (A : HMatrix (n+1)) (x : Fin n → ℂ) :
    spectralQuadratic A.val (zeroExtend51 n x) = spectralQuadratic (upperLeft A).val x := by
  simp [spectralQuadratic,zeroExtend51,Fin.sum_univ_castSucc,dotProduct,
    Matrix.mulVec,upperLeft,Matrix.submatrix]

open TVTechnicalPropagation in
open Matrix TVRandomMatrices MatrixSpectralReadback09060510 in
theorem TVTechnicalPropagation.gapInterlaces51 {n : ℕ} (A : HMatrix (n+1)) (j : Fin n) :
    eigenvalue A j.castSucc ≤ eigenvalue (upperLeft A) j ∧
      eigenvalue (upperLeft A) j ≤ eigenvalue A j.succ := by
  obtain ⟨leftMinor,rightMinor,hLMdim,hRMdim,hLM,hRM⟩ := eigenvalueBands (upperLeft A).property j
  obtain ⟨_,rightFull,_,hRFdim,_,hRF⟩ := eigenvalueBands A.property j.castSucc
  obtain ⟨leftFull,_,hLFdim,_,hLF,_⟩ := eigenvalueBands A.property j.succ
  have hLdim : n+1 < Module.finrank ℂ (leftMinor.map (zeroExtend51 n)) + Module.finrank ℂ rightFull := by
    rw [zeroExtend51_rank,hLMdim,hRFdim]
    have := j.isLt
    simp only [Fin.val_castSucc]
    omega
  have hRdim : n+1 < Module.finrank ℂ (rightMinor.map (zeroExtend51 n)) + Module.finrank ℂ leftFull := by
    rw [zeroExtend51_rank,hRMdim,hLFdim]
    have := j.isLt
    simp only [Fin.val_succ]
    omega
  obtain ⟨x,hxmin,hxfull,hx₀⟩ := subspaceIntersection _ _ hLdim
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hxmin
  obtain ⟨y,hymin,hyfull,hy₀⟩ := subspaceIntersection _ _ hRdim
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hymin
  have hu₀ : u ≠ 0 := fun h => hx₀ (by simp [h])
  have hv₀ : v ≠ 0 := fun h => hy₀ (by simp [h])
  have ha := hRF _ hxfull
  have hb := hLM _ hu
  have hc := hRM _ hv
  have hd := hLF _ hyfull
  rw [zeroExtend51_mass,zeroExtend51_quadratic] at ha hd
  simp only [TVTechnicalDerivatives.increasingEigenvalue_eq_ordered] at ha hb hc hd
  exact ⟨le_of_mul_le_mul_right (ha.trans hb) (spectralMass_pos hu₀),
    le_of_mul_le_mul_right (hc.trans hd) (spectralMass_pos hv₀)⟩


open TVTechnicalPropagation in
open Matrix TVRandomMatrices MatrixSpectralReadback09060510 in
theorem TVTechnicalPropagation.gapStrictInterlaces51 {n : ℕ} (A : HMatrix (n+1))
    (h : ∀ i j, eigenvalue A i ≠ eigenvalue (upperLeft A) j) (j : Fin n) :
    eigenvalue A j.castSucc < eigenvalue (upperLeft A) j ∧
      eigenvalue (upperLeft A) j < eigenvalue A j.succ := by
  obtain ⟨h₁,h₂⟩ := gapInterlaces51 A j
  exact ⟨lt_of_le_of_ne h₁ (h _ _),lt_of_le_of_ne h₂ (Ne.symm (h _ _))⟩




open TVTechnicalPropagation in
open TVRandomMatrices in
theorem TVTechnicalPropagation.regularizedGap_le_candidate51 {n : ℕ} (A : HMatrix n)
    (n₀ i l : ℕ) (C₁ : ℝ) (p r : Fin n)
    (hp : p.val+1 ≤ i-l) (hr : i ≤ r.val+1) :
    regularizedGap A n₀ i l C₁ ≤ (eigenvalue A r-eigenvalue A p) /
      (min ((r.val : ℝ)-p.val) ((Real.log n₀)^C₁))^((Real.log n₀)^(0.9:ℝ)) := by
  unfold regularizedGap
  refine csInf_le ?_ ?_
  · refine ⟨0,?_⟩
    rintro x ⟨a,b,ha,hb,rfl⟩
    have hl : a ≤ b := show a.val ≤ b.val by omega
    have hMon : eigenvalue A a ≤ eigenvalue A b :=
      A.property.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hl)
    apply div_nonneg (sub_nonneg.mpr hMon)
    exact Real.rpow_nonneg (le_min (sub_nonneg.mpr (by exact_mod_cast hl))
      (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)) _
  · exact ⟨p,r,hp,hr,rfl⟩


open TVTechnicalPropagation in
open TVRandomMatrices in
theorem TVTechnicalPropagation.gapEndAlgebra51 {n : ℕ} (A : HMatrix (n+1)) (n₀ i l : ℕ) (C₁ Q : ℝ)
    (p r : Fin (n+1)) (a b : Fin n)
    (hpr : p < r) (hp : p.val+1 ≤ i-l) (hr : i ≤ r.val+1)
    (ha : a.val < p.val) (hb : r.val ≤ b.val)
    (hFullPos : 0 < eigenvalue A r - eigenvalue A p)
    (hSpan : ((b.val:ℝ)-a.val) ≤ (Real.log n₀)^C₁)
    (hFull : regularizedGap A n₀ i l C₁ = (eigenvalue A r-eigenvalue A p) /
      (min ((r.val : ℝ)-p.val) ((Real.log n₀)^C₁))^((Real.log n₀)^(0.9:ℝ)))
    (hLeft : eigenvalue A p - eigenvalue (upperLeft A) a ≤
      Q * (eigenvalue A r - eigenvalue A p) *
        (((p.val:ℝ)-a.val)/((r.val:ℝ)-p.val)) * (Real.log n)^(0.83:ℝ))
    (hRight : eigenvalue (upperLeft A) b - eigenvalue A r ≤
      Q * (eigenvalue A r - eigenvalue A p) *
        (((b.val:ℝ)-r.val+1)/((r.val:ℝ)-p.val)) * (Real.log n)^(0.83:ℝ))
    (hx : 0 < Real.log (n:ℝ)) (hFactor : 2 ≤ (Real.log n)^(0.01:ℝ))
    (hPow : 1 ≤ (Real.log n₀)^(0.9:ℝ))
    (hStrict : (Real.log n)^(0.84:ℝ) < (Real.log n₀)^(0.9:ℝ))
    (hQ : 1 ≤ Q) :
    ¬ Q*regularizedGap A n₀ i l C₁ ≤ regularizedGap (upperLeft A) n₀ i (l+1) C₁ := by
  let L := eigenvalue A r-eigenvalue A p
  let D : ℝ := (r.val:ℝ)-p.val
  let S : ℝ := (b.val:ℝ)-a.val
  let α := (S-D)/D
  let w := (Real.log n₀)^(0.9:ℝ)
  let x := Real.log (n:ℝ)
  have hD : 0 < D := sub_pos.mpr (by exact_mod_cast hpr)
  have hL : 0 < L := hFullPos
  have hLeftRank : (1:ℝ) ≤ (p.val:ℝ)-a.val := by
    have hh : (a.val:ℝ)+1 ≤ p.val := by exact_mod_cast Nat.succ_le_of_lt ha
    linarith only [hh]
  have hRightRank : (0:ℝ) ≤ (b.val:ℝ)-r.val := sub_nonneg.mpr (by exact_mod_cast hb)
  have hLen : 1 ≤ S-D := by dsimp [S,D]; linarith [hLeftRank,hRightRank]
  have hDle : D ≤ S := by linarith [hLen]
  have hS : S = (1+α)*D := by
    dsimp [α]
    rw [add_mul,one_mul,div_mul_cancel₀ _ hD.ne']
    ring
  have hα : 0 < α := div_pos (by linarith only [hLen]) hD
  have hSpow : S^w = (1+α)^w*D^w := by
    rw [hS,Real.mul_rpow (by positivity : 0 ≤ 1+α) hD.le]
  have hDpow : 0 < D^w := Real.rpow_pos_of_pos hD _
  have hApow : 0 < (1+α)^w := Real.rpow_pos_of_pos (by positivity) _
  have hMin1 : min D ((Real.log n₀)^C₁) = D := min_eq_left (hDle.trans hSpan)
  have hMin2 : min S ((Real.log n₀)^C₁) = S := min_eq_left hSpan
  have hAidx : a.val+1 ≤ i-(l+1) := by omega
  have hBidx : i ≤ b.val+1 := by omega
  have hUpper := regularizedGap_le_candidate51 (upperLeft A) n₀ i (l+1) C₁ a b hAidx hBidx
  change _ ≤ (eigenvalue (upperLeft A) b-eigenvalue (upperLeft A) a) /
    (min S ((Real.log n₀)^C₁))^w at hUpper
  rw [hMin2,hSpow] at hUpper
  change regularizedGap A n₀ i l C₁ = L/(min D ((Real.log n₀)^C₁))^w at hFull
  rw [hMin1] at hFull
  intro hGrow
  rw [hFull] at hGrow
  have hLow := (le_div_iff₀ (mul_pos hApow hDpow)).mp (hGrow.trans hUpper)
  have hLower : L*(Q*(1+α)^w) ≤ eigenvalue (upperLeft A) b-eigenvalue (upperLeft A) a := by
    convert hLow using 1
    field_simp <;> ring
  have hRanks :
      (((p.val:ℝ)-a.val)/D)+(((b.val:ℝ)-r.val+1)/D) ≤ 2*α := by
    rw [← add_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hD.le
    dsimp [S,D] at hLen ⊢
    linarith only [hLen]
  have hSmall : (2:ℝ)*x^(0.83:ℝ) ≤ x^(0.84:ℝ) := by
    have hhh := mul_le_mul_of_nonneg_right hFactor (Real.rpow_nonneg hx.le (0.83:ℝ))
    change (2:ℝ)*x^(0.83:ℝ) ≤ x^(0.01:ℝ)*x^(0.83:ℝ) at hhh
    rw [← Real.rpow_add hx,show (0.01:ℝ)+0.83=0.84 by norm_num] at hhh
    exact hhh
  have hPos : 0 < Q := by linarith
  have hOne :
      eigenvalue (upperLeft A) b-eigenvalue (upperLeft A) a ≤ L*(1+Q*α*x^(0.84:ℝ)) := by
    calc
      _ ≤ L+Q*L*(((p.val:ℝ)-a.val)/D+((b.val:ℝ)-r.val+1)/D)*x^(0.83:ℝ) := by
        dsimp [L,D,x] at hLeft hRight ⊢
        nlinarith only [hLeft,hRight]
      _ ≤ L+Q*L*(2*α)*x^(0.83:ℝ) := by
        gcongr
      _ = L+Q*L*α*(2*x^(0.83:ℝ)) := by ring
      _ ≤ L+Q*L*α*x^(0.84:ℝ) := by
        gcongr
      _ = _ := by ring
  have hFin := le_of_mul_le_mul_left (hLower.trans hOne) hL
  exact gapPropagationRatioImpossible51 Q α w (x^(0.84:ℝ)) hQ hα hPow hStrict hFin




open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
noncomputable def TVTechnicalPropagation.oldDiag51 (n : ℕ) (j : Fin n) : ℝ := (j.val:ℝ)-(n-2:ℕ)

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
noncomputable def TVTechnicalPropagation.sortedDiag51 (n : ℕ) (j : Fin (n+1)) : ℝ :=
  (j.val:ℝ)-(n-2:ℕ) - if n-1 ≤ j.val then 1 else 0

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
noncomputable def TVTechnicalPropagation.edgeStep51 (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeStepPos51 (n : ℕ) : 0 < edgeStep51 n := by
  unfold edgeStep51
  positivity

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeStepLeOne51 (n : ℕ) : edgeStep51 n ≤ 1 := by
  unfold edgeStep51
  rw [← one_div]
  exact (div_le_iff₀ (by positivity)).mpr (by simp)

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
def TVTechnicalPropagation.swapEnd51 (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin (n+1)) :=
  Equiv.swap ⟨n-1,by omega⟩ (Fin.last n)

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
noncomputable def TVTechnicalPropagation.coupling51 (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j => if i=Fin.last n then (if j=Fin.last n then 0 else 1) else (if j=Fin.last n then 1 else 0)

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.couplingHermitian51 (n : ℕ) : (coupling51 n).IsHermitian := by
  apply Matrix.IsHermitian.ext_iff.mpr
  intro i j
  by_cases hi : i=Fin.last n <;> by_cases hj : j=Fin.last n <;> simp [coupling51,hi,hj]

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
noncomputable def TVTechnicalPropagation.edgeDiagonal51 (n : ℕ) (hn : 2 ≤ n) : Square (n+1) :=
  diagonal (fun j => ((edgeStep51 n * sortedDiag51 n (swapEnd51 n hn j):ℝ):ℂ))

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
noncomputable def TVTechnicalPropagation.edgeFamily51 (n : ℕ) (hn : 2 ≤ n) (t : ℝ) : HMatrix (n+1) :=
  ⟨edgeDiagonal51 n hn + t • coupling51 n,
    (Matrix.IsHermitian.ext_iff.mpr fun i j => by
      by_cases hij : i=j <;> simp [edgeDiagonal51,hij,eq_comm]).add
      ((couplingHermitian51 n).smul (isSelfAdjoint_iff.mpr (star_trivial t)))⟩

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeOldDiagonal51 {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    sortedDiag51 n (swapEnd51 n hn j.castSucc) = oldDiag51 n j := by
  let s : Fin (n+1) := ⟨n-1,by omega⟩
  change sortedDiag51 n (Equiv.swap s (Fin.last n) j.castSucc) = oldDiag51 n j
  by_cases hj : j.castSucc = s
  · have hj' : j.val = n-1 := congrArg Fin.val hj
    simp only [hj,Equiv.swap_apply_left,sortedDiag51,Fin.val_last,oldDiag51]
    rw [if_pos (by omega : n-1≤n),hj',Nat.cast_sub (by omega : 1≤n)]
    push_cast
    ring
  · have hLast : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
    have hlt : j.val < n-1 := by
      have hne : j.val ≠ n-1 := fun h => hj (Fin.ext h)
      have := j.isLt
      omega
    simp [Equiv.swap_apply_of_ne_of_ne hj hLast,sortedDiag51,oldDiag51,not_le.mpr hlt]

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeLastDiagonal51 {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    (edgeFamily51 n hn t).val (Fin.last n) (Fin.last n) = 0 := by
  change (edgeDiagonal51 n hn + t • coupling51 n) (Fin.last n) (Fin.last n) = _
  simp only [Matrix.add_apply,Matrix.smul_apply,coupling51,if_true,smul_zero,add_zero,
    edgeDiagonal51,diagonal_apply_eq,swapEnd51,Equiv.swap_apply_right,sortedDiag51,le_rfl,if_true]
  have h : ((n-1:ℕ):ℝ) - ((n-2:ℕ):ℝ) - 1 = 0 := by
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_sub hn,Nat.cast_one]
    norm_num
  rw [h,mul_zero,Complex.ofReal_zero]

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeMinorDiag51 {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    (upperLeft (edgeFamily51 n hn t)).val =
      diagonal (fun j => ((edgeStep51 n * oldDiag51 n j : ℝ) : ℂ)) := by
  ext j k
  have hj := Fin.castSucc_ne_last j
  have hk := Fin.castSucc_ne_last k
  change (edgeDiagonal51 n hn + t • coupling51 n) j.castSucc k.castSucc = _
  simp only [Matrix.add_apply,Matrix.smul_apply,coupling51,if_neg hj,if_neg hk,smul_zero,add_zero]
  unfold edgeDiagonal51
  by_cases hjk : j=k
  · subst k
    simp only [diagonal_apply_eq,edgeOldDiagonal51 hn j]
  · exact (diagonal_apply_ne _ (fun h => hjk (Fin.castSucc_injective _ h))).trans
      (diagonal_apply_ne _ hjk).symm

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeColumn51 {n : ℕ} (hn : 2 ≤ n) (t : ℝ) (j : Fin n) :
    lastColumn (edgeFamily51 n hn t) j = (t:ℂ) := by
  change (edgeDiagonal51 n hn + t • coupling51 n) j.castSucc (Fin.last n) = _
  simp [edgeDiagonal51,diagonal_apply_ne _ (Fin.castSucc_ne_last j),coupling51,
    Fin.castSucc_ne_last j,RCLike.real_smul_eq_coe_smul]

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.oldDiagStrict51 (n : ℕ) : StrictMono (oldDiag51 n) := by
  intro a b h
  dsimp [oldDiag51]
  exact sub_lt_sub_right (by exact_mod_cast h) _

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.sortedDiagMono51 (n : ℕ) : Monotone (sortedDiag51 n) := by
  intro a b h
  by_cases ha : n-1 ≤ a.val <;> by_cases hb : n-1 ≤ b.val
  · simp only [sortedDiag51,if_pos ha,if_pos hb]
    exact sub_le_sub_right (sub_le_sub_right (by exact_mod_cast h) _) _
  · omega
  · simp only [sortedDiag51,if_neg ha,if_pos hb]
    have h' : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast (show a.val+1≤b.val by omega)
    linarith only [h']
  · simp only [sortedDiag51,if_neg ha,if_neg hb]
    exact sub_le_sub_right (sub_le_sub_right (by exact_mod_cast h) _) _

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.sortedDiagSeparation51 {n : ℕ} (a b : Fin (n+1))
    (h : a.val+2 ≤ b.val) : 1 ≤ sortedDiag51 n b - sortedDiag51 n a := by
  have hh : (a.val:ℝ)+2 ≤ b.val := by exact_mod_cast h
  by_cases ha : n-1 ≤ a.val <;> by_cases hb : n-1 ≤ b.val <;>
    simp only [sortedDiag51,ha,hb,if_true,if_false] <;> linarith only [hh]

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.sortedDiagonalEigenvalue51 {n : ℕ} (A : HMatrix n) (u : Fin n → ℝ)
    (hu : Monotone u) (hA : A.val = diagonal (fun j => (u j:ℂ))) (j : Fin n) :
    eigenvalue A j = u j := by
  have h := chartMatchesHermitianSpectrumOfDiagonalization55
    (fun _ => A.val) (fun _ => (1:Square n)) (fun _ => u) (z:=(0,0))
    hu (by simp) (by simpa using hA)
  simpa only [realPart_of_hermitian] using h.2 j

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeMinorEigenvalues51 {n : ℕ} (hn : 2 ≤ n) (t : ℝ) (j : Fin n) :
    eigenvalue (upperLeft (edgeFamily51 n hn t)) j = edgeStep51 n * oldDiag51 n j :=
  sortedDiagonalEigenvalue51 _ _ (fun _ _ h => mul_le_mul_of_nonneg_left
    ((oldDiagStrict51 n).monotone h) (edgeStepPos51 n).le) (edgeMinorDiag51 hn t) j

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeFullAtZero51 {n : ℕ} (hn : 2 ≤ n) (j : Fin (n+1)) :
    eigenvalue (edgeFamily51 n hn 0) j = edgeStep51 n * sortedDiag51 n j := by
  let d : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    diagonal (fun k => ((edgeStep51 n * sortedDiag51 n k : ℝ) : ℂ))
  let hd : d.IsHermitian := Matrix.IsHermitian.ext_iff.mpr (fun i k => by
    by_cases hi : i=k <;> simp [d,hi,eq_comm])
  let e := swapEnd51 n hn
  let A := edgeFamily51 n hn 0
  have hReorder : (d.reindex e.symm e.symm) = A.val := by
    ext a b
    change d (e a) (e b) = (edgeDiagonal51 n hn + (0:ℝ) • coupling51 n) a b
    rw [zero_smul,add_zero]
    by_cases hh : a=b
    · subst b
      simp [d,edgeDiagonal51,e]
    · simp [d,edgeDiagonal51,diagonal_apply_ne _ (fun hab => hh (e.injective hab)),diagonal_apply_ne _ hh]
  have hχ : A.val.charpoly = d.charpoly := by rw [← hReorder,Matrix.charpoly_reindex]
  have hEigen := (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
    (hA:=A.property) (hB:=hd)).mpr hχ
  have hSpectral : eigenvalue A j = eigenvalue (⟨d,hd⟩ : HMatrix (n+1)) j := by
    rw [← eigenvalue_equiv_order A, ← eigenvalue_equiv_order (⟨d,hd⟩ : HMatrix (n+1))]
    exact congrFun hEigen _
  exact hSpectral.trans (sortedDiagonalEigenvalue51 ⟨d,hd⟩ _
    (fun _ _ h => mul_le_mul_of_nonneg_left (sortedDiagMono51 n h) (edgeStepPos51 n).le) rfl j)

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeNonorthogonal51 {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    nonorthogonalToEveryEigenvector (topMinor (edgeFamily51 n hn t).val)
      (truncatedLastCol (edgeFamily51 n hn t).val) := by
  intro a v hv hEig
  let A := edgeFamily51 n hn t
  let u := fun j => edgeStep51 n * oldDiag51 n j
  have hu : StrictMono u := fun _ _ h => mul_lt_mul_of_pos_left (oldDiagStrict51 n h) (edgeStepPos51 n)
  have he : (diagonal (fun j => (u j:ℂ))) *ᵥ ⇑v = (a:ℂ) • ⇑v := by
    change (upperLeft A).val *ᵥ ⇑v = _ at hEig
    rwa [edgeMinorDiag51 hn t] at hEig
  have hEq (j : Fin n) : ((u j:ℂ)-a) * v j = 0 := by
    have hh := congrFun he j
    simp only [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at hh
    rw [sub_mul,hh,sub_self]
  have hNZ : ∃ j, v j ≠ 0 := by
    by_contra h
    push_neg at h
    apply hv
    ext j
    exact h j
  obtain ⟨j,hj⟩ := hNZ
  have hjEq : u j = a :=
    Complex.ofReal_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp (hEq j)).resolve_right hj))
  have hz (k : Fin n) (hk : k ≠ j) : v k = 0 := by
    apply (mul_eq_zero.mp (hEq k)).resolve_left
    apply sub_ne_zero.mpr
    rw [← hjEq]
    exact Complex.ofReal_injective.ne (hu.injective.ne hk)
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  rw [Finset.sum_eq_single j]
  · change lastColumn A j * star (v j) ≠ 0
    rw [edgeColumn51 hn t j]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (by simpa using hj)
  · intro k _ hk
    simp [hz k hk]
  · simp

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeSpectraDisjoint51 {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    ∀ i j, eigenvalue (edgeFamily51 n hn t) i ≠ eigenvalue (upperLeft (edgeFamily51 n hn t)) j := by
  let A := edgeFamily51 n hn t
  let M := upperLeft A
  obtain ⟨basis,hCol⟩ := existsBasisOfUnitary51 (1 : Square n) (by simp)
  have hBasis : basisEigenvectors M.property basis := by
    intro j
    change M.val *ᵥ ⇑(basis j) =
      ((increasingEigenvalue M.property j : ℝ) : ℂ) • ⇑(basis j)
    rw [increasingEigenvalue_eq_ordered,edgeMinorEigenvalues51 hn t j,edgeMinorDiag51 hn t]
    ext k
    simp only [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul,hCol]
    by_cases hkj : k=j
    · subst k
      rfl
    · simp [Matrix.one_apply,hkj]
  intro i j h
  have hSep := (prove_printedLemma40AllEigenvectors n A.val A.property M.property basis hBasis
    (edgeNonorthogonal51 hn ht) i).1 j
  change increasingEigenvalue M.property j ≠ increasingEigenvalue A.property i at hSep
  rw [increasingEigenvalue_eq_ordered,increasingEigenvalue_eq_ordered] at hSep
  exact hSep h.symm

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeGeneric51 {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    genericTransition (edgeFamily51 n hn t) := by
  have hDisj := edgeSpectraDisjoint51 hn ht
  refine ⟨Fin.strictMono_iff_lt_succ.mpr (fun j => ?_),?_,hDisj⟩
  · obtain ⟨h₁,h₂⟩ := gapStrictInterlaces51 _ hDisj j
    exact h₁.trans h₂
  · intro a b hab
    rw [edgeMinorEigenvalues51,edgeMinorEigenvalues51]
    exact mul_lt_mul_of_pos_left (oldDiagStrict51 n hab) (edgeStepPos51 n)

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeFamilyNear51 {n : ℕ} (hn : 2 ≤ n) (η : ℝ) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∀ j, |eigenvalue (edgeFamily51 n hn t) j-edgeStep51 n*sortedDiag51 n j| < η := by
  let f (t : ℝ) := (edgeFamily51 n hn t).val
  have hF : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hContinuous (j : Fin (n+1)) : Continuous (fun t => eigenvalue (edgeFamily51 n hn t) j) := by
    have hh := (ordered_continuous_on_real_part j).comp hF
    simpa only [f,Function.comp_def,realPart_of_hermitian] using hh
  have hAt (j : Fin (n+1)) : ∀ᶠ t in 𝓝 (0:ℝ),
      |eigenvalue (edgeFamily51 n hn t) j-edgeStep51 n*sortedDiag51 n j| < η := by
    have hC : ContinuousAt (fun t => eigenvalue (edgeFamily51 n hn t) j) (0:ℝ) :=
      (hContinuous j).continuousAt
    have hBall := hC.eventually (Metric.ball_mem_nhds (eigenvalue (edgeFamily51 n hn 0) j) hη)
    simpa only [Metric.mem_ball,Real.dist_eq,edgeFullAtZero51 hn j] using hBall
  have hFin : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j,
      |eigenvalue (edgeFamily51 n hn t) j-edgeStep51 n*sortedDiag51 n j| < η := Filter.eventually_all.mpr hAt
  obtain ⟨b,hb,hBall⟩ := Metric.eventually_nhds_iff.mp hFin
  let t := min (b/2) (1/2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht' : t ≤ b/2 := min_le_left _ _
  refine ⟨t,ht,(min_le_right _ _).trans_lt (by norm_num), hBall ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos ht]
  linarith only [ht',hb]

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeIdentityBasis51 {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    eigenbasisFor (upperLeft (edgeFamily51 n hn t)) (1 : Square n) := by
  refine ⟨by simp,by simp,?_⟩
  simp only [conjTranspose_one,one_mul,mul_one,edgeMinorEigenvalues51]
  exact edgeMinorDiag51 hn t

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeWeights51 {n : ℕ} (hn : 2 ≤ n) (t : ℝ) (j : Fin n) :
    basisInnerSquared (1 : Square n) (lastColumn (edgeFamily51 n hn t)) j = t^2 := by
  rw [basisInnerSquared,Finset.sum_eq_single j]
  · simp [edgeColumn51,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · intro k _ hk
    simp [Matrix.one_apply,hk]
  · simp

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeMinorGapPositive51 {n : ℕ} (hn : 3 ≤ n) (n₀ : ℕ)
    (hn₀ : 1 < n₀) (C₁ : ℝ) :
    0 < regularizedGap (upperLeft (edgeFamily51 n (by omega) 0)) n₀ n 2 C₁ := by
  let A := upperLeft (edgeFamily51 n (by omega) 0)
  obtain ⟨p,s,hp,hs,hGap⟩ := regularizedGap_attained A n₀ n 2 C₁ (by omega) le_rfl
  have hps : p < s := show p.val < s.val by omega
  rw [hGap]
  apply div_pos
  · rw [sub_pos]
    simpa only [A,edgeMinorEigenvalues51] using
      mul_lt_mul_of_pos_left (oldDiagStrict51 n hps) (edgeStepPos51 n)
  · have hNum : 0 < (s.val:ℝ)-p.val := sub_pos.mpr (by exact_mod_cast hps)
    have hLog : 0 < Real.log (n₀:ℝ) := Real.log_pos (by exact_mod_cast hn₀)
    exact Real.rpow_pos_of_pos (lt_min hNum (Real.rpow_pos_of_pos hLog _)) _

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeCloseGap51 {n : ℕ} (hn : 3 ≤ n) (n₀ : ℕ) (C₁ η t : ℝ)
    (hLog : 1 ≤ Real.log (n₀:ℝ)) (hC : 0 < C₁)
    (hClose : ∀ j, |eigenvalue (edgeFamily51 n (by omega) t) j-edgeStep51 n*sortedDiag51 n j| < η) :
    regularizedGap (edgeFamily51 n (by omega) t) n₀ n 1 C₁ < 2*η := by
  let A := edgeFamily51 n (by omega) t
  let p : Fin (n+1) := ⟨n-2,by omega⟩
  let s : Fin (n+1) := ⟨n-1,by omega⟩
  have hIdx₁ : p.val+1 ≤ n-1 := by dsimp [p]; omega
  have hIdx₂ : n ≤ s.val+1 := by dsimp [s]; omega
  have hh := regularizedGap_le_candidate51 A n₀ n 1 C₁ p s hIdx₁ hIdx₂
  have hFullD : (s.val:ℝ)-p.val = 1 := by
    dsimp [s,p]
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_sub (by omega : 2≤n)]
    norm_num
  rw [hFullD,min_eq_left (Real.one_le_rpow hLog hC.le),Real.one_rpow,div_one] at hh
  refine hh.trans_lt ?_
  have hP : sortedDiag51 n p = 0 := by
    unfold sortedDiag51
    dsimp [p]
    rw [if_neg (by omega : ¬ n-1 ≤ n-2),sub_self,sub_zero]
  have hS : sortedDiag51 n s = 0 := by
    unfold sortedDiag51
    dsimp [s]
    rw [if_pos le_rfl,Nat.cast_sub (by omega : 1≤n),Nat.cast_sub (by omega : 2≤n)]
    norm_num
  have hcp := (abs_lt.mp (hClose p)).1
  have hcs := (abs_lt.mp (hClose s)).2
  rw [hP,mul_zero,sub_zero] at hcp
  rw [hS,mul_zero,sub_zero] at hcs
  change eigenvalue A s-eigenvalue A p < _
  linarith only [hcs,hcp]

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.sortedDiagBound51 {n : ℕ} (hn : 3 ≤ n) (j : Fin (n+1)) :
    |sortedDiag51 n j| ≤ n := by
  have h : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have h' : (0:ℝ) ≤ j.val := by positivity
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_le]
  unfold sortedDiag51
  rw [Nat.cast_sub (by omega : 2≤n),Nat.cast_ofNat]
  split <;> constructor <;> linarith only [h,h',hn']

open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
theorem TVTechnicalPropagation.edgeFineAtomBound51 {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : |t| ≤ 1)
    (i j : Fin (n+1)) :
    ‖(Real.sqrt n)⁻¹ • (edgeFamily51 n (by omega) t).val i j‖ ≤ 1 := by
  have htA : ‖(edgeFamily51 n (by omega) t).val i j‖ ≤ 1 := by
    change ‖(edgeDiagonal51 n (by omega) + t • coupling51 n) i j‖ ≤ 1
    by_cases hij : i=j
    · subst j
      have hZ : coupling51 n i i = 0 := by by_cases hi : i=Fin.last n <;> simp [coupling51,hi]
      simp only [Matrix.add_apply,Matrix.smul_apply,hZ,smul_zero,add_zero,
        edgeDiagonal51,diagonal_apply_eq,Complex.norm_real,Real.norm_eq_abs]
      rw [abs_mul,abs_of_pos (edgeStepPos51 n)]
      apply (mul_le_mul_of_nonneg_left (sortedDiagBound51 hn _) (edgeStepPos51 n).le).trans
      unfold edgeStep51
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ (by positivity)).mpr (by simp)
    · simp only [Matrix.add_apply,Matrix.smul_apply,edgeDiagonal51,diagonal_apply_ne _ hij,zero_add]
      by_cases hi : i=Fin.last n <;> by_cases hj : j=Fin.last n <;>
        simp [coupling51,hi,hj,Real.norm_eq_abs,ht]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt n)⁻¹)]
  have hS : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1≤n by omega))
  have hInv : (Real.sqrt n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS
  simpa using mul_le_mul hInv htA (norm_nonneg _) (by norm_num : (0:ℝ)≤1)


open TVTechnicalPropagation in
open Matrix Filter TVRandomMatrices TVTechnicalDerivatives TVBetterBound MatrixSpectralReadback09060510 in
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace in
set_option maxHeartbeats 1500000 in
theorem TVTechnicalPropagation.refutePrintedLemma51Boundary : ¬ printedLemma51 := by
  intro h
  rcases h (1/4:ℝ) (by norm_num) with ⟨C₁,hC,hLargeC⟩
  obtain ⟨N₀,hTheorem⟩ := hLargeC C₁ le_rfl
  have hCP : 0 < C₁ := by linarith
  have hLogTop : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨logBound,hLB⟩ := eventually_atTop.mp (hLogTop.eventually (eventually_ge_atTop (2:ℝ)))
  let n := max 40 (max N₀ logBound)
  let n₀ := 2*n
  have hn40 : 40 ≤ n := le_max_left _ _
  have hn : 3 ≤ n := by omega
  have hnR : (40:ℝ) ≤ n := by exact_mod_cast hn40
  have hn₀ : 1 < n₀ := by dsimp [n₀]; omega
  have hLarge : N₀ ≤ n₀ := by
    dsimp [n₀]
    have hN : N₀ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hLog : (2:ℝ) ≤ Real.log (n:ℝ) := hLB n ((le_max_right _ _).trans (le_max_right _ _))
  have hnPos : (0:ℝ) < n := by linarith
  have hNLog : 1 ≤ Real.log (n₀:ℝ) := by
    have hh : (n:ℝ) ≤ n₀ := by exact_mod_cast (show n≤n₀ by dsimp [n₀]; omega)
    linarith only [hLog,Real.log_le_log hnPos hh]
  let E := Real.exp ((Real.log n)^(0.95:ℝ))
  let W := Real.exp (-((Real.log n)^(0.96:ℝ)))
  let σ := edgeStep51 n
  have hσ : 0 < σ := edgeStepPos51 n
  have hσ₁ : σ ≤ 1 := edgeStepLeOne51 n
  let ρ := min (1/2:ℝ) (min (σ/(4*((n:ℝ)+1)*E))
    (min (n/(2*((n:ℝ)+2)*E)) (min (n*W/2) ((n:ℝ)^2*W/(2*((n:ℝ)+1))))))
  have hE : 0 < E := Real.exp_pos _
  have hW : 0 < W := Real.exp_pos _
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρle : ρ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hρI : ρ ≤ σ/(4*((n:ℝ)+1)*E) := (min_le_right _ _).trans (min_le_left _ _)
  have hρIV : ρ ≤ n/(2*((n:ℝ)+2)*E) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρV : ρ ≤ n*W/2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρVI : ρ ≤ (n:ℝ)^2*W/(2*((n:ℝ)+1)) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρsq : ρ^2 ≤ ρ := by nlinarith only [mul_nonneg hρ.le (sub_nonneg.mpr hρle)]
  let δ := ρ^4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; exact pow_le_one₀ hρ.le hρle
  have hQuarter : δ^(1/4:ℝ) = ρ := by
    simpa only [δ,Nat.cast_ofNat,one_div] using Real.pow_rpow_inv_natCast hρ.le (n:=4) (by norm_num)
  have hRoot : Real.sqrt δ = ρ^2 := by
    rw [show δ=(ρ^2)^2 by dsimp [δ]; ring,Real.sqrt_sq (by positivity)]
  have hLow : 0 < regularizedGap (upperLeft (edgeFamily51 n (by omega) 0)) n₀ n 2 C₁ :=
    edgeMinorGapPositive51 hn n₀ hn₀ C₁
  let g := regularizedGap (upperLeft (edgeFamily51 n (by omega) 0)) n₀ n 2 C₁
  let η := min (σ/8) (min (δ/4) (g/4))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by dsimp [g]; positivity))
  have hη₁ : η ≤ σ/8 := min_le_left _ _
  have hη₂ : η ≤ δ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ g/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨t,ht,ht₁,hApprox⟩ := edgeFamilyNear51 (show 2≤n by omega) η hη
  let A := edgeFamily51 n (by omega) t
  let U := (1:Square n)
  have hClose : regularizedGap A n₀ n 1 C₁ < 2*η := edgeCloseGap51 hn n₀ C₁ η t hNLog hCP hApprox
  have hMinorEq : upperLeft A = upperLeft (edgeFamily51 n (by omega) 0) :=
    Subtype.ext ((edgeMinorDiag51 (by omega) t).trans (edgeMinorDiag51 (by omega) 0).symm)
  have hRange : transitionRange n₀ n n 1 (1/4:ℝ) := by
    unfold transitionRange
    dsimp [n₀]
    push_cast
    refine ⟨by linarith,by omega,by trivial,by linarith only [hnR],by linarith only [hnR],
      by linarith only [hnR],by omega,le_rfl⟩
  have hGrowthParam : (2:ℝ)^(0:ℝ) ≤ δ^(-1/2:ℝ) := by
    rw [Real.rpow_zero]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ₁ (by norm_num)
  have hEvents := hTheorem n₀ hLarge n n 1 hRange A U 0 0 δ
    (edgeIdentityBasis51 (by omega) t)
    (by rw [edgeLastDiagonal51 (by omega) t,smul_zero])
    (fun _ => edgeGeneric51 (by omega) ht) hδ hδ₁ le_rfl hGrowthParam
    (by linarith only [hClose,hη₂,hδ])
    (by rw [hMinorEq,Real.rpow_zero,one_mul]; change _ ≤ g; linarith only [hClose,hη₃,hLow])
  have hSmallA (i : Fin (n+1)) : |eigenvalue A i| < (n:ℝ)+2 := by
    have hh := abs_add_le (eigenvalue A i-σ*sortedDiag51 n i) (σ*sortedDiag51 n i)
    have hh' := hApprox i
    have hs : |σ*sortedDiag51 n i| ≤ n := by
      rw [abs_mul,abs_of_pos hσ]
      exact (mul_le_mul_of_nonneg_left (sortedDiagBound51 hn i) hσ.le).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hσ₁ hnPos.le)
    rw [sub_add_cancel] at hh
    linarith only [hh,hh',hs,hη₁,hσ₁]
  have hNoI : ¬ eventI A δ C₁ := by
    rintro ⟨a,b,hab,hSpan,hGap⟩
    have hM : 1 < (Real.log n)^(C₁/2) := Real.one_lt_rpow (by linarith only [hLog]) (by positivity)
    have hWide : a.val+2 ≤ b.val := by
      by_contra h
      have hh : (b.val:ℝ) ≤ (a.val:ℝ)+1 := by exact_mod_cast (show b.val≤a.val+1 by omega)
      linarith only [hSpan,hM,hh]
    have hca := (abs_lt.mp (hApprox a)).2
    have hcb := (abs_lt.mp (hApprox b)).1
    have hsep := mul_le_mul_of_nonneg_left (sortedDiagSeparation51 a b hWide) hσ.le
    change σ*1 ≤ σ*(sortedDiag51 n b-sortedDiag51 n a) at hsep
    have hGapMin : σ/2 < eigenvalue A b-eigenvalue A a := by
      nlinarith only [hca,hcb,hsep,hη₁,hσ]
    rw [hQuarter,abs_of_pos (by linarith only [hGapMin,hσ] :
      0 < eigenvalue A b-eigenvalue A a)] at hGap
    have hBound : ρ*E*((b.val:ℝ)-a.val) ≤ σ/4 := by
      have hB := (le_div_iff₀ (show 0 < 4*((n:ℝ)+1)*E by positivity)).mp hρI
      have hb' : (b.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ b.isLt
      have ha' : (0:ℝ) ≤ a.val := by positivity
      have hspan : (b.val:ℝ)-a.val ≤ (n:ℝ)+1 := by linarith only [ha',hb']
      nlinarith only [hB,mul_le_mul_of_nonneg_left hspan (show 0 ≤ ρ*E by positivity)]
    change _ ≤ ρ*E*((b.val:ℝ)-a.val) at hGap
    linarith only [hGapMin,hGap,hBound,hσ]
  have hNoII : ¬ eventII U (lastColumn A) n 1 (1/4:ℝ) C₁ 0 := by
    rintro ⟨_,b,_,⟨hb₁,hb₂⟩,_,_,_⟩
    linarith only [hb₁,hb₂,hnR]
  have hNoIII : ¬ eventIII (n:=n) 0 := by
    unfold eventIII
    simpa using not_le.mpr (Real.rpow_pos_of_pos hnPos (0.4:ℝ))
  have hNoIV : ¬ eventIV A δ := by
    rintro ⟨i,hi⟩
    rw [hRoot,Real.exp_neg] at hi
    change n*E⁻¹/ρ^2 ≤ |eigenvalue A i| at hi
    have hH : 2*((n:ℝ)+2) ≤ n*E⁻¹/ρ^2 := by
      have hh:= (le_div_iff₀ (show 0 < 2*((n:ℝ)+2)*E by positivity)).mp (hρsq.trans hρIV)
      rw [← div_eq_mul_inv (n:ℝ) E,div_div]
      exact (le_div_iff₀ (show 0 < E*ρ^2 by positivity)).mpr (by nlinarith only [hh])
    linarith only [hi,hH,hSmallA i,hnR]
  have hWeight (j : Fin n) : basisInnerSquared U (lastColumn A) j = t^2 :=
    edgeWeights51 (by omega) t j
  have hTSq : t^2 < 1 := by nlinarith only [ht,ht₁,mul_pos (sub_pos.mpr ht₁) ht]
  have hNoV : ¬ eventV U (lastColumn A) (1/4:ℝ) δ := by
    rintro ⟨j,_,hj⟩
    rw [hWeight j,hRoot] at hj
    change n*W/ρ^2 ≤ t^2 at hj
    have h2 : 2 ≤ n*W/ρ^2 := (le_div_iff₀ (by positivity)).mpr (by linarith only [hρsq.trans hρV])
    linarith only [hj,h2,hTSq]
  have hNoVI : ¬ eventVI (lastColumn A) δ := by
    unfold eventVI
    rw [hRoot,← basisParseval51 U (edgeIdentityBasis51 (by omega) t).1]
    simp only [hWeight,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    intro h
    change (n:ℝ)^2*W/ρ^2 ≤ n*t^2 at h
    have hm := (le_div_iff₀ (show 0 < 2*((n:ℝ)+1) by positivity)).mp (hρsq.trans hρVI)
    have h2 : 2*((n:ℝ)+1) ≤ (n:ℝ)^2*W/ρ^2 :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hm])
    have hSmall := mul_lt_mul_of_pos_left hTSq hnPos
    linarith only [h,h2,hSmall,hnR]
  have hNoVII : ¬ eventVII U (lastColumn A) n (1/4:ℝ) C₁ 0 := by
    rintro ⟨j,_,_,h⟩
    rw [hWeight j,zero_div,Real.rpow_zero,one_mul] at h
    have hPoly : 1 ≤ (Real.log n)^(0.8:ℝ) :=
      Real.one_le_rpow (by linarith only [hLog]) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left hPoly hnPos.le
    linarith only [h,h1,hTSq,hnR]
  rcases hEvents with h | h | h | h | h | h | h
  · exact hNoI h
  · exact hNoII h
  · exact hNoIII h
  · exact hNoIV h
  · exact hNoV h
  · exact hNoVI h
  · exact hNoVII h




open TVTechnicalPropagation in
open Filter MeasureTheory TVRandomMatrices in
theorem TVTechnicalPropagation.truncatedThresholds53 (C κ : ℝ) (hC : 0 < C) (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ n₀ ≥ n+1,
      (Real.log (n+1))^(C+1) < (n:ℝ)^(0.4:ℝ) ∧
      ((Real.log (n+1))^(C+1))^2 <
        Real.exp (-((Real.log n)^(0.96:ℝ))) / Real.sqrt ((n₀:ℝ)^(-κ)) := by
  let q : ℝ := min (0.1:ℝ) (κ/8)
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    obtain ⟨N,hN⟩ := tendsto_atTop_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) b
    exact ⟨N,fun n hn => (hN n hn).trans (le_add_of_nonneg_right zero_le_one)⟩
  have ht : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)) atTop atTop := Real.tendsto_log_atTop.comp hcast
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto ht).bound (c := q/(C+1))
    (div_pos hq (by linarith))
  have hpow := ((tendsto_rpow_atTop (y := (0.04:ℝ)) (by norm_num)).comp ht).eventually
    (eventually_gt_atTop q⁻¹)
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp hlog
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp hpow
  refine ⟨max (max N₁ N₂) 2, ?_⟩
  intro n hn n₀ hn₀
  have hsmall₁ : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hn
  have hsmall₂ : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hn
  have hn₂ : 2 ≤ n := (le_max_right _ _).trans hn
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn₂
  have hn₀R : (n:ℝ)+1 ≤ n₀ := by exact_mod_cast hn₀
  let x := Real.log ((n:ℝ)+1)
  have hx : 0 < x := Real.log_pos (by linarith)
  have hLn : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have hLn₀ : 0 < (n₀:ℝ) := by linarith
  have hx₀ : x ≤ Real.log (n₀:ℝ) := Real.log_le_log (by positivity) hn₀R
  have hnx : Real.log (n:ℝ) ≤ x := Real.log_le_log (by linarith) (by linarith)
  have hxx : x ≤ 2*Real.log (n:ℝ) := by
    have hb : (n:ℝ)+1 ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hnR) (show (0:ℝ) ≤ n by positivity)]
    simpa only [x,Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity : (0:ℝ)<n+1) hb
  have hhlog := hN₁ n hsmall₁
  change ‖Real.log x‖ ≤ q/(C+1)*‖x‖ at hhlog
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx] at hhlog
  have hcoef : 0 < C+1 := by linarith
  have hxlog : (C+1)*Real.log x ≤ q*x := by
    have hh := (le_abs_self (Real.log x)).trans hhlog
    rw [div_mul_eq_mul_div] at hh
    simpa [mul_comm] using (le_div_iff₀ hcoef).mp hh
  have hhpow := hN₂ n hsmall₂
  change q⁻¹ < x^(0.04:ℝ) at hhpow
  have hxpow : x^(0.96:ℝ) < q*x := by
    have h_one : 1 < x^(0.04:ℝ)*q := (div_lt_iff₀ hq).mp (by simpa only [one_div] using hhpow)
    have h_mul := mul_lt_mul_of_pos_right h_one (Real.rpow_pos_of_pos hx (0.96:ℝ))
    rw [one_mul] at h_mul
    refine h_mul.trans_eq ?_
    rw [mul_comm (x^(0.04:ℝ)) q, mul_assoc, ← Real.rpow_add hx]
    norm_num
  have hq1 : q ≤ 0.1 := min_le_left _ _
  have hqκ : q ≤ κ/8 := min_le_right _ _
  have hxlog₁ : (C+1)*Real.log x < (0.4:ℝ)*Real.log (n:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hq1 hx.le]
  have hxlog₂ : 2*((C+1)*Real.log x)+(Real.log (n:ℝ))^(0.96:ℝ) <
      κ/2*Real.log (n₀:ℝ) := by
    have hbound := Real.rpow_le_rpow hLn.le hnx (by norm_num : 0 ≤ (0.96:ℝ))
    calc
      _ < 3*(q*x) := by linarith only [hbound,hxpow,hxlog]
      _ ≤ 3*((κ/8)*x) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqκ hx.le) (by norm_num)
      _ ≤ κ/2*x := by nlinarith only [mul_nonneg hκ.le hx.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hx₀ (by positivity)
  have hsqrt : Real.sqrt ((n₀:ℝ)^(-κ)) = Real.exp (-(κ/2*Real.log (n₀:ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLn₀.le, Real.rpow_def_of_pos hLn₀]
    congr 1
    ring
  constructor
  · simpa only [x, Nat.cast_add, Nat.cast_one, Real.rpow_def_of_pos hx,
      Real.rpow_def_of_pos (show (0:ℝ)<n by positivity),mul_comm] using Real.exp_lt_exp.mpr hxlog₁
  · change (x^(C+1))^2 < _
    rw [Real.rpow_def_of_pos hx, ← Real.exp_nat_mul, hsqrt, ← Real.exp_sub]
    apply Real.exp_lt_exp.mpr
    push_cast
    linarith only [hxlog₂]


open TVTechnicalPropagation in
open Filter MeasureTheory TVRandomMatrices in
theorem TVTechnicalPropagation.truncatedEventsIIIandVI53 (C κ : ℝ) (hC : 0 < C) (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ n₀ ≥ n+1,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → HMatrix (n+1)),
      UniformBoundedAtoms P M ((Real.log (n+1))^(C+1)) →
      ∀ᵐ ω ∂P, ¬ eventIII (n:=n) ((M ω).val (Fin.last n) (Fin.last n)) ∧
        ¬ eventVI (lastColumn (transitionFine (M ω))) ((n₀:ℝ)^(-κ)) := by
  obtain ⟨N,hN⟩ := truncatedThresholds53 C κ hC hκ
  refine ⟨max N 2, ?_⟩
  intro n hn n₀ hn₀ Ω _ P M hTrunc
  obtain ⟨hCut,hCap⟩ := hN n ((le_max_left _ _).trans hn) n₀ hn₀
  have hnPos : (0:ℝ) < n := by
    exact_mod_cast (show 0 < n from (by omega : 0 < 2).trans_le ((le_max_right N 2).trans hn))
  let K := (Real.log (n+1))^(C+1)
  let kLast : Upper (n+1) := ⟨(Fin.last n,Fin.last n),le_rfl⟩
  let kCol (j : Fin n) : Upper (n+1) := ⟨(j.castSucc,Fin.last n),Fin.le_last _⟩
  have hcol : ∀ᵐ ω ∂P, ∀ j : Fin n, ‖entry (M ω) (kCol j)‖ ≤ K :=
    (ae_all_iff.mpr fun j => hTrunc (kCol j))
  filter_upwards [hTrunc kLast,hcol] with ω hlast hcol
  constructor
  · exact not_le.mpr (hlast.trans_lt hCut)
  · apply not_le.mpr
    have hrow : ∑ j, ‖lastColumn (transitionFine (M ω)) j‖^2 ≤ (n:ℝ)^2*K^2 := by
      calc
        _ ≤ ∑ _ : Fin n, (n:ℝ)*K^2 := by
          apply Finset.sum_le_sum
          intro j _
          change ‖(Real.sqrt n : ℝ) • entry (M ω) (kCol j)‖^2 ≤ (n:ℝ)*K^2
          rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hnPos.le]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hcol j) 2) hnPos.le
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    apply hrow.trans_lt
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left hCap (by positivity)

universe audit_u

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
noncomputable def claim_1 : Prop :=
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (M : ∀ n, Ω → HMatrix n),
      ∀ n, GUE P (M n)

theorem prove_claim_1 : claim_1 := TVGaussianExamples.prove_printedExample2

open TVFrequentEvents in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def claim_2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    (m : ℕ → ℕ) (E : (n : ℕ) → Fin (m n) → Set Ω),
    (∀ n, IsProbabilityMeasure (μ n)) →
    (∀ n i, MeasurableSet (E n i)) →
    tvPolynomial m →
    tvUniformOverwhelming (fun n i => (μ n).real (E n i)ᶜ) →
      tvOverwhelming (fun n => (μ n).real (⋂ i, E n i)ᶜ)

theorem prove_claim_2 : claim_2 := TVFrequentEvents.tvRemark4OverwhelmingProof

open TVFrequentEvents in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def claim_3 : Prop :=
  ∃ (μ : ℕ → Measure ℕ) (m : ℕ → ℕ) (E : (n : ℕ) → Fin (m n) → Set ℕ),
    (∀ n, IsProbabilityMeasure (μ n)) ∧
    (∀ n i, MeasurableSet (E n i)) ∧
    tvPolynomial m ∧
    tvUniformHigh (fun n i => (μ n).real (E n i)ᶜ) ∧
    ¬ tvHigh (fun n => (μ n).real (⋂ i, E n i)ᶜ)

theorem prove_claim_3 : claim_3 := TVFrequentEvents.tvRemark4HighProof

open TVSemicircle in
open Set MeasureTheory in
open intervalIntegral in
noncomputable def claim_4 : Prop :=
  (∀ x, 0 ≤ density x) ∧ (∀ x ∉ Icc (-2 : ℝ) 2, density x = 0) ∧ cumulative 2 = 1

theorem prove_claim_4 : claim_4 := TVSemicircle.provePrintedDensityNormalization

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def claim_5 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner μ (M n) off diag) →
    ∀ x : ℝ, ConvergesInProbability μ (fun n ω => cdf (M n ω) x) (semicircleCdf x) ∧
      (SharedMinors M → ∀ᵐ ω ∂μ, Tendsto (fun n => cdf (M n ω) x) atTop
        (𝓝 (semicircleCdf x)))

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def claim_6 : Prop :=
  ∃ δ > (0 : ℝ),
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner μ (M n) off diag) →
    ∃ K > (0 : ℝ), Tendsto (fun n =>
      μ.real {ω | ∃ i : Fin n,
        K * (n : ℝ) ^ (-δ) <
        |eigenvalue (coarse (M n ω)) i -
          classicalLocation ((((i.val + 1 : ℕ) : ℝ)) / (n : ℝ))|}) atTop (𝓝 0)

open TVSemicircle in
open Set MeasureTheory in
open intervalIntegral in
noncomputable def claim_7 : Prop :=
  ∀ a ∈ Icc (0 : ℝ) 1, ∃! x : ℝ, x ∈ Icc (-2) 2 ∧ cumulative x = a

theorem prove_claim_7 : claim_7 := TVSemicircle.provePrintedQuantileEquation

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def claim_8 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner μ (M n) off diag) →
    ConvergesInProbability μ (fun n ω => spectralRadius (M n ω) / (2 * Real.sqrt n)) 1

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def claim_9 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n),
    (∀ n, GUE P (M n)) →
    (∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n) ∧ equation5AfterEndpoint P M

theorem refute_claim_9 : ¬ claim_9 := MatrixGapCorrelationReadback09060510.refute_printedEquation5

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def claim_10 : Prop :=
  Continuous (fun z : ℝ × ℝ => sineKernel z.1 z.2) ∧
    (∀ x y : ℝ, x ≠ y → sineKernel x y = Real.sin (Real.pi*(x-y))/(Real.pi*(x-y))) ∧
    ∀ x, sineKernel x x = 1

theorem prove_claim_10 : claim_10 := MatrixGapCorrelationReadback09060510.prove_printedEquation6

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def claim_11 : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (x : Coordinates n), StrictMono x →
    ∀ (s u : ℝ) (l : ℕ → ℝ), WidthSequence l →
    PrintedNeighborDomain n ∧
      localGapWithValidEndpoint s u (l n) x =
        (adjacentCount x (fun a b => b-a ≤ s / semicircle u ∧
          |a-n*u| ≤ l n / semicircle u) : ℝ) / l n

theorem refute_claim_11 : ¬ claim_11 := MatrixGapCorrelationReadback09060510.refute_printedEquation7

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def claim_12 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n),
    (∀ n, GUE P (M n)) →
    (∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n) ∧ equation8AfterEndpoint P M

theorem refute_claim_12 : ¬ claim_12 := MatrixGapCorrelationReadback09060510.refute_printedEquation8

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def claim_13 : Prop :=
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → HMatrix n),
    GUE P M → ∃ Z : ℝ, 0 < Z ∧ SymmetricSpectralDensity P M (ginibreFormula Z)

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def claim_14 : Prop :=
  ∀ (n k : ℕ) (_ : 0 < k) (_ : k ≤ n) (Z : ℝ) (h : ℕ → Polynomial ℝ),
    0 < Z → (∫ x : Coordinates n, ginibreFormula Z x) = 1 → HermiteNormalization h →
    ∀ x : Coordinates k, correlationDensity (ginibreFormula (n := n) Z) x =
      Matrix.det (fun i j => hermiteKernel n h (x i) (x j))

theorem prove_claim_14 : claim_14 := MatrixGapCorrelationReadback09060510.provePrintedEquation10

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def claim_15 : Prop :=
  ∀ Z : ℕ → ℝ, GinibrePartition Z →
    ∀ (k : ℕ) (u : ℝ) (x : Coordinates k), 0 < k → -2 < u → u < 2 →
    Tendsto (fun n => (semicircle u ^ k)⁻¹ *
      correlationDensity (ginibreFormula (n := n) (Z n)) (fun j => n*u+x j/semicircle u))
      atTop (𝓝 (sineDeterminant x))

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def claim_16 : Prop :=
  (∀ k : ℕ, 0 < k → PrintedEdgeDimension k) ∧ theorem7ListedWeakLaws

theorem refute_claim_16 : ¬ claim_16 := MatrixGapCorrelationReadback09060510.refute_printedTheorem7Dimension

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def claim_17 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n),
    JohanssonFamily P M →
    (∃ rho : ∀ n, Coordinates n → ℝ, (∀ n, SymmetricSpectralDensity P (M n) (rho n)) ∧
      printedEquation12 rho) ∧
    (∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n) ∧ equation8AfterEndpoint P M ∧ equation5AfterEndpoint P M

theorem refute_claim_17 : ¬ claim_17 := MatrixGapCorrelationReadback09060510.refute_printedTheorem8Endpoint

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
open MatrixGapCorrelationReadback09060510 in
noncomputable def claim_18 : Prop :=
  ∀ (n : ℕ) (V : Coordinates n → ℝ),
    let w := invariantEnsembleFormula V 1
    Integrable w → 0 < (∫ x, w x) →
    ∃ c > (0 : ℝ), (∫ x, invariantEnsembleFormula V c x) = 1

theorem prove_claim_18 : claim_18 := TVAuditedParts.proveInvariantDensityNormalization

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
open MatrixGapCorrelationReadback09060510 in
noncomputable def claim_19 : Prop :=
  ∀ (n : ℕ) (Z : ℝ), 0 < n → 0 < Z →
    let s := Real.sqrt (2*n)
    ∃ c > (0 : ℝ), ∀ y : Coordinates n,
      s^n * ginibreFormula Z (fun j => s*y j) = invariantEnsembleFormula quadraticPotential c y

theorem prove_claim_19 : claim_19 := TVAuditedParts.proveInvariantQuadraticCorrespondence

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def claim_20 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner P (M n) off diag) → ThreeSupportPoints off →
    ((∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n) ∧ equation5AfterEndpoint P M) ∧
    (ThirdMomentZero off → (∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n) ∧ equation8AfterEndpoint P M)

theorem refute_claim_20 : ¬ claim_20 := MatrixGapCorrelationReadback09060510.refute_printedTheorem9Endpoint

open MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices in
open scoped Topology BigOperators ENNReal in
noncomputable def claim_21 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner P (M n) off diag) → ThreeSupportPoints off → ThirdMomentZero off →
    WeakCorrelationByDistinctIndices P M

open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_22 : Prop :=
  ∀ (n : ℕ) (μ ν : Measure (TVMomentMatching.Mat n)),
    TVMomentMatching.C0 μ → TVMomentMatching.C0 ν → TVMomentMatching.Matches μ ν 1

theorem prove_claim_22 : claim_22 := TVAuditedParts.proveMomentOne

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_23 : Prop :=
  ∀ (n : ℕ) (μ ν : Measure (TVMomentMatching.Mat n)),
    TVMomentMatching.C0 μ → TVMomentMatching.C0 ν →
    TVMomentMatching.Wigner μ → TVMomentMatching.Wigner ν → TVMomentMatching.Matches μ ν 2

theorem prove_claim_23 : claim_23 := TVAuditedParts.proveMomentTwo

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_24 : Prop :=
  ∀ (n : ℕ) (μ ν : Measure (TVMomentMatching.Mat n)),
    TVMomentMatching.C0 μ → TVMomentMatching.C0 ν →
    TVMomentMatching.Wigner μ → TVMomentMatching.Wigner ν →
    TVMomentMatching.Symmetric μ → TVMomentMatching.Symmetric ν → TVMomentMatching.Matches μ ν 3

theorem prove_claim_24 : claim_24 := TVAuditedParts.proveMomentThree

open TVRandomMatrices in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def claim_25 : Prop :=
  ∃ c > (0 : ℝ), ∃ A > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, 1 ≤ k →
    ∀ C C' : ℝ, 0 < C → 0 < C' → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
      (μ : Measure Ω) (ν : Measure Ω') (M : Ω → HMatrix n) (M' : Ω' → HMatrix n),
      C0 μ M C C' → C0 ν M' C C' →
      (MatchEntries μ ν M M' 4 2 →
        @CompareSmoothEigenvalues Ω Ω' _ _ n k μ ν M M' ε c (fun _ => (n : ℝ) ^ c)) ∧
      (MatchEntries μ ν M M' 3 2 →
        @CompareSmoothEigenvalues Ω Ω' _ _ n k μ ν M M' ε c
          (fun j => (n : ℝ) ^ (-A * j * c)))

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
noncomputable def claim_26 : Prop :=
  ∃ c > (0 : ℝ), ∃ A > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, 1 ≤ k →
    ∀ C C' : ℝ, 0 < C → 0 < C' → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
      (P : Measure Ω) (Q : Measure Ω') (M : Ω → HMatrix n) (M' : Ω' → HMatrix n),
      relaxedDiagonalC0 P M C C' → relaxedDiagonalC0 Q M' C C' →
      (MatchEntries P Q M M' 4 2 →
        @CompareSmoothEigenvalues Ω Ω' _ _ n k P Q M M' ε c (fun _ => (n : ℝ) ^ c)) ∧
      (MatchEntries P Q M M' 3 2 →
        @CompareSmoothEigenvalues Ω Ω' _ _ n k P Q M M' ε c (fun j => (n : ℝ) ^ (-A*j*c)))

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
noncomputable def claim_27 : Prop :=
  ∃ c > (0 : ℝ), ∃ A > (0 : ℝ),
    ∀ k : ℕ, 1 ≤ k →
    ∀ C C' : ℝ, 0 < C → 0 < C' → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
      (P : Measure Ω) (Q : Measure Ω') (M : Ω → HMatrix n) (M' : Ω' → HMatrix n),
      C0 P M C C' → C0 Q M' C C' →
      (MatchEntries P Q M M' 4 2 →
        @compareSmoothWithoutBulk Ω Ω' _ _ n k P Q M M' c (fun _ => (n : ℝ) ^ c)) ∧
      (MatchEntries P Q M M' 3 2 →
        @compareSmoothWithoutBulk Ω Ω' _ _ n k P Q M M' c (fun j => (n : ℝ) ^ (-A*j*c)))

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
noncomputable def claim_28 : Prop :=
  ∃ c > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, 1 ≤ k →
    ∀ C C' : ℝ, 0 < C → 0 < C' → ∃ N : ℕ, ∀ n ≥ N,
      ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
        (P : Measure Ω) (Q : Measure Ω') (M : Ω → HMatrix n) (M' : Ω' → HMatrix n)
        (off diag : Measure ℝ),
        Wigner P M off diag → GUE Q M' → Gaussian34Moments off →
        C0 P M C C' → C0 Q M' C C' →
        @CompareSmoothEigenvalues Ω Ω' _ _ n k P Q M M' ε c (fun _ => (n : ℝ)^c)

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def claim_29 : Prop :=
  ∀ c > (0 : ℝ), ∃ c' > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C C' : ℝ, 0 < C → 0 < C' →
    ∃ N : ℕ, ∀ n ≥ N, ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) (M : Ω → HMatrix (n + 1)),
      C0 P M C C' →
      ∀ i : Fin n, ε * (n + 1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) →
        ((i.val + 1 : ℕ) : ℝ) ≤ (1 - ε) * (n + 1 : ℝ) →
        P.real {ω | eigenvalue (fine (M ω)) i.succ -
          eigenvalue (fine (M ω)) i.castSucc ≤ (n + 1 : ℝ) ^ (-c)} ≤ (n + 1 : ℝ) ^ (-c')

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def claim_30 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (i : IndexFamily),
    (∀ n, GUE μ (M n)) → NormalizedIndices i →
    weaklyTends μ (fluctuation M i) (gaussianReal 0 1)

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def claim_31 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ) (i : IndexFamily),
    (∀ n, Wigner μ (M n) off diag) → NormalizedIndices i → Gaussian34Moments off →
    weaklyTends μ (fluctuation M i) (gaussianReal 0 1)

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
noncomputable def claim_32 : Prop :=
  ∃ c > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
    ∃ K > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (C C' : ℝ), 0 < C → 0 < C' →
      ∃ N : ℕ, ∀ n ≥ N, ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
        (P : Measure Ω) (Q : Measure Ω') (M : Ω → HMatrix n) (M' : Ω' → HMatrix n)
        (off diag : Measure ℝ),
        Wigner P M off diag → GUE Q M' → Gaussian34Moments off →
        C0 P M C C' → C0 Q M' C C' →
        ∀ (i : Fin k → Fin n) (a b : Fin k → ℝ),
          (∀ j, ε*(n:ℝ) ≤ ((i j).val+1:ℕ) ∧
            (((i j).val+1:ℕ):ℝ) ≤ (1-ε)*(n:ℝ)) →
          (∀ j, a j ≤ b j) →
          let d := (n:ℝ)^(-c/10)
          Q.real {ω | jointInterval (M' ω) i (fun j => a j+d) (fun j => b j-d)} -
              K*(n:ℝ)^(-c) ≤ P.real {ω | jointInterval (M ω) i a b} ∧
          P.real {ω | jointInterval (M ω) i a b} ≤
            Q.real {ω | jointInterval (M' ω) i (fun j => a j-d) (fun j => b j+d)} +
              K*(n:ℝ)^(-c)

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
noncomputable def claim_33 : Prop := printedLimit23 (cdf24 (gaussianReal 0 1) (gaussianReal 0 (1/2)))

theorem refute_claim_33 : ¬ claim_33 := MatrixAudit09060510LeastSingularReadback.refutePrintedTheorem23

open MatrixAudit09060510LeastSingularReadback in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Topology in
noncomputable def claim_34 : Prop :=
  ∀ (diag atom : Measure ℝ) [IsProbabilityMeasure diag] [IsProbabilityMeasure atom],
    wignerAtoms24 diag atom → moments24 atom →
      (diag ≠ gaussianReal 0 1 ∨ atom ≠ gaussianReal 0 (1/2)) → printedLimit23 (cdf24 diag atom)

theorem refute_claim_34 : ¬ claim_34 := MatrixAudit09060510LeastSingularReadback.refutePrintedCorollary24

open TVGueCountEquation20 in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def claim_35 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    (M : ∀ n, Ω → HMatrix n), (∀ n, GUE P (M n)) →
    ∀ I : ℕ → Set ℝ, (∀ n, (I n).OrdConnected) →
    ∃ K > (0 : ℝ), Tendsto (fun n : ℕ =>
      P.real {ω | K * Real.log n <
        |(intervalCount20 (M n ω) (I n) : ℝ) - (∫ x in I n, semicircle x)|}) atTop (𝓝 0)

theorem refute_claim_35 : ¬ claim_35 := TVGueCountEquation20.refutePrintedEquation20

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
open TVRandomMatrices TVBulk in
noncomputable def claim_36 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner P (M n) off diag) → Gaussian34Moments off →
    Tendsto (fun n => P.real {ω | (M n ω).val.det ≠ 0}) atTop (𝓝 1)

open MatrixAudit09060510LeastSingularReadback in
open MeasureTheory ProbabilityTheory in
noncomputable def claim_37 : Prop :=
  ∀ (diag atom : Measure ℝ) [IsProbabilityMeasure diag] [IsProbabilityMeasure atom],
    wignerAtoms24 diag atom → Integrable (fun x => x^3) atom →
    (∫ x, x^3 ∂atom) = 0 →
      (diag ≠ gaussianReal 0 1 ∨ atom ≠ gaussianReal 0 (1/2)) → printedLimit23 (cdf24 diag atom)

theorem refute_claim_37 : ¬ claim_37 := MatrixAudit09060510LeastSingularReadback.refute_printedRemark26

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices MatrixGapCorrelationReadback09060510 in
open scoped BigOperators ENNReal Topology in
noncomputable def claim_38 : Prop :=
  ∃ ν : Measure ℝ≥0∞, IsProbabilityMeasure ν ∧ ν {⊤} = 0 ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : ∀ n, Ω → HMatrix n)
      (off diag : Measure ℝ),
      (∀ n, Wigner P (M n) off diag) → (∫ x, x^3 ∂off) = 0 →
      ∀ f : BoundedContinuousFunction ℝ≥0∞ ℝ,
        Tendsto (fun n => ∫ ω, f (scaledConditionNumber (M n ω)) ∂P)
          atTop (𝓝 (∫ x, f x ∂ν))

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_39 : Prop :=
  ∀ (μ : Measure ℝ) (a b : ℝ), TVTruncatedMoments.HasMoments μ a b →
    0 ≤ b - a ^ 2 - 1

theorem prove_claim_39 : claim_39 := TVAuditedParts.proveMomentNecessity

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_40 : Prop :=
  ∀ (μ : Measure ℝ) (a b : ℝ), TVTruncatedMoments.HasMoments μ a b →
    (b - a ^ 2 - 1 = 0 ↔ TVTruncatedMoments.ExactlyTwoPoints μ)

theorem prove_claim_40 : claim_40 := TVAuditedParts.proveMomentEquality

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_41 : Prop :=
  ∀ a b : ℝ, 0 ≤ b - a ^ 2 - 1 → ∃ μ : Measure ℝ, TVTruncatedMoments.HasMoments μ a b

theorem prove_claim_41 : claim_41 := TVAuditedParts.proveMomentSufficiency

open TVMatchingConvolution in
open MeasureTheory in
open ProbabilityTheory hiding moment in
open scoped ENNReal BigOperators in
open TVTruncatedMoments in
noncomputable def claim_42 : Prop :=
  ∀ μ : Measure ℝ, UnitCentered μ → AtLeastThree μ → CanMatch μ

theorem refute_claim_42 : ¬ claim_42 := TVMatchingConvolution.printed_counterexample

open TVEarlyRemaining in
open TVRandomMatrices MatrixGapCorrelationReadback09060510 in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal Topology in
noncomputable def claim_43 : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (M : (n : ℕ) → Ω → HMatrix n)
    (G : (n : ℕ) → Ω' → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner P (M n) off diag) → (∀ n, GUE Q (G n)) → ThreeSupportPoints off →
    (∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n) ∧
    (∀ (s : ℝ) (m : ℕ), 0 ≤ s → 1 ≤ m →
      Tendsto (fun n => (∫ ω, (globalGapWithValidEndpoint s
          (sortedEigenvalues (fine (M n ω))))^m ∂P) -
        (∫ ω, (globalGapWithValidEndpoint s (sortedEigenvalues (fine (G n ω))))^m ∂Q))
        atTop (𝓝 0)) ∧
    ∀ (s : ℝ) (f : BoundedContinuousFunction ℝ ℝ), 0 ≤ s →
      Tendsto (fun n => (∫ ω, f (globalGapWithValidEndpoint s
          (sortedEigenvalues (fine (M n ω)))) ∂P) -
        (∫ ω, f (globalGapWithValidEndpoint s (sortedEigenvalues (fine (G n ω)))) ∂Q))
        atTop (𝓝 0)

theorem refute_claim_43 : ¬ claim_43 := MatrixGapCorrelationReadback09060510.refute_printedRemark31Endpoint

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def claim_44 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner μ (M n) off diag) → (∫ x, x ^ 3 ∂off) = 0 →
    ∀ c ε : ℝ, 0 < c → 0 < ε → ∃ K > (0 : ℝ), Tendsto (fun n =>
      μ.real {ω | ∃ i : Fin n,
        ε * (n : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) ∧
        ((i.val + 1 : ℕ) : ℝ) ≤ (1-ε) * (n : ℝ) ∧
        K * (n : ℝ) ^ (-1+c) <
        |eigenvalue (coarse (M n ω)) i -
          classicalLocation ((((i.val + 1 : ℕ) : ℝ)) / (n : ℝ))|}) atTop (𝓝 0)

open TVBulk in
open MeasureTheory ProbabilityTheory Filter Set in
open scoped Topology in
open TVRandomMatrices in
noncomputable def claim_45 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (M : (n : ℕ) → Ω → HMatrix n) (off diag : Measure ℝ),
    (∀ n, Wigner μ (M n) off diag) →
    (∫ x, x ^ 3 ∂off) = 0 → AtLeastThreeAtoms off →
    ∃ c > (0 : ℝ),
      Tendsto (fun n : ℕ => μ.real {ω |
        (M n ω).val.det = 0 ∨
        (n : ℝ) ^ (1-c) ≤ |Real.log ‖(M n ω).val.det‖ -
          Real.log (Real.sqrt (Nat.factorial n))|}) atTop (𝓝 0) ∧
      ∀ z : ℂ, Tendsto (fun n : ℕ => μ.real {ω |
        detShift (M n ω) z = 0 ∨
        (n : ℝ) ^ (1-c) ≤ |Real.log ‖detShift (M n ω) z‖ - (n : ℝ) / 2 * Real.log n -
          (n : ℝ) * semicirclePotential z|}) atTop (𝓝 0)

open TVGaussianExamples in
open MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
open TVRandomMatrices TVEarlyRemaining in
noncomputable def claim_46 : Prop :=
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (M : ∀ n, Ω → HMatrix n),
      ∀ n, GOE P (M n)

theorem prove_claim_46 : claim_46 := TVGaussianExamples.prove_printedExample37

open TVEarlyRemaining in
open Filter MeasureTheory ProbabilityTheory Set TVRandomMatrices MatrixGapCorrelationReadback09060510 in
open scoped BigOperators ENNReal Topology in
noncomputable def claim_47 : Prop :=
  printedTheorem38 ∧
    ∀ (Ω Ξ : Type) [MeasurableSpace Ω] [MeasurableSpace Ξ]
      (P : Measure Ω) (Q : Measure Ξ) (M : ∀ n, Ω → HMatrix n)
      (G : ∀ n, Ξ → HMatrix n) (off diag : Measure ℝ),
      (∀ n, WignerSymmetric P (M n) off diag) → (∀ n, GOE Q (G n)) →
      (∫ x, x^3 ∂off) = 0 → (∫ x, x^4 ∂off) = 3 →
      ∀ᶠ n : ℕ in atTop, PrintedNeighborDomain n

theorem refute_claim_47 : ¬ claim_47 := TVEarlyRemaining.refute_printedTheorem38InheritedEndpoints

open TVMatrixNormComparisons in
open Matrix in
open scoped BigOperators Matrix ComplexConjugate in
noncomputable def claim_48 : Prop :=
  ∀ (m n l : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin l) ℂ),
    frobenius (A*B) ≤ frobenius A * operator B ∧
    operator B ≤ frobenius B ∧
    frobenius (A*B) ≤ frobenius A * frobenius B

theorem prove_claim_48 : claim_48 := TVMatrixNormComparisons.provePrintedMatrixNormComparisons

open MatrixSpectralReadback09060510 in
open Set Matrix in
open scoped BigOperators Matrix ComplexOrder in
noncomputable def claim_49 : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (i : Fin n),
     (∀ V : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ V = i.val + 1 →
       ∃ r, actualRayleighMaximum A V r) ∧
     IsLeast {r | ∃ V : Submodule ℂ (Fin n → ℂ),
       Module.finrank ℂ V = i.val + 1 ∧ actualRayleighMaximum A V r}
       (increasingEigenvalue hA i)

theorem prove_claim_49 : claim_49 := MatrixSpectralReadback09060510.prove_printedMinimax

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexInnerProductSpace BigOperators in
noncomputable def claim_50 : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin n), increasingEigenvalue hA i - ‖B‖ ≤ increasingEigenvalue (hA.add hB) i ∧
      increasingEigenvalue (hA.add hB) i ≤ increasingEigenvalue hA i + ‖B‖

theorem prove_claim_50 : claim_50 := MatrixSpectralReadback09060510.provePrintedWeyl

open MatrixAudit09060510 in
noncomputable def claim_51 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hA : A.IsHermitian) (hMinor : (topMinor A).IsHermitian) (i : Fin n),
    ∃ j : Fin n, j.val = i.val + 1 ∧
      increasingEigenvalue hMinor i ≤ increasingEigenvalue hA i.castSucc ∧
      increasingEigenvalue hA i.castSucc ≤ increasingEigenvalue hMinor j

theorem refute_claim_51 : ¬ claim_51 := MatrixAudit09060510.refute_printedInterlacing24

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
open MatrixSpectralReadback09060510 in
noncomputable def claim_52 : Prop :=
  ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian), B.rank = 1 →
    (∀ x, 0 ≤ spectralQuadratic B x) → ∀ i j : Fin n, j.val = i.val+1 →
      increasingEigenvalue hA i ≤ increasingEigenvalue (hA.add hB) i ∧
      increasingEigenvalue (hA.add hB) i ≤ increasingEigenvalue hA j

theorem prove_claim_52 : claim_52 := TVAuditedParts.provePositiveInterlacing

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
open MatrixSpectralReadback09060510 in
noncomputable def claim_53 : Prop :=
  ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian), B.rank = 1 →
    (∀ x, spectralQuadratic B x ≤ 0) → ∀ i j : Fin n, j.val = i.val+1 →
      increasingEigenvalue hA i ≤ increasingEigenvalue (hA.add hB) j ∧
      increasingEigenvalue (hA.add hB) j ≤ increasingEigenvalue hA j

theorem prove_claim_53 : claim_53 := TVAuditedParts.proveNegativeInterlacing

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
noncomputable def claim_54 : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian),
    B.rank = 1 → ∀ I : Set ℝ, I.OrdConnected →
      |(countInterval (hA.add hB) I : ℤ) - (countInterval hA I : ℤ)| ≤ 1

theorem prove_claim_54 : claim_54 := MatrixSpectralReadback09060510.prove_printedLemma39

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
noncomputable def claim_55 : Prop :=
  ∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hA : A.IsHermitian)
    (hM : (topMinor A).IsHermitian) (u : SpectralBasis m),
    basisEigenvectors hM u → (∀ j, ⟪u j, truncatedLastCol A⟫_ℂ ≠ 0) → ∀ i : Fin (m + 1),
      (∑ j : Fin m, ‖⟪u j, truncatedLastCol A⟫_ℂ‖^2 /
        (increasingEigenvalue hM j - increasingEigenvalue hA i)) =
      (A (Fin.last m) (Fin.last m)).re - increasingEigenvalue hA i

theorem refute_claim_55 : ¬ claim_55 := MatrixSpectralReadback09060510.refute_printedLemma40

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
noncomputable def claim_56 : Prop :=
  ∀ (m : ℕ) (a : ℝ) (X : EuclideanSpace ℂ (Fin m)) (M : Matrix (Fin m) (Fin m) ℂ)
    (hM : M.IsHermitian) (hA : (frontBlock a X M).IsHermitian)
    (u : SpectralBasis m), basisEigenvectors hM u →
    ∀ (i : Fin (m + 1)) (x : ℂ) (v : EuclideanSpace ℂ (Fin m)),
      ‖(WithLp.toLp 2 (Fin.cons x (⇑v)) : EuclideanSpace ℂ (Fin (m + 1)))‖ = 1 →
      (frontBlock a X M) *ᵥ Fin.cons x (⇑v) =
        ((increasingEigenvalue hA i : ℝ) : ℂ) • Fin.cons x (⇑v) →
      (∀ j : Fin m, increasingEigenvalue hM j ≠ increasingEigenvalue hA i) →
      ‖x‖^2 = 1 / (1 + ∑ j : Fin m,
        ((increasingEigenvalue hM j - increasingEigenvalue hA i)^2)⁻¹ * ‖⟪u j, X⟫_ℂ‖^2)

theorem prove_claim_56 : claim_56 := MatrixSpectralReadback09060510.prove_printedLemma41

open MatrixAudit09060510Lemma42 in
open scoped BigOperators Matrix ComplexConjugate in
noncomputable def claim_57 : Prop :=
  ∀ (n : ℕ) (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hW : W.IsHermitian) (z : ℂ), z ∉ spectrum ℂ W →
    (∀ k, IsUnit (shifted (minor W k) z) ∧ rhsDenominator W z k ≠ 0) ∧
    transform hW z = (n + 1 : ℂ)⁻¹ * ∑ k, (rhsDenominator W z k)⁻¹

theorem refute_claim_57 : ¬ claim_57 := MatrixAudit09060510Lemma42.refute_printed42

open MatrixSpectralReadback09060510 in
open Matrix in
open scoped BigOperators InnerProductSpace in
open MeasureTheory ProbabilityTheory in
noncomputable def claim_58 : Prop := printedLemma43Tail.{u} ∧ printedLemma43Overwhelming.{u}

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
noncomputable def claim_59 : Prop :=
  ∃ L c B : ℝ, 0 < L ∧ 0 < c ∧ 0 < B ∧
    ∀ (N n : ℕ), 1 ≤ N → N ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : Fin N → Fin n → ℂ) (ζ : Fin n → Ω → ℂ) (σ C : ℝ),
      rowOrthonormal A → 0 < σ → (∀ i j, ‖A i j‖ ≤ σ) → 1 ≤ C →
      iIndepFun ζ P →
      (∀ j, Measurable (ζ j) ∧ Integrable (ζ j) P ∧
        (∫ ω, ζ j ω ∂P) = 0 ∧ Integrable (fun ω => ‖ζ j ω‖ ^ 2) P ∧
        (∫ ω, ‖ζ j ω‖ ^ 2 ∂P) = 1 ∧ Integrable (fun ω => ‖ζ j ω‖ ^ 3) P ∧
        (∫ ω, ‖ζ j ω‖ ^ 3 ∂P) ≤ C) →
      (∀ (i : Fin N) (t : ℝ), 1 ≤ t →
        P.real {ω | t ≤ ‖complexWalk A ζ ω i‖} ≤ L * (Real.exp (-c*t^2) + C*σ)) ∧
      (∀ t : ℝ, 0 < t → t ≤ Real.sqrt N →
        P.real {ω | ‖complexWalk A ζ ω‖ ≤ t} ≤
          L * ((B*t/Real.sqrt N)^((N/4 : ℕ)) + C*(N:ℝ)^4*(t^3)⁻¹*σ))

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
noncomputable def claim_60 : Prop :=
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (Z : ∀ n, Ω n → Fin n → Fin n → ℂ)
    (C cut : ℝ), 0 < C → 0 < cut → UniformExpTail Ω P Z C cut →
    Overwhelming (fun n => (P n).real {ω | ∀ i j, ‖Z n ω i j‖ ≤ (Real.log n)^(C+1)}ᶜ)

theorem prove_claim_60 : claim_60 := MatrixESDReadback09060510.prove_before27

open TVReplacement in
open Filter MeasureTheory ProbabilityTheory in
open scoped Matrix BigOperators ComplexConjugate Topology in
open TVRandomMatrices in
noncomputable def claim_61 : Prop :=
  ∃ C₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ D ≥ (0 : ℝ),
    ∀ k : ℕ, 1 ≤ k → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∃ K > (0 : ℝ),
    ∀ n ≥ N, ∀ (A : ℂ → HMatrix n) (p q : Fin n → ℂ) (idx : Fin k → Fin n),
      StrictMono idx → GoodConfiguration A p q ε C₁ idx →
    ∀ (r : ℕ), 2 ≤ r → r ≤ 4 →
    ∀ (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ᵐ z ∂μ, ‖z‖ ≤ (n : ℝ)^(1/2+ε)) →
      (∀ᵐ z ∂ν, ‖z‖ ≤ (n : ℝ)^(1/2+ε)) → Matches μ ν id id r →
    ∀ G : TestInput k → ℝ,
      let delta := |(∫ z, swapFunction A idx G z ∂μ) - (∫ z, swapFunction A idx G z ∂ν)|
      (SwapTest n ε G (fun _ => (n : ℝ)^ε) →
        delta ≤ K * (n : ℝ)^(-((r : ℝ)+1)/2 + D * ε)) ∧
      (SwapTest n ε G (fun j => (n : ℝ)^(-C * j * ε)) →
        delta ≤ K * (n : ℝ)^(-((r : ℝ)+1)/2 - ε))

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
noncomputable def claim_62 : Prop :=
  ∀ (eps eps₁ C C₁ : ℝ) (k : ℕ), 0 < eps → 0 < eps₁ → 1 ≤ C → 1 ≤ C₁ → 1 ≤ k →
    ∀ a > (0 : ℝ), ∃ B > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : ℂ → Ω → HMatrix n) (p q : Fin n) (idx : Fin k → Fin n),
      bulkSequence eps idx → zeroedMatrixLaw P (A 0) p q C →
      (∀ ω, TVReplacement.MatrixFamily (fun z => A z ω)
        (Pi.single p 1) (Pi.single q 1)) →
      P.real {ω | ¬ TVReplacement.GoodConfiguration (fun z => A z ω)
          (Pi.single p 1) (Pi.single q 1) eps₁ C₁ idx} ≤ B * (n : ℝ)^(-a)

theorem refute_claim_62 : ¬ claim_62 := TVTechnicalCounting.refute_printedProposition48

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
noncomputable def claim_63 : Prop :=
  ∃ cₘₐₓ > (0 : ℝ), ∀ c ε C C' : ℝ, 0 < c → c ≤ cₘₐₓ → 0 < ε → ε < 1 →
  0 < C → 0 < C' → ∀ k : ℕ, 1 ≤ k →
  ∃ a > (0 : ℝ), ∃ B > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (M : Ω → HMatrix n) (idx : Fin k → Fin n),
      TVRandomMatrices.C0 P M C C' →
      TVRandomMatrices.UniformBoundedAtoms P M ((Real.log n)^(C+1)) →
      upperLawContinuous P M (fun _ => True) → bulkSequence ε idx →
      ∀ j : Fin k, P.real {ω | ¬ (simpleAt (TVRandomMatrices.fine (M ω)) (idx j) ∧
        fineQ (M ω) (idx j) ≤ (n : ℝ)^c)} ≤ B * (n : ℝ)^(-a)

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
noncomputable def claim_64 : Prop := backwardPropagation51 true

theorem refute_claim_64 : ¬ claim_64 := TVTechnicalPropagation.refutePrintedLemma51Boundary

open TVTechnicalPropagation in
open MeasureTheory ProbabilityTheory Set Matrix Filter in
open scoped BigOperators Matrix ComplexConjugate Topology in
open TVRandomMatrices in
noncomputable def claim_65 : Prop :=
  ∀ eps C Ctail : ℝ, 0 < eps → 0 < C → 0 < Ctail →
  ∃ Cmin > (1 : ℝ), ∀ C₁ ≥ Cmin,
  ∃ κmax > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κmax →
  ∃ C' > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ a > (0 : ℝ), ∃ B > (0 : ℝ),
    ∀ b > (0 : ℝ), ∃ B' > (0 : ℝ), ∃ N : ℕ, ∀ n₀ ≥ N,
    ∀ n i₀ l : ℕ, transitionRange n₀ n i₀ l eps →
    ∀ (m : ℝ), 0 ≤ m →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → HMatrix (n+1))
      (U : Ω → Matrix (Fin n) (Fin n) ℂ),
      C0 P M C Ctail → UniformBoundedAtoms P M ((Real.log (n+1))^(C+1)) →
      (∀ ω, eigenbasisFor (upperLeft (transitionFine (M ω))) (U ω)) →
      let δ := (n₀:ℝ)^(-κ)
      let A := fun ω => transitionFine (M ω)
      let X := fun ω => lastColumn (A ω)
      (P.real {ω | eventI (A ω) δ C₁ ∨ eventIII (n:=n) ((M ω).val (Fin.last n) (Fin.last n)) ∨
        eventIV (A ω) δ ∨ eventV (U ω) (X ω) eps δ ∨ eventVI (X ω) δ} ≤ B*(n:ℝ)^(-a)) ∧
      (P.real {ω | ¬ delocalizedBasis (U ω) eps C'} ≤ B'*(n:ℝ)^(-b)) ∧
      ∀ (minor : HMatrix n) (basis : Matrix (Fin n) (Fin n) ℂ),
        eigenbasisFor minor basis → delocalizedBasis basis eps C' →
        let condII := P.real {ω | eventII basis (X ω) i₀ l eps C₁ m}
        let condVII := P.real {ω | eventVII basis (X ω) i₀ eps C₁ m}
        max condII condVII ≤ (2:ℝ)^(-κ*m)+(n:ℝ)^(-κ) ∧
        (C₂ ≤ (l:ℝ) → max condII condVII ≤ (2:ℝ)^(-κ*m)*(Real.log n)^(-2*C₁)+(n:ℝ)^(-κ))

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_66 : Prop :=
  ∀ {n : ℕ} (A₀ : HMatrix n) (i : Fin n), TVTechnicalCounting.simpleAt A₀ i →
    ContDiffAt ℝ ∞ (fun A => eigenvalue (realHermitianPart A) i) A₀.val

theorem prove_claim_66 : claim_66 := TVAuditedParts.proveSmoothEigenvalue

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_67 : Prop :=
  ∀ {n : ℕ} (A₀ : HMatrix n) (i : Fin n), TVTechnicalCounting.simpleAt A₀ i →
    ContDiffAt ℝ ∞ (fun A => eigProjector (realHermitianPart A) i) A₀.val

theorem prove_claim_67 : claim_67 := TVAuditedParts.proveSmoothProjection

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_68 : Prop :=
  ∀ {n : ℕ} (A₀ : HMatrix n) (i : Fin n), TVTechnicalCounting.simpleAt A₀ i →
    ContDiffAt ℝ ∞ (fun A => eigReduced (realHermitianPart A) i) A₀.val

theorem prove_claim_68 : claim_68 := TVAuditedParts.proveSmoothReduced

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_69 : Prop :=
  ∀ {n : ℕ} (A₀ : HMatrix n) (i : Fin n), TVTechnicalCounting.simpleAt A₀ i →
    ContDiffAt ℝ ∞ (fun A => TVReplacement.qValue (realHermitianPart A) i) A₀.val

theorem prove_claim_69 : claim_69 := TVAuditedParts.proveSmoothQ

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_70 : Prop :=
  ∀ {n : ℕ} (D : Set Z) (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n),
    IsOpen D → ContDiffOn ℝ ∞ A D → chartOn A U lam D i →
    ∀ z ∈ D, ∀ k l : ℕ, 1 ≤ k → l ≤ k →
      let f := fun w => lam w i
      let P := fun w => projection (U w) (fun j => j = i)
      ((mixed f z k l : ℝ) : ℂ) =
        (∑ m ∈ Finset.Icc 1 k, trace (starMatrix A P z k m l * P z)) -
        (∑ m ∈ Finset.Ico 1 k, trace (starMatrix (identityLift f) P z k m l * P z))

theorem prove_claim_70 : claim_70 := TVAuditedParts.proveLambdaJet

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_71 : Prop :=
  ∀ {n : ℕ} (D : Set Z) (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n),
    IsOpen D → ContDiffOn ℝ ∞ A D → chartOn A U lam D i →
    ∀ z ∈ D, ∀ k l : ℕ, 1 ≤ k → l ≤ k →
      let f := fun w => lam w i
      let P := fun w => projection (U w) (fun j => j = i)
      let Ri := R lam U i
      let B := fun w => A w - identityLift f w
      mixed P z k l = -Ri z * mixed A z k l * P z - P z * mixed A z k l * Ri z -
        (∑ m ∈ Finset.Ico 1 k, (Ri z * starMatrix B P z k m l * P z +
          P z * starMatrix P B z k (k-m) l * Ri z)) +
        (∑ m ∈ Finset.Ico 1 k, starMatrix P P z k m l * (1 - (2 : ℂ) • P z))

theorem prove_claim_71 : claim_71 := TVAuditedParts.proveProjectionJet

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_72 : Prop :=
  ∀ {n : ℕ} (D : Set Z) (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n),
    IsOpen D → ContDiffOn ℝ ∞ A D → chartOn A U lam D i →
    ∀ z ∈ D, ∀ k l : ℕ, 1 ≤ k → l ≤ k →
      let P := fun w => projection (U w) (fun j => j = i)
      let Ri := R lam U i
      mixed Ri z k l * P z = -(∑ m ∈ Finset.range k, starMatrix Ri P z k m l)

theorem prove_claim_72 : claim_72 := TVAuditedParts.proveReducedOnPJet

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_73 : Prop :=
  ∀ {n : ℕ} (D : Set Z) (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n),
    IsOpen D → ContDiffOn ℝ ∞ A D → chartOn A U lam D i →
    ∀ z ∈ D, ∀ k l : ℕ, 1 ≤ k → l ≤ k →
      let f := fun w => lam w i
      let P := fun w => projection (U w) (fun j => j = i)
      let Ri := R lam U i
      let B := fun w => A w - identityLift f w
      mixed Ri z k l * (1 - P z) = -mixed P z k l * Ri z -
        (∑ m ∈ Finset.range k, starMatrix Ri B z k m l * Ri z)

theorem prove_claim_73 : claim_73 := TVAuditedParts.proveReducedOnComplementJet

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_74 : Prop :=
  ∀ {n : ℕ} (D : Set Z) (A U : Z → Square n) (lam : Z → Fin n → ℝ) (i : Fin n),
    IsOpen D → ContDiffOn ℝ ∞ A D → chartOn A U lam D i →
    ∀ z ∈ D, ∀ k l : ℕ, 1 ≤ k → l ≤ k →
      let f := fun w => lam w i
      let P := fun w => projection (U w) (fun j => j = i)
      let Ri := R lam U i
      let B := fun w => A w - identityLift f w
      mixed Ri z k l = -mixed P z k l * Ri z - (∑ m ∈ Finset.range k, starMatrix Ri B z k m l * Ri z) -
        (∑ m ∈ Finset.range k, starMatrix Ri P z k m l)

theorem prove_claim_74 : claim_74 := TVAuditedParts.proveReducedJet

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_75 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D > (0 : ℝ),
    ∀ {n : ℕ} (A B C : Square n) (z : Z) (U : Z → Square n) (lam : Z → Fin n → ℝ)
      (i : Fin n) (V r : ℝ),
      A.IsHermitian → B.IsHermitian → C.IsHermitian → orderedChart A B C z lam U →
      0 < V → 0 < r → operatorDerivNorm (perturbation A B C) z 1 ≤ V →
      (∀ j ≠ i, r ≤ |lam z j - lam z i|) →
      derivNorm k (fun w => lam w i) z ≤ D*V^k*r^((1:ℤ)-k)

theorem prove_claim_75 : claim_75 := TVAuditedParts.proveLambdaBound

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_76 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D > (0 : ℝ),
    ∀ {n : ℕ} (A B C : Square n) (z : Z) (U : Z → Square n) (lam : Z → Fin n → ℝ)
      (i : Fin n) (V r : ℝ),
      A.IsHermitian → B.IsHermitian → C.IsHermitian → orderedChart A B C z lam U →
      0 < V → 0 < r → operatorDerivNorm (perturbation A B C) z 1 ≤ V →
      (∀ j ≠ i, r ≤ |lam z j - lam z i|) →
      operatorDerivNorm (fun w => projection (U w) (fun j => j = i)) z k ≤ D*V^k*r^(-(k:ℤ))

theorem prove_claim_76 : claim_76 := TVAuditedParts.proveProjectionBound

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_77 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D > (0 : ℝ),
    ∀ {n : ℕ} (A B C : Square n) (z : Z) (U : Z → Square n) (lam : Z → Fin n → ℝ)
      (i : Fin n) (V r : ℝ),
      A.IsHermitian → B.IsHermitian → C.IsHermitian → orderedChart A B C z lam U →
      0 < V → 0 < r → operatorDerivNorm (perturbation A B C) z 1 ≤ V →
      (∀ j ≠ i, r ≤ |lam z j - lam z i|) →
      operatorDerivNorm (R lam U i) z k ≤ D*V^k*r^(-(k:ℤ)-1)

theorem prove_claim_77 : claim_77 := TVAuditedParts.proveReducedBound

open TVAuditedParts in
open Matrix MeasureTheory TVRandomMatrices TVReplacement TVBetterBound TVTechnicalDerivatives in
open scoped Matrix.Norms.L2Operator Topology ContDiff in
noncomputable def claim_78 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D > (0 : ℝ),
    ∀ {n : ℕ} (A B C : Square n) (z : Z) (U : Z → Square n) (lam : Z → Fin n → ℝ)
      (i : Fin n) (V r : ℝ),
      A.IsHermitian → B.IsHermitian → C.IsHermitian → orderedChart A B C z lam U →
      0 < V → 0 < r → operatorDerivNorm (perturbation A B C) z 1 ≤ V →
      (∀ j ≠ i, r ≤ |lam z j - lam z i|) →
      derivNorm k (Q lam i) z ≤ D*n*V^k*r^(-(k:ℤ)-2)

theorem prove_claim_78 : claim_78 := TVAuditedParts.proveQBound

open TVBetterBound in
open Matrix in
noncomputable def claim_79 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ K > (0 : ℝ), ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z)
    (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ)
    (L v : ℝ), BetterInputs A B C z₀ lam U i part r c L v →
    derivNorm k (fun z => lam z i) z₀ ≤ K * L^(k-1) * v^k

theorem refute_claim_79 : ¬ claim_79 := TVBetterBound.refutePrintedLemma57Eigenvalue

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
noncomputable def claim_80 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ K > (0 : ℝ),
    ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z) (lam : Z → Fin n → ℝ) (U : Z → Square n)
      (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ) (L v : ℝ),
      BetterInputs A B C z₀ lam U i part r c L v →
      let P := fun z => projection (U z) (fun j => j = i)
      matrixDerivNorm k P z₀ (P z₀) (P z₀) ≤ K * L ^ k * v ^ k

theorem refute_claim_80 : ¬ claim_80 := TVBetterBound.refutePrintedLemma57ProjectionCore

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
noncomputable def claim_81 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ K > (0 : ℝ),
    ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z) (lam : Z → Fin n → ℝ) (U : Z → Square n)
      (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ) (L v : ℝ),
      BetterInputs A B C z₀ lam U i part r c L v →
      let P := fun z => projection (U z) (fun j => j = i)
      let band := fun α : Fin m => projection (U z₀) (fun j => part j = some α)
      ∀ α, matrixDerivNorm k P z₀ (band α) (P z₀) = matrixDerivNorm k P z₀ (P z₀) (band α) ∧
        matrixDerivNorm k P z₀ (band α) (P z₀) ≤ K * (c α / r α) * L ^ (k - 1) * v ^ k

theorem refute_claim_81 : ¬ claim_81 := TVBetterBound.refutePrintedLemma57ProjectionMixed

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
noncomputable def claim_82 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ K > (0 : ℝ),
    ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z) (lam : Z → Fin n → ℝ) (U : Z → Square n)
      (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ) (L v : ℝ),
      BetterInputs A B C z₀ lam U i part r c L v →
      let P := fun z => projection (U z) (fun j => j = i)
      let band := fun α : Fin m => projection (U z₀) (fun j => part j = some α)
      ∀ α β, matrixDerivNorm k P z₀ (band α) (band β) ≤
        K * (c α * c β / (r α * r β)) * L ^ ((k : ℤ) - 2) * v ^ k

theorem refute_claim_82 : ¬ claim_82 := TVBetterBound.refutePrintedLemma57ProjectionComplement

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
noncomputable def claim_83 : Prop :=
  ∀ k : ℕ, ∃ K > (0 : ℝ),
    ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z) (lam : Z → Fin n → ℝ) (U : Z → Square n)
      (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ) (L v : ℝ),
      BetterInputs A B C z₀ lam U i part r c L v →
      let P := projection (U z₀) (fun j => j = i)
      matrixDerivNorm k (R lam U i) z₀ P P ≤ K * L ^ (k + 1) * v ^ k

theorem refute_claim_83 : ¬ claim_83 := TVBetterBound.refutePrintedLemma57ResolventCore

open TVBetterBound in
open Filter Matrix in
open scoped ContDiff Topology in
noncomputable def claim_84 : Prop :=
  ∀ k : ℕ, ∃ K > (0 : ℝ),
    ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z) (lam : Z → Fin n → ℝ) (U : Z → Square n)
      (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ) (L v : ℝ),
      BetterInputs A B C z₀ lam U i part r c L v →
      let P := projection (U z₀) (fun j => j = i)
      let band := fun α : Fin m => projection (U z₀) (fun j => part j = some α)
      ∀ α, matrixDerivNorm k (R lam U i) z₀ (band α) P = matrixDerivNorm k (R lam U i) z₀ P (band α) ∧
        matrixDerivNorm k (R lam U i) z₀ (band α) P ≤ K * (c α / r α) * L ^ k * v ^ k

theorem refute_claim_84 : ¬ claim_84 := TVBetterBound.refutePrintedLemma57ResolventMixed

open TVBetterBound in
open Matrix in
noncomputable def claim_85 : Prop :=
  ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ (n m : ℕ) (A B C : Square n) (z₀ : Z)
    (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (part : Fin n → Option (Fin m)) (r c : Fin m → ℝ)
    (L v : ℝ), BetterInputs A B C z₀ lam U i part r c L v →
    let band := fun α : Fin m => projection (U z₀) (fun j => part j = some α)
    ∀ α β, matrixDerivNorm k (R lam U i) z₀ (band α) (band β) ≤
      K * (c α * c β / (r α * r β)) * L ^ ((k : ℤ)-1) * v^k

theorem refute_claim_85 : ¬ claim_85 := TVBetterBound.refutePrintedLemma57ComplementResolvent

open TVBetterBound in
open Matrix in
noncomputable def claim_86 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ K > (0 : ℝ), ∀ (n m : ℕ) (A : Z → Square n)
    (z₀ : Z) (p q : Fin n → ℂ) (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (part : Fin n → Option (Fin m)) (r : Fin m → ℝ)
    (d : Option (Fin m) → ℝ) (w : ℝ),
    SpecialInputs A z₀ p q lam U i part r d w →
    let L := ∑ α, d (some α) / r α
    derivNorm k (fun z => lam z i) z₀ ≤ K * L ^ (k-1) * w ^ (2*k)

theorem refute_claim_86 : ¬ claim_86 := TVBetterBound.refutePrintedCorollary58Eigenvalue

open TVBetterBound in
open Matrix in
noncomputable def claim_87 : Prop :=
  ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ (n m : ℕ) (A : Z → Square n)
    (z₀ : Z) (p q : Fin n → ℂ) (lam : Z → Fin n → ℝ) (U : Z → Square n)
    (i : Fin n) (part : Fin n → Option (Fin m)) (r : Fin m → ℝ)
    (d : Option (Fin m) → ℝ) (w : ℝ),
    SpecialInputs A z₀ p q lam U i part r d w →
    let L := ∑ α, d (some α) / r α
    derivNorm k (Q lam i) z₀ ≤ K * L ^ (k+2) * w ^ (2*k)

theorem refute_claim_87 : ¬ claim_87 := TVBetterBound.refutePrintedCorollary58Q

open MatrixAudit09060510DerivativeReadback in
open Filter MeasureTheory Set Matrix in
open scoped BigOperators Matrix ComplexConjugate Topology ContDiff in
noncomputable def claim_88 : Prop :=
  ∀ ε > (0:ℝ), ∃ C₁ > (0:ℝ), ∀ k : ℕ, 1 ≤ k →
  ∀ r : ℕ, r ≤ 10 → ∃ B > (0:ℝ), ∃ N : ℕ, ∀ m : ℕ, N ≤ Dim m →
    ∀ (A : ℂ → M m) (e f : Fin (Dim m) → ℂ) (lam : ℂ → Fin (Dim m) → ℝ) (U : ℂ → M m)
      (idx : Fin k → Fin (Dim m)) (G : TVReplacement.TestInput k → ℝ),
      StrictMono idx → goodChart59 ε C₁ A e f lam U idx →
      TVReplacement.SwapTest (Dim m) ε G (fun _ => (Dim m:ℝ)^ε) →
      (∃ z₀ : ℂ, ball59 m ε z₀ ∧ G (spectralTestInput59 lam idx z₀) ≠ 0) →
      ∀ z : ℂ, ball59 m ε z → ∀ j : Fin k,
        ‖grad59 (fun y => lam ⟨y.1,y.2⟩ (idx j)) r (z.re,z.im)‖ ≤
            B*(Dim m:ℝ)^(5*ε*r)*(Dim m:ℝ)^(-(r:ℝ)) ∧
        ‖grad59 (fun y => qIndex59 (lam ⟨y.1,y.2⟩) (idx j)) r (z.re,z.im)‖ ≤
            B*(Dim m:ℝ)^(5*ε*(r+2))*(Dim m:ℝ)^(-(r:ℝ))

theorem refute_claim_88 : ¬ claim_88 := MatrixAudit09060510DerivativeReadback.refute_printedLemma59OnChart

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
noncomputable def claim_89 : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ L U : ℝ, 0 < L ∧ 0 < U ∧
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (M : ∀ n, Ω n → HMatrix n) (K : ℕ → ℝ),
    (∀ n, SizeBound eps (K n) n → BoundedHermitianLaw (P n) (M n) (K n)) →
    UniformConcentration P M eps K ∧ UniformDensity P M eps K L U

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
noncomputable def claim_90 : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (M : ∀ n, Ω n → HMatrix n) (K : ℕ → ℝ),
    (∀ n, SizeBound eps (K n) n → BoundedHermitianLaw (P n) (M n) (K n)) →
    UniformDelocalization P M eps K D

open MatrixESDReadback09060510 in
open Filter MeasureTheory ProbabilityTheory in
open scoped BigOperators Topology Matrix in
noncomputable def claim_91 : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ L U D : ℝ, 0 < L ∧ 0 < U ∧ 0 < D ∧
  ∀ R : ℝ, 0 < R →
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (M : ∀ n, Ω n → HMatrix n) (K : ℕ → ℝ)
    (r : ∀ n, Option (SingleReplacement n)),
    (∀ n, SizeBound eps (K n) n → BoundedHermitianLaw (P n) (M n) (K n)) →
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ c, r n = some c ∧ c.magnitude ≤ R*K n) →
    let altered := fun n ω => amend (M n ω) (r n)
    UniformConcentration P altered eps K ∧ UniformDensity P altered eps K L U ∧
      UniformDelocalization P altered eps K D

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
noncomputable def claim_92 : Prop :=
  ∀ eps > (0 : ℝ), ∃ D > (0 : ℝ),
    ∀ L delta : ℝ, 0 < L → 0 < delta →
      ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
        (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
        (M : ∀ n, Ω n → HMatrix n) (eta : ℕ → ℝ),
        (∀ a > (0 : ℝ), ∃ B > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
          1/(n:ℝ) ≤ eta n → eta n ≤ 1/10 →
          ∀ z : ℂ, |z.re| ≤ L → eta n ≤ z.im →
            (P n).real {ω | delta <
              ‖matrixStieltjes (coarseScale (M n ω)) z - printSemicircleStieltjes z‖} ≤
              B*(n:ℝ)^(-a)) →
        ∀ a > (0 : ℝ), ∃ B > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
          1/(n:ℝ) ≤ eta n → eta n ≤ 1/10 →
          ∀ I : Set ℝ, I.OrdConnected → I ⊆ Set.Icc (-L+eps) (L-eps) →
            max (2*eta n) (eta n / delta * Real.log (1/delta)) ≤ volume.real I →
            (P n).real {ω | D*delta*(n:ℝ)*volume.real I <
              |(eigenvalueCount (coarseScale (M n ω)) I : ℝ) - (n:ℝ) *
                (∫ x in I, semicircleDensity x)|} ≤ B*(n:ℝ)^(-a)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
noncomputable def claim_93 : Prop :=
  ∀ eps > (0 : ℝ), ∃ D > (0 : ℝ), ∀ a > (0 : ℝ), ∃ B > (0 : ℝ),
    ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (M : Ω → HMatrix (n+1)) (K : ℝ),
      BoundedHermitianLaw P M K → SizeBound eps K (n+1) →
      ∀ (z : ℂ) (k : Fin (n+1)), z.re ≤ 2-eps/2 → 0 < z.im →
        K^2 * (Real.log (n+1))^19 / (n+1:ℝ) ≤ z.im →
        P.real {ω | D / Real.log (n+1) <
          ‖removedRowQuadratic (coarseScale (M ω)) k z - matrixStieltjes (coarseScale (M ω)) z‖} ≤
          B * (n+1:ℝ)^(-a)

open TVTechnicalCounting in
open Filter MeasureTheory ProbabilityTheory Set Matrix in
open scoped BigOperators ComplexConjugate ENNReal Topology in
open MatrixESDReadback09060510 in
noncomputable def claim_94 : Prop :=
  ∀ eps > (0 : ℝ), ∃ D > (0 : ℝ), ∀ a > (0 : ℝ), ∃ B > (0 : ℝ),
    ∃ N : ℕ, ∀ n ≥ N,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (M : Ω → HMatrix n) (K : ℝ), BoundedHermitianLaw P M K → SizeBound eps K n →
      ∀ I : Set ℝ, I.OrdConnected → ENNReal.ofReal (K^2*(Real.log n)^2/n) ≤ volume I →
        P.real {ω | ENNReal.ofReal (D*(n:ℝ)) * volume I <
          (eigenvalueCount (coarseScale (M ω)) I : ℝ≥0∞)} ≤ B * (n:ℝ)^(-a)

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
noncomputable def claim_95 : Prop :=
  ∃ q : ℂ → ℂ, SemicircleBranch q ∧
    ∀ z ∉ SemicircleCut,
      TVBulk.semicirclePotential z =
        (1 / 2 : ℝ) * (((z - q z) / (z + q z)).re) +
          Real.log ‖(q z + z) / 2‖ ∧
      coarseSemicircleStieltjes z = (-z + q z) / 2

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
noncomputable def claim_96 : Prop :=
  ∀ (n : ℕ) (P : Measure (CCoordinates n)) (F : CVector n → ℝ) (m r : ℝ),
    CProductProbability P (fun _ => {z | ‖z‖ ≤ 1}) →
    convexLipschitz F → IsMedian P (F ∘ toEuclid n) m → 0 ≤ r →
    concentrationBound P F m r 1

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
noncomputable def claim_97 : Prop :=
  ∀ (n : ℕ) (U : Fin n → Set ℂ) (P : Measure (CCoordinates n))
    (F : CVector n → ℝ) (m r : ℝ),
    (∀ i, Metric.diam (U i) = 2) → CProductProbability P U →
    convexLipschitz F → IsMedian P (F ∘ toEuclid n) m → 0 ≤ r →
    concentrationBound P F m r 1

open TVAppendixRemaining in
open Filter MeasureTheory ProbabilityTheory Set in
open scoped BigOperators ENNReal NNReal Matrix Topology in
noncomputable def claim_98 : Prop :=
  ∀ (n : ℕ) (P : Measure (CCoordinates n)) (F : CVector n → ℝ) (m r K : ℝ),
    0 < K → CProductProbability P (fun _ => {z | ‖z‖ ≤ K}) →
    convexLipschitz F → IsMedian P (F ∘ toEuclid n) m → 0 < r →
    concentrationBound P F m r K

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
noncomputable def claim_99 : Prop :=
  ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : Fin n → V N) (ζ : Fin n → Ω → ℂ) (C : ℝ),
      input71 μ ζ C → ∃! M : Mat N, covariance71 μ (sum71 v ζ) M

theorem prove_claim_99 : claim_99 := MatrixAudit09060510BerryReadback.provePrintedCovarianceDefinition71

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
noncomputable def claim_100 : Prop :=
  ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : Fin n → V N) (ζ : Fin n → Ω → ℂ) (C : ℝ),
      input71 μ ζ C → ∀ M : Mat N, M.PosSemidef → covariance71 μ (sum71 v ζ) M →
      matchesPrintedCovariance71 (n := n) (gauss71 M) μ (sum71 v ζ) M

theorem refute_claim_100 : ¬ claim_100 := MatrixAudit09060510BerryReadback.refutePrintedGaussianMomentEquality71

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
noncomputable def claim_101 : Prop :=
  ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : Fin n → V N) (ζ : Fin n → Ω → ℂ) (C : ℝ),
      input71 μ ζ C → ∀ M : Mat N, M.PosSemidef → covariance71 μ (sum71 v ζ) M →
      M.det ≠ 0 → gauss71 M = volume.withDensity (printedDensity71 n M)

theorem refute_claim_101 : ¬ claim_101 := MatrixAudit09060510BerryReadback.refutePrintedNonsingularDensity71

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
noncomputable def claim_102 : Prop :=
  ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : Fin n → V N) (ζ : Fin n → Ω → ℂ) (C : ℝ),
      input71 μ ζ C → ∀ M : Mat N, M.PosSemidef → covariance71 μ (sum71 v ζ) M →
      M.det = 0 → ∀ f : BoundedContinuousFunction (E N) ℝ,
      Tendsto (fun t : ℝ =>
        ∫ x, f x ∂volume.withDensity (printedDensity71 n (M + t • (1 : Mat N))))
        (𝓝[>] (0:ℝ)) (𝓝 (∫ x, f x ∂gauss71 M))

theorem refute_claim_102 : ¬ claim_102 := MatrixAudit09060510BerryReadback.refutePrintedSingularDensity71

open MatrixAudit09060510BerryReadback in
open MeasureTheory ProbabilityTheory in
open Filter in
open scoped BigOperators Matrix RealInnerProductSpace ENNReal NNReal Topology in
noncomputable def claim_103 : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (N n : ℕ), 1 ≤ N → 1 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : Fin n → V N) (ζ : Fin n → Ω → ℂ) (C : ℝ),
      input71 μ ζ C → ∀ M : Mat N, M.PosSemidef → covariance71 μ (sum71 v ζ) M →
      ∀ (ε : ℝ) (U : Set (E N)), 0 < ε → MeasurableSet U →
        let err : ℝ := A*C*(N:ℝ)^(3/2:ℝ)*(ε^3)⁻¹ * ∑ j, ‖v j‖^3
        μ.real {ω | sum71 v ζ ω ∈ U} ≤ (gauss71 M).real (U ∪ boundaryTube71 ε U) + err ∧
        (gauss71 M).real (U \ boundaryTube71 ε U) - err ≤ μ.real {ω | sum71 v ζ ω ∈ U}

end Audit.A4283

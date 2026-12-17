import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.IntervalCases
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.ClusterPt
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Probability.Moments.Covariance
import Mathlib.Algebra.MvPolynomial.Funext

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6048

open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
abbrev KakeyaGaussianReadback.Vec (d : ℕ) := Fin d → ℝ
open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
abbrev KakeyaGaussianReadback.SqMat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
instance KakeyaGaussianReadback.matrixMeasurableSpace (d : ℕ) : MeasurableSpace (SqMat d) :=
  inferInstanceAs (MeasurableSpace (Fin d → Fin d → ℝ))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
instance KakeyaGaussianReadback.matrixMeasurableSingleton (d : ℕ) : MeasurableSingletonClass (SqMat d) :=
  inferInstanceAs (MeasurableSingletonClass (Fin d → Fin d → ℝ))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.quad {d : ℕ} (A : SqMat d) (x : Vec d) : ℝ :=
  dotProduct x (A *ᵥ x)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.CompactlyCarried {α : Type*} [TopologicalSpace α] [MeasurableSpace α] (μ : Measure α) : Prop :=
  ∃ K : Set α, IsCompact K ∧ μ Kᶜ = 0

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.gaussian {d : ℕ} (A : SqMat d) (t : ℝ) (x v : Vec d) : ℝ :=
  Real.exp (-Real.pi * quad A (x - t • v))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.fixedGaussian {d : ℕ} (A : SqMat d) (μ : Measure (Vec d)) (t : ℝ)
    (x : Vec d) : ℝ :=
  ∫ v, gaussian A t x v ∂μ

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.movingGaussian {d : ℕ} (ν : Measure (SqMat d × Vec d)) (t : ℝ)
    (x : Vec d) : ℝ :=
  ∫ av, gaussian av.1 t x av.2 ∂ν

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.QFixed {d n : ℕ} (A : Fin n → SqMat d) (μ : Fin n → Measure (Vec d))
    (p : Fin n → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (∏ j, fixedGaussian (A j) (μ j) t x ^ p j)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.QMoving {d n : ℕ} (ν : Fin n → Measure (SqMat d × Vec d))
    (p : Fin n → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (∏ j, movingGaussian (ν j) t x ^ p j)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.weighted {d n : ℕ} (A : Fin n → SqMat d) (p : Fin n → ℝ) : SqMat d :=
  ∑ j, p j • A j

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.FixedAssumptions {d n : ℕ} (A : Fin n → SqMat d) (μ : Fin n → Measure (Vec d))
    (p : Fin n → ℝ) : Prop :=
  (∀ j, (A j).PosSemidef ∧ IsFiniteMeasure (μ j) ∧ CompactlyCarried (μ j) ∧ 0 < p j) ∧
    (weighted A p).det ≠ 0 ∧ (∀ j, (weighted A p - A j).PosSemidef)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.proposition31 : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 1 ≤ n →
    ∀ A : Fin n → SqMat d, ∀ μ : Fin n → Measure (Vec d), ∀ p : Fin n → ℝ,
      FixedAssumptions A μ p → AntitoneOn (QFixed A μ p) (Set.Ici 0)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.corollary32 : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 1 ≤ n →
    ∀ A : Fin n → SqMat d, ∀ μ : Fin n → Measure (Vec d), ∀ p : Fin n → ℝ,
      FixedAssumptions A μ p →
        QFixed A μ p 1 ≤ QFixed A μ p 0 ∧
        QFixed A μ p 0 = ENNReal.ofReal
          (Real.sqrt (1 / (weighted A p).det) *
            ∏ j, (μ j Set.univ).toReal ^ p j)


open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.printedGreater {d : ℕ} (A B : SqMat d) : Prop := (B - A).PosDef



open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
open scoped Matrix.Norms.L2Operator in
noncomputable def KakeyaGaussianReadback.opNorm {d : ℕ} (A : SqMat d) : ℝ := ‖A‖

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
open scoped Matrix.Norms.L2Operator in
lemma KakeyaGaussianReadback.opNorm_zero (d : ℕ) : opNorm (0 : SqMat d) = 0 := norm_zero


open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
open scoped Matrix.Norms.L2Operator in
theorem KakeyaGaussianReadback.squareRootError {d : ℕ} {B D : SqMat d} {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (h : opNorm (B - D) ≤ ε) :
    opNorm (B ^ 2 - D ^ 2) ≤ (2 * opNorm D + 1) * ε := by
  change ‖B ^ 2 - D ^ 2‖ ≤ (2 * ‖D‖ + 1) * ε
  change ‖B - D‖ ≤ ε at h
  have hB : ‖B‖ ≤ ‖D‖ + ε := by
    calc
      ‖B‖ = ‖(B - D) + D‖ := by rw [sub_add_cancel]
      _ ≤ ‖B - D‖ + ‖D‖ := norm_add_le _ _
      _ ≤ ‖D‖ + ε := by linarith
  have hId : B ^ 2 - D ^ 2 = B * (B - D) + (B - D) * D := by
    rw [pow_two, pow_two, mul_sub, sub_mul]
    abel
  calc
    ‖B ^ 2 - D ^ 2‖ = ‖B * (B - D) + (B - D) * D‖ := congrArg norm hId
    _ ≤ ‖B * (B - D)‖ + ‖(B - D) * D‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖B - D‖ + ‖B - D‖ * ‖D‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (‖D‖ + ε) * ε + ε * ‖D‖ :=
      add_le_add (mul_le_mul hB h (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    _ ≤ (2 * ‖D‖ + 1) * ε := by nlinarith [mul_nonneg hε (sub_nonneg.mpr hε')]


open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.Near {d : ℕ} (ε : ℝ) (A M : SqMat d) : Prop :=
  A.PosSemidef ∧ ∃ B D : SqMat d, B.PosSemidef ∧ D.PosSemidef ∧
    B ^ 2 = A ∧ D ^ 2 = M ∧ opNorm (B - D) ≤ ε

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.MovingAssumptions {d n : ℕ} (M : Fin n → SqMat d)
    (ν : Fin n → Measure (SqMat d × Vec d)) (ε : ℝ) : Prop :=
  ∀ j, IsFiniteMeasure (ν j) ∧ CompactlyCarried (ν j) ∧
    (∀ᵐ av ∂ν j, Near ε av.1 (M j))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.PrintedGap {d n : ℕ} (M : Fin n → SqMat d) (p : Fin n → ℝ) : Prop :=
  (∀ j, (M j).PosSemidef ∧ 0 < p j) ∧
  (weighted M p).det ≠ 0 ∧ (∀ j, printedGreater (weighted M p) (M j))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.proposition41 : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ M : Fin n → SqMat d, ∀ p : Fin n → ℝ,
    PrintedGap M p → ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ν : Fin n → Measure (SqMat d × Vec d),
        MovingAssumptions M ν ε →
          ∀ t : ℝ, 0 ≤ t → QMoving ν p t ≤ ENNReal.ofReal (1 + C * ε) * QMoving ν p 0

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.corollary42 : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ M : Fin n → SqMat d, ∀ p : Fin n → ℝ,
    PrintedGap M p → ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ν : Fin n → Measure (SqMat d × Vec d),
        MovingAssumptions M ν ε →
          QMoving ν p 1 ≤ ENNReal.ofReal
            ((1 + C * ε) * Real.sqrt (1 / (weighted M p).det) *
              ∏ j, (ν j Set.univ).toReal ^ p j)


open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.Scalar.G (x : ℝ) : ℝ := Real.exp (-Real.pi * x ^ 2)

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.Scalar.H (x : ℝ) : ℝ := Real.exp (-(Real.pi / 2) * x ^ 2)

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.Scalar.F (t x : ℝ) : ℝ := Real.sqrt ((G (x - t) + G (x + t)) / 2)

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.Scalar.Avg (t x : ℝ) : ℝ := (H (x - t) + H (x + t)) / 2

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.Scalar.integralF (t : ℝ) : ℝ := ∫ x, F t x

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.H_sq (x : ℝ) : H x ^ 2 = G x := by
  rw [H, G, pow_two, ← Real.exp_add]
  congr 1
  ring

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.J_nonneg (x : ℝ) : 0 ≤ H x := (Real.exp_pos _).le

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.sqrtG (x : ℝ) : Real.sqrt (G x) = H x := by
  rw [← H_sq, Real.sqrt_sq (J_nonneg x)]

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.avg_le_F (t x : ℝ) : Avg t x ≤ F t x := by
  apply Real.le_sqrt_of_sq_le
  unfold Avg
  nlinarith only [H_sq (x - t), H_sq (x + t), sq_nonneg (H (x - t) - H (x + t))]

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.F_le_sum (t x : ℝ) : F t x ≤ H (x - t) + H (x + t) := by
  apply (Real.sqrt_le_left (add_nonneg (J_nonneg _) (J_nonneg _))).2
  nlinarith only [H_sq (x - t), H_sq (x + t),
    mul_nonneg (J_nonneg (x - t)) (J_nonneg (x + t)), sq_nonneg (H (x - t)),
      sq_nonneg (H (x + t))]

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.integral_H : (∫ x, H x) = Real.sqrt 2 := by
  unfold H
  rw [integral_gaussian]
  congr 1
  field_simp [Real.pi_ne_zero]

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.integrable_H : Integrable H :=
  integrable_exp_neg_mul_sq (by positivity)

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.integrable_H_sub (t : ℝ) : Integrable (fun x => H (x - t)) := by
  simpa only [sub_eq_add_neg] using integrable_H.comp_add_right (-t)

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.integrable_H_add (t : ℝ) : Integrable (fun x => H (x + t)) :=
  integrable_H.comp_add_right t

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.continuous_F (t : ℝ) : Continuous (F t) := by
  unfold F G
  fun_prop

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.integrable_F (t : ℝ) : Integrable (F t) := by
  apply ((integrable_H_sub t).add (integrable_H_add t)).mono' (continuous_F t).aestronglyMeasurable
  filter_upwards with x
  change ‖Real.sqrt ((G (x - t) + G (x + t)) / 2)‖ ≤ _
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact F_le_sum t x

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.integrable_Avg (t : ℝ) : Integrable (Avg t) :=
  ((integrable_H_sub t).add (integrable_H_add t)).div_const 2

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.integral_Avg (t : ℝ) : (∫ x, Avg t x) = Real.sqrt 2 := by
  have h := integral_add (integrable_H_sub t) (integrable_H_add t)
  have hs : (∫ x : ℝ, H (x - t)) = ∫ x, H x := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self H (-t)
  unfold Avg
  rw [integral_div, h, hs, integral_add_right_eq_self H t, integral_H]
  ring

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.initial : integralF 0 = Real.sqrt 2 := by
  have h : F 0 = H := by
    funext x
    unfold F
    simp only [sub_zero, add_zero]
    rw [show (G x + G x) / 2 = G x by ring, sqrtG]
  rw [integralF, h, integral_H]

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.increases_strictly : integralF 0 < integralF 1 := by
  have hH : H (1 - 1) ≠ H (1 + 1) := by
    have h : H (1 + 1) < H (1 - 1) := by
      unfold H
      apply Real.exp_lt_exp.mpr
      norm_num
      linarith [Real.pi_pos]
    exact h.ne'
  have hlt : Avg 1 1 < F 1 1 := by
    unfold F
    have hAvg : 0 ≤ Avg 1 1 := div_nonneg (add_nonneg (J_nonneg _) (J_nonneg _)) (by norm_num)
    have hP : 0 < (H (1 - 1) - H (1 + 1)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hH)
    rw [← Real.sqrt_sq hAvg]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    have hEq : (G (1 - 1) + G (1 + 1)) / 2 - (Avg 1 1) ^ 2 =
        (H (1 - 1) - H (1 + 1)) ^ 2 / 4 := by
      unfold Avg
      rw [← H_sq (1 - 1), ← H_sq (1 + 1)]
      ring
    apply sub_pos.mp
    rw [hEq]
    exact div_pos hP (by norm_num)
  have hCont : Continuous (fun x : ℝ => F 1 x - Avg 1 x) := by
    apply (continuous_F 1).sub
    unfold Avg H
    fun_prop
  have hI : Integrable (fun x : ℝ => F 1 x - Avg 1 x) := (integrable_F 1).sub (integrable_Avg 1)
  have hPos : 0 < ∫ x : ℝ, F 1 x - Avg 1 x :=
    integral_pos_of_integrable_nonneg_ne_zero hCont hI
      (fun x => sub_nonneg.mpr (avg_le_F 1 x)) (sub_ne_zero.mpr hlt.ne')
  rw [integral_sub (integrable_F 1) (integrable_Avg 1), integral_Avg] at hPos
  rw [initial]
  exact sub_pos.mp hPos

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.no_factor :
    ∀ C ε₀ : ℝ, 0 < C → 0 < ε₀ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧
      ¬ integralF 1 ≤ (1 + C * ε) * integralF 0 := by
  intro C ε₀ hC hε₀
  let δ := integralF 1 - integralF 0
  have hδ : 0 < δ := sub_pos.mpr increases_strictly
  have h0 : 0 < integralF 0 := by rw [initial]; positivity
  let ε := min (ε₀ / 2) (δ / (2 * C * integralF 0))
  have hp : 0 < ε := lt_min (by positivity) (div_pos hδ (by positivity))
  have hε : ε ≤ ε₀ := (min_le_left _ _).trans (by linarith)
  have hd : ε * (2 * C * integralF 0) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < 2 * C * integralF 0)).mp (min_le_right _ _)
  refine ⟨ε, hp, hε, ?_⟩
  intro h
  dsimp [δ] at hd hδ
  nlinarith only [hd, h, hδ]

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
abbrev KakeyaGaussianReadback.Scalar.Param := SqMat 1 × Vec 1

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.Scalar.v (t : ℝ) : Vec 1 := fun _ => t

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.Scalar.plusAtom : Param := (1, v 1)

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.Scalar.minusAtom : Param := (1, v (-1))

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.Scalar.half : ℝ≥0∞ := ENNReal.ofReal (1 / 2)

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.Scalar.twoAtomLaw : Measure Param :=
  half • Measure.dirac plusAtom + half • Measure.dirac minusAtom

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.law_null (S : Set Param) (h₁ : plusAtom ∉ S) (h₂ : minusAtom ∉ S) :
    twoAtomLaw S = 0 := by
  simp [twoAtomLaw, add_apply, smul_apply, h₁, h₂]

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.half_sum : half + half = 1 := by
  unfold half
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one]

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.law_probability : IsProbabilityMeasure twoAtomLaw := by
  constructor
  simpa [twoAtomLaw, add_apply, smul_apply] using half_sum

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.law_compact : CompactlyCarried twoAtomLaw := by
  refine ⟨{plusAtom, minusAtom}, isCompact_singleton.insert _, ?_⟩
  apply law_null
  all_goals simp

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.mat_near (ε : ℝ) (hε : 0 ≤ ε) : Near ε (1 : SqMat 1) 1 := by
  refine ⟨Matrix.PosSemidef.one, 1, 1, Matrix.PosSemidef.one, Matrix.PosSemidef.one,
    by simp, by simp, ?_⟩
  simpa only [sub_self, opNorm_zero] using hε

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.law_assumptions (ε : ℝ) (hε : 0 ≤ ε) :
    MovingAssumptions (fun _ : Fin 1 => 1) (fun _ => twoAtomLaw) ε := by
  let _ : IsProbabilityMeasure twoAtomLaw := law_probability
  intro j
  refine ⟨inferInstance, law_compact, ?_⟩
  rw [ae_iff]
  apply law_null
  · simpa [plusAtom] using mat_near ε hε
  · simpa [minusAtom] using mat_near ε hε

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.weighted_single :
    weighted (fun _ : Fin 1 => (1 : SqMat 1)) (fun _ => (1 / 2 : ℝ)) =
      (1 / 2 : ℝ) • (1 : SqMat 1) := by
  simp [weighted]

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.det_single :
    (weighted (fun _ : Fin 1 => (1 : SqMat 1)) (fun _ => (1 / 2 : ℝ))).det = 1 / 2 := by
  rw [weighted_single, Matrix.det_fin_one]
  simp

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.gap_printed :
    PrintedGap (fun _ : Fin 1 => (1 : SqMat 1)) (fun _ => (1 / 2 : ℝ)) := by
  refine ⟨fun _ => ⟨Matrix.PosSemidef.one, by norm_num⟩, by rw [det_single]; norm_num, ?_⟩
  intro j
  unfold printedGreater
  rw [weighted_single, show (1 : SqMat 1) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 by
    ext i k
    fin_cases i
    fin_cases k
    norm_num]
  exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.on_atom (t : ℝ) (x : Vec 1) (q : ℝ) :
    gaussian (1 : SqMat 1) t x (v q) = G (x 0 - t * q) := by
  simp [gaussian, G, quad, dotProduct, v, pow_two]

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.eval_law (t : ℝ) (x : Vec 1) :
    movingGaussian twoAtomLaw t x = (G (x 0 - t) + G (x 0 + t)) / 2 := by
  let g := fun av : Param => gaussian av.1 t x av.2
  have hi (a : Param) : Integrable g (half • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change (∫ av, g av ∂(half • Measure.dirac plusAtom + half • Measure.dirac minusAtom)) = _
  rw [integral_add_measure (hi plusAtom) (hi minusAtom)]
  simp only [integral_smul_measure, integral_dirac, half, ENNReal.toReal_ofReal
    (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul, g, plusAtom, minusAtom,
      on_atom, mul_one, mul_neg, sub_neg_eq_add]
  ring

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
lemma KakeyaGaussianReadback.Scalar.Q_single (t : ℝ) :
    QMoving (fun _ : Fin 1 => twoAtomLaw) (fun _ => (1 / 2 : ℝ)) t =
      ENNReal.ofReal (integralF t) := by
  unfold QMoving
  simp only [Fin.prod_univ_one, eval_law, ← Real.sqrt_eq_rpow]
  change (∫⁻ x : Vec 1, ENNReal.ofReal (F t (x 0))) = _
  have hMP := volume_preserving_funUnique (Fin 1) ℝ
  have hComp : (∫⁻ x : Vec 1, ENNReal.ofReal (F t (x 0))) =
      ∫⁻ y : ℝ, ENNReal.ofReal (F t y) :=
    hMP.lintegral_comp (ENNReal.measurable_ofReal.comp (continuous_F t).measurable)
  rw [hComp]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_F t)
    (Filter.Eventually.of_forall (fun _ => Real.sqrt_nonneg _))).symm

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
theorem KakeyaGaussianReadback.Scalar.proposition41_counterexample : ¬ proposition41 := by
  intro H41
  obtain ⟨ε₀, C, hε₀, hC, hBound⟩ := H41 1 1 (by decide) (by decide)
    (fun _ => 1) (fun _ => 1 / 2) gap_printed
  obtain ⟨ε, hε, hε', hFail⟩ := no_factor C ε₀ hC hε₀
  have h := hBound ε hε hε' (fun _ => twoAtomLaw) (law_assumptions ε hε.le) 1 zero_le_one
  rw [Q_single, Q_single, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + C * ε)] at h
  exact hFail ((ENNReal.ofReal_le_ofReal_iff (by rw [initial]; positivity)).mp h)

open KakeyaGaussianReadback KakeyaGaussianReadback.Scalar in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
theorem KakeyaGaussianReadback.Scalar.corollary42_counterexample : ¬ corollary42 := by
  intro H42
  obtain ⟨ε₀, C, hε₀, hC, hBound⟩ := H42 1 1 (by decide) (by decide)
    (fun _ => 1) (fun _ => 1 / 2) gap_printed
  obtain ⟨ε, hε, hε', hFail⟩ := no_factor C ε₀ hC hε₀
  let _ : IsProbabilityMeasure twoAtomLaw := law_probability
  have h := hBound ε hε hε' (fun _ => twoAtomLaw) (law_assumptions ε hε.le)
  rw [Q_single, det_single] at h
  have hEq : ((1 + C * ε) * Real.sqrt (1 / (1 / 2)) *
      ∏ _j : Fin 1, (twoAtomLaw Set.univ).toReal ^ (1 / 2 : ℝ)) =
      (1 + C * ε) * integralF 0 := by
    rw [initial]
    norm_num
  rw [hEq] at h
  exact hFail ((ENNReal.ofReal_le_ofReal_iff (by rw [initial]; positivity)).mp h)




open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.admissibleMatrices46 {d : ℕ} (W : Fin d → Set (SqMat d)) : Prop :=
  (∀ j A, A ∈ W j → A.PosSemidef ∧ A.rank = d - 1) ∧
  (∀ A : Fin d → SqMat d, (∀ j, A j ∈ W j) →
    (⨆ j, LinearMap.ker (A j).mulVecLin) = ⊤)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.endpointExponent46 (d : ℕ) (_j : Fin d) : ℝ := 1 / ((d : ℝ) - 1)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.restrictLaw46 {d : ℕ} (W : Set (SqMat d))
    (ν : Measure (W × Vec d)) : Measure (SqMat d × Vec d) :=
  Measure.map (fun av => (av.1.val,av.2)) ν

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
def KakeyaGaussianReadback.printedProposition46 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ W : Fin d → Set (SqMat d),
    admissibleMatrices46 W →
    (∀ ν : ∀ i, Measure (W i × Vec d),
      let μ := fun j => restrictLaw46 (W j) (ν j)
      QMoving μ (endpointExponent46 d) 1 ≤ QMoving μ (endpointExponent46 d) 0) →
    d = 2 ∨ ∃ A : Fin d → SqMat d, ∀ j,
      W j = {A j} ∧ (weighted A (endpointExponent46 d) - A j).PosSemidef

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
theorem KakeyaGaussianReadback.refutePrintedProposition46 : ¬ printedProposition46 := by
  intro h
  let W : Fin 3 → Set (SqMat 3) := fun _ => ∅
  have hW : admissibleMatrices46 W := by
    refine ⟨by simp [W],?_⟩
    intro A hA
    exact False.elim (hA 0)
  have h0 (ν : ∀ i, Measure (W i × Vec 3)) (j : Fin 3) :
      restrictLaw46 (W j) (ν j) = 0 := by
    have : IsEmpty ((W j) × Vec 3) := ⟨fun x => x.1.property⟩
    rw [Measure.eq_zero_of_isEmpty (ν j), restrictLaw46, Measure.map_zero]
  have hm (ν : ∀ i, Measure (W i × Vec 3)) (t : ℝ) :
      QMoving (fun j => restrictLaw46 (W j) (ν j)) (endpointExponent46 3) t = 0 := by
    unfold QMoving
    have hp (x : Vec 3) : (∏ j : Fin 3, movingGaussian (restrictLaw46 (W j) (ν j)) t x ^
          endpointExponent46 3 j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3))
      rw [h0, movingGaussian, integral_zero_measure, Real.zero_rpow]
      norm_num [endpointExponent46]
    simp [hp]
  have hh := h 3 (by decide) W hW (fun ν => by dsimp; rw [hm,hm])
  rcases hh with hd | ⟨A,hA⟩
  · norm_num at hd
  · have hmem : A 0 ∈ W 0 := by rw [(hA 0).1]; simp
    exact hmem



open Set in
open scoped BigOperators in
abbrev BCJTJoints.Space := Fin 3 → ℝ

open BCJTJoints in
open Set in
open scoped BigOperators in
def BCJTJoints.affine (p v : Space) : Set Space :=
  {q | ∃ s : ℝ, q = p + s • v}

open BCJTJoints in
open Set in
open scoped BigOperators in
def BCJTJoints.IsLine (l : Set Space) : Prop :=
  ∃ p v : Space, v ≠ 0 ∧ l = affine p v

open BCJTJoints in
open Set in
open scoped BigOperators in
def BCJTJoints.IsJoint (L : Finset (Set Space)) (p : Space) : Prop :=
  ∃ directions : Fin 3 → Space,
    LinearIndependent ℝ directions ∧ ∀ i, affine p (directions i) ∈ L

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.recenter {l : Set Space} (hl : IsLine l) {p : Space} (hp : p ∈ l) :
    ∃ v ≠ (0 : Space), l = affine p v := by
  obtain ⟨o,v,hv,rfl⟩ := hl
  obtain ⟨a,rfl⟩ := hp
  refine ⟨v,hv,?_⟩
  ext q
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b - a, by module⟩
  · rintro ⟨b,rfl⟩
    exact ⟨a + b, by module⟩

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.direction_eq_if_two {p q u v : Space} (hpq : p ≠ q)
    (hq1 : q ∈ affine p u) (hq2 : q ∈ affine p v) :
    affine p u = affine p v := by
  obtain ⟨a, ha⟩ := hq1
  obtain ⟨b, hb⟩ := hq2
  have han : a ≠ 0 := by
    intro h
    exact hpq (by simpa [h] using ha.symm)
  have hbn : b ≠ 0 := by
    intro h
    exact hpq (by simpa [h] using hb.symm)
  have huv : a • u = b • v := add_left_cancel (ha.symm.trans hb)
  have hvu : b • v = a • u := huv.symm
  have h1 : u = (b / a) • v := by
    calc
      u = a⁻¹ • (a • u) := by rw [smul_smul, inv_mul_cancel₀ han, one_smul]
      _ = (b / a) • v := by rw [huv, smul_smul, div_eq_mul_inv, mul_comm b]
  have h2 : v = (a / b) • u := by
    calc
      v = b⁻¹ • (b • v) := by rw [smul_smul, inv_mul_cancel₀ hbn, one_smul]
      _ = (a / b) • u := by rw [hvu, smul_smul, div_eq_mul_inv, mul_comm a]
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s * (b / a), by rw [← smul_smul, ← h1]⟩
  · rintro ⟨s,rfl⟩
    exact ⟨s * (a / b), by rw [← smul_smul, ← h2]⟩

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.unique_intersection {l k : Set Space} (hl : IsLine l) (hk : IsLine k)
    (hne : l ≠ k) {p q : Space} (hp1 : p ∈ l) (hp2 : p ∈ k)
    (hq1 : q ∈ l) (hq2 : q ∈ k) : p = q := by
  by_contra h
  obtain ⟨u, _, hu⟩ := recenter hl hp1
  obtain ⟨v, _, hv⟩ := recenter hk hp2
  rw [hu] at hq1
  rw [hv] at hq2
  exact hne (hu.trans ((direction_eq_if_two h hq1 hq2).trans hv.symm))

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.center_mem (p x : Space) : p ∈ affine p x :=
  ⟨0, by simp⟩

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.line_pair {L : Finset (Set Space)} {p : Space} (hp : IsJoint L p) :
    ∃ l k : L, (l.val ≠ k.val) ∧ p ∈ l.val ∧ p ∈ k.val := by
  obtain ⟨d, hd, hL⟩ := hp
  refine ⟨⟨affine p (d 0),hL 0⟩,⟨affine p (d 1),hL 1⟩,?_ ,
    center_mem p _,center_mem p _⟩
  intro h
  change affine p (d 0) = affine p (d 1) at h
  have hpoint : p + d 0 ∈ affine p (d 1) := by
    rw [← h]
    exact ⟨1,by simp⟩
  obtain ⟨a, ha⟩ := hpoint
  have hsmul := add_left_cancel ha
  have hnot := hd.notMem_span_image (show (0 : Fin 3) ∉ ({1} : Set (Fin 3)) by decide)
  apply hnot
  rw [hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp, rfl⟩)

open BCJTJoints in
open Set in
open scoped BigOperators in
noncomputable def BCJTJoints.selectedPair {L : Finset (Set Space)}
    (p : {p // IsJoint L p}) : L × L :=
  let h := line_pair p.property
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.selectedPairSpec {L : Finset (Set Space)}
    (p : {p // IsJoint L p}) :
    (selectedPair p).1.val ≠ (selectedPair p).2.val ∧
    p.val ∈ (selectedPair p).1.val ∧ p.val ∈ (selectedPair p).2.val :=
  Classical.choose_spec (Classical.choose_spec (line_pair p.property))

open BCJTJoints in
open Set in
open scoped BigOperators in
def BCJTJoints.printedQuadraticJointUpper : Prop :=
  ∀ (L : Finset (Set Space)), (∀ l ∈ L, IsLine l) →
    Set.Finite {p | IsJoint L p} ∧ Nat.card {p // IsJoint L p} ≤ L.card ^ 2

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.provePrintedQuadraticJointUpper : printedQuadraticJointUpper := by
  intro L hL
  have hinj : Function.Injective (selectedPair (L:=L)) := by
    intro p q h
    obtain ⟨hne,hp1,hp2⟩ := selectedPairSpec p
    have hq := selectedPairSpec q
    rw [← h] at hq
    apply Subtype.ext
    exact unique_intersection (hL _ (selectedPair p).1.property)
      (hL _ (selectedPair p).2.property) hne hp1 hp2 hq.2.1 hq.2.2
  have := Finite.of_injective _ hinj
  exact ⟨Set.toFinite _, by
    simpa [Nat.card_eq_fintype_card, pow_two] using
      Nat.card_le_card_of_injective (selectedPair (L:=L)) hinj⟩


open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.shift_affine (p v : Space) (a : ℝ) :
    affine (p + a • v) v = affine p v := by
  ext q
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨a + b, by module⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b - a, by module⟩

open BCJTJoints in
open Set in
open scoped BigOperators in
noncomputable def BCJTJoints.axis (i : Fin 3) : Space := (Pi.basisFun ℝ (Fin 3)) i

open BCJTJoints in
open Set in
open scoped BigOperators in
noncomputable def BCJTJoints.anchor (i : Fin 3) (a b : ℝ) : Space :=
  if i = 0 then ![0,a,b] else if i = 1 then ![a,0,b] else ![a,b,0]

open BCJTJoints in
open Set in
open scoped BigOperators in
noncomputable def BCJTJoints.gridLine {m : ℕ} (k : Fin 3 × Fin m × Fin m) : Set Space :=
  affine (anchor k.1 k.2.1.val k.2.2.val) (axis k.1)

open BCJTJoints in
open Set in
open scoped BigOperators in
noncomputable def BCJTJoints.gridLines (m : ℕ) : Finset (Set Space) := by
  classical
  exact Finset.univ.image (gridLine (m:=m))

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.axis_ne_zero (i : Fin 3) : axis i ≠ 0 := by
  intro h
  have hv := congrFun h i
  simp [axis, Pi.basisFun_apply, Pi.single_eq_same] at hv

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.grid_line_is_line {m : ℕ} {l : Set Space} (hl : l ∈ gridLines m) :
    IsLine l := by
  classical
  obtain ⟨⟨i,a,b⟩,_,rfl⟩ := Finset.mem_image.mp hl
  exact ⟨anchor i a.val b.val, axis i, axis_ne_zero i, rfl⟩

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.gridLines_bound (m : ℕ) : (gridLines m).card ≤ 3 * m ^ 2 := by
  classical
  simpa [gridLines, Fintype.card_prod, pow_two] using
    Finset.card_image_le (f := gridLine (m:=m)) (s := Finset.univ)

open BCJTJoints in
open Set in
open scoped BigOperators in
noncomputable def BCJTJoints.gridPoint {m : ℕ} (p : Fin 3 → Fin m) : Space :=
  fun j => p j |>.val

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.gridPoint_injective (m : ℕ) :
    Function.Injective (gridPoint (m:=m)) := by
  intro p q h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  change ((p i).val : ℝ) = ((q i).val : ℝ) at hi
  exact_mod_cast hi

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.gridPoint_joint {m : ℕ} (p : Fin 3 → Fin m) :
    IsJoint (gridLines m) (gridPoint p) := by
  classical
  refine ⟨axis, (Pi.basisFun ℝ (Fin 3)).linearIndependent,?_⟩
  intro i
  let ab : Fin m × Fin m :=
    if i = 0 then (p 1,p 2) else if i = 1 then (p 0,p 2) else (p 0,p 1)
  have h : gridPoint p = anchor i ab.1.val ab.2.val + ((p i).val : ℝ) • axis i := by
    funext j
    fin_cases i <;> fin_cases j <;>
      simp [gridPoint, anchor, ab, axis, Pi.basisFun_apply, Pi.single, Fin.succ_ne_zero]
  have he : affine (gridPoint p) (axis i) = gridLine (i,ab) := by
    rw [h,shift_affine]
    rfl
  unfold gridLines
  exact Finset.mem_image.mpr ⟨(i,ab),Finset.mem_univ _,he.symm⟩

open BCJTJoints in
open Set in
open scoped BigOperators in
def BCJTJoints.printedLatticeLowerFamily : Prop :=
  ∀ m : ℕ, ∃ L : Finset (Set Space), (∀ l ∈ L, IsLine l) ∧
    L.card ≤ 3 * m ^ 2 ∧ m ^ 3 ≤ Nat.card {p // IsJoint L p}

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.provePrintedLatticeLowerFamily : printedLatticeLowerFamily := by
  intro m
  let L := gridLines m
  have hLines : ∀ l ∈ L, IsLine l := fun _ hl => grid_line_is_line hl
  have : Finite {p // IsJoint L p} := (provePrintedQuadraticJointUpper L hLines).1
  let f (p : Fin 3 → Fin m) : {p // IsJoint L p} := ⟨gridPoint p, gridPoint_joint p⟩
  have hinj : Function.Injective f := fun _ _ h => gridPoint_injective m (congrArg Subtype.val h)
  refine ⟨L,hLines,gridLines_bound m,?_⟩
  have hc := Nat.card_le_card_of_injective f hinj
  simpa only [Nat.card_eq_fintype_card (α := Fin 3 → Fin m), Fintype.card_fun,
    Fintype.card_fin] using hc

open BCJTJoints in
open Set in
open scoped BigOperators in
noncomputable def BCJTJoints.otherLine {L : Finset (Set Space)} (l : L)
    (p : {x // x ∈ l.val ∧ IsJoint L x}) : L := by
  classical
  let h := selectedPair ⟨p.val,p.property.2⟩
  exact if h.1 = l then h.2 else h.1

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.otherLineSpec {L : Finset (Set Space)} (l : L)
    (p : {x // x ∈ l.val ∧ IsJoint L x}) :
    (otherLine l p).val ≠ l.val ∧ p.val ∈ (otherLine l p).val := by
  classical
  let y : {x // IsJoint L x} := ⟨p.val,p.property.2⟩
  obtain ⟨hne,h1,h2⟩ := selectedPairSpec y
  change (if (selectedPair y).1 = l then (selectedPair y).2 else (selectedPair y).1).val ≠ l.val ∧
    p.val ∈ (if (selectedPair y).1 = l then (selectedPair y).2 else (selectedPair y).1).val
  split_ifs with he
  · exact ⟨fun hh => hne ((congrArg Subtype.val he).trans hh.symm),h2⟩
  · exact ⟨fun hh => he (Subtype.ext hh),h1⟩

open BCJTJoints in
open Set in
open scoped BigOperators in
def BCJTJoints.printedPerLineJointUpper : Prop :=
  ∀ L : Finset (Set Space), (∀ l ∈ L, IsLine l) → ∀ l : L,
    Set.Finite {p | p ∈ l.val ∧ IsJoint L p} ∧ Nat.card {p // p ∈ l.val ∧ IsJoint L p} ≤ L.card

open BCJTJoints in
open Set in
open scoped BigOperators in
theorem BCJTJoints.provePrintedPerLineJointUpper : printedPerLineJointUpper := by
  intro L hL l
  have hf : Function.Injective (otherLine l) := by
    intro p q hEq
    obtain ⟨hne,hp⟩ := otherLineSpec l p
    have hq := (otherLineSpec l q).2
    rw [← hEq] at hq
    exact Subtype.ext (unique_intersection (hL _ l.property)
      (hL _ (otherLine l p).property) (Ne.symm hne) p.property.1 hp q.property.1 hq)
  have hfin := Finite.of_injective (otherLine l) hf
  refine ⟨Set.toFinite _,?_⟩
  have hcard := Nat.card_le_card_of_injective (otherLine l) hf
  simpa only [Nat.card_eq_fintype_card (α := L), Fintype.card_coe] using hcard

open BCJTJoints in
open Set in
open scoped BigOperators in
noncomputable def BCJTJoints.euclideanNorm (v : Space) : ℝ :=
  Real.sqrt (∑ i, (v i)^2)

open BCJTJoints in
open Set in
open scoped BigOperators in
def BCJTJoints.IsTransverseJoint (L : Finset (Set Space)) (θ : ℝ) (p : Space) : Prop :=
  ∃ directions : Fin 3 → Space,
    (∀ j, euclideanNorm (directions j) = 1) ∧
    θ ≤ |(Matrix.of (fun i j : Fin 3 => directions j i)).det| ∧
    (∀ i, affine p (directions i) ∈ L)

open BCJTJoints in
open Set in
open scoped BigOperators in
def BCJTJoints.printedTheorem71 : Prop :=
  ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∀ (L : Finset (Set Space)), (∀ l ∈ L, IsLine l) →
      Set.Finite {p | IsTransverseJoint L θ p} ∧
      ((Nat.card {p // IsTransverseJoint L θ p} : ℕ) : ℝ) ≤
        C * ((L.card : ℝ) ^ (3/2+ε)) * θ ^ (-1/2-ε)


open KakeyaGaussianReadback in
open MeasureTheory Matrix in
open scoped BigOperators Matrix ENNReal in
theorem KakeyaGaussianReadback.GaussianIntegralMatrix {d : ℕ} {A : SqMat d} (hA : A.PosDef) :
    Integrable (fun x : Vec d => Real.exp (-Real.pi * quad A x)) ∧
      (∫ x : Vec d, Real.exp (-Real.pi * quad A x)) = Real.sqrt (1 / A.det) := by
  classical
  let U := hA.isHermitian.eigenvectorUnitary
  let V : SqMat d := U
  let e := hA.isHermitian.eigenvalues
  have hUV : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
  have hDet : V.det * V.det = 1 := by
    have hDet' := congrArg Matrix.det hUV
    simpa only [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, Matrix.det_one] using hDet'
  have habs : |V.det| = 1 := by
    rcases le_total V.det 0 with h | h
    · rw [abs_of_nonpos h]; nlinarith only [hDet, h, sq_nonneg (V.det + 1)]
    · rw [abs_of_nonneg h]; nlinarith only [hDet, h, sq_nonneg (V.det - 1)]
  have h0 : V.det ≠ 0 := by intro h; simp [h] at hDet
  let L : Vec d →ₗ[ℝ] Vec d := V.toLin'
  have hMap : Measure.map L volume = volume := by
    have hf : LinearMap.det L ≠ 0 := by simpa [L, LinearMap.det_toLin'] using h0
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hf]
    simp [L, LinearMap.det_toLin', abs_inv, habs]
  have hMeas : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hDiag : Vᴴ * A * V = diagonal (fun j => e j) := by
    have h := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  have hC (x : Vec d) : quad A (L x) = ∑ i, e i * x i ^ 2 := by
    change star (V *ᵥ x) ⬝ᵥ (A *ᵥ (V *ᵥ x)) = _
    have hstar (y : Vec d) : star (V *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Vᴴ *ᵥ y) := by
      rw [star_mulVec, dotProduct_mulVec]
    rw [hstar, mulVec_mulVec, mulVec_mulVec, hDiag]
    change dotProduct x ((diagonal e) *ᵥ x) = _
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    simp [mulVec_diagonal]
    ring
  have hCont : Continuous (fun x : Vec d => Real.exp (-Real.pi * quad A x)) := by
    unfold quad dotProduct mulVec
    fun_prop
  have hcomp (x : Vec d) : Real.exp (-Real.pi * quad A (L x)) =
      ∏ i, Real.exp (-(Real.pi * e i) * x i ^ 2) := by
    rw [hC, Finset.mul_sum, Real.exp_sum]
    congr 1
    funext i
    ring
  refine ⟨?_,?_⟩
  · rw [← hMap, integrable_map_measure hCont.aestronglyMeasurable hMeas.aemeasurable]
    have heq : (fun x : Vec d => Real.exp (-Real.pi * quad A x)) ∘ L =
        fun x : Vec d => ∏ i, Real.exp (-(Real.pi * e i) * x i ^ 2) := funext hcomp
    rw [heq, volume_pi]
    exact Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun i x => Real.exp (-(Real.pi * e i) * x ^ 2))
      (fun i => integrable_exp_neg_mul_sq (mul_pos Real.pi_pos (hA.eigenvalues_pos i)))

  calc
    _ = ∫ x : Vec d, Real.exp (-Real.pi * quad A (L x)) := by
      rw [← integral_map hMeas.aemeasurable hCont.aestronglyMeasurable, hMap]
    _ = ∫ x : Vec d, ∏ i, Real.exp (-(Real.pi * e i) * x i ^ 2) :=
      integral_congr_ae (Filter.Eventually.of_forall hcomp)
    _ = ∏ i, Real.sqrt (1 / e i) := by
      rw [integral_fintype_prod_volume_eq_prod (fun (i : Fin d) (x : ℝ) =>
        Real.exp (-(Real.pi * e i) * x^2))]
      apply Finset.prod_congr rfl
      intro i _
      rw [integral_gaussian]
      congr 1
      have hp := hA.eigenvalues_pos i
      field_simp [Real.pi_pos.ne', hp.ne']
    _ = _ := by
      rw [← Real.sqrt_prod Finset.univ (fun i _ => div_nonneg zero_le_one (hA.eigenvalues_pos i).le)]
      rw [hA.isHermitian.det_eq_prod_eigenvalues, Finset.prod_div_distrib]
      simp


open KakeyaGaussianReadback in
open MeasureTheory Matrix in
open scoped BigOperators Matrix ENNReal in
theorem KakeyaGaussianReadback.quad_sum_smul {d n : ℕ} (A : Fin n → SqMat d) (p : Fin n → ℝ)
    (x : Vec d) : quad (weighted A p) x = ∑ j, p j * quad (A j) x := by
  unfold weighted quad
  rw [Matrix.sum_mulVec, dotProduct_sum]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

open KakeyaGaussianReadback in
open MeasureTheory Matrix in
open scoped BigOperators Matrix ENNReal in
def KakeyaGaussianReadback.printedKernelCriterion31 : Prop :=
  ∀ (d n : ℕ) (A : Fin n → SqMat d) (p : Fin n → ℝ),
    (∀ j, (A j).PosSemidef ∧ 0 < p j) →
    ((weighted A p).det ≠ 0 ↔ (⨅ j, LinearMap.ker (A j).mulVecLin) = ⊥)

open KakeyaGaussianReadback in
open MeasureTheory Matrix in
open scoped BigOperators Matrix ENNReal in
theorem KakeyaGaussianReadback.provePrintedKernelCriterion31 : printedKernelCriterion31 := by
  intro d n A p hp
  have hK : LinearMap.ker (weighted A p).mulVecLin = ⨅ j, LinearMap.ker (A j).mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_iInf]
    change ((weighted A p) *ᵥ x = 0) ↔ ∀ j, (A j) *ᵥ x = 0
    constructor
    · intro hx j
      have heq : ∑ j, p j * quad (A j) x = 0 := by
        rw [← quad_sum_smul, quad, hx, dotProduct_zero]
      have hpos (i) : 0 ≤ quad (A i) x := by
        simpa only [quad, star_trivial] using (hp i).1.dotProduct_mulVec_nonneg x
      have ht : p j * quad (A j) x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i).2.le (hpos i))).mp
          heq j (Finset.mem_univ _)
      apply (hp j).1.dotProduct_mulVec_zero_iff.mp
      simpa only [quad, star_trivial] using (mul_eq_zero.mp ht).resolve_left (hp j).2.ne'
    · intro h
      simp [weighted, Matrix.sum_mulVec, Matrix.smul_mulVec, h]
  rw [← hK, LinearMap.ker_eq_bot]
  change (weighted A p).det ≠ 0 ↔ Function.Injective (weighted A p).mulVec
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

open KakeyaGaussianReadback in
open MeasureTheory Matrix in
open scoped BigOperators Matrix ENNReal in
def KakeyaGaussianReadback.printedGaussianMass32 : Prop :=
  ∀ (d n : ℕ) (A : Fin n → SqMat d) (μ : Fin n → Measure (Vec d)) (p : Fin n → ℝ),
    FixedAssumptions A μ p →
      QFixed A μ p 0 = ENNReal.ofReal
        (Real.sqrt (1 / (weighted A p).det) * ∏ j, (μ j Set.univ).toReal ^ p j)

open KakeyaGaussianReadback in
open MeasureTheory Matrix in
open scoped BigOperators Matrix ENNReal in
theorem KakeyaGaussianReadback.provePrintedGaussianMass32 : printedGaussianMass32 := by
  intro d n A μ p h
  have hPSD : (weighted A p).PosSemidef := by
    apply Matrix.posSemidef_sum
    exact fun j _ => (h.1 j).1.smul (h.1 j).2.2.2.le
  have hPD := hPSD.posDef_iff_det_ne_zero.mpr h.2.1
  have hμ0 (j : Fin n) (x : Vec d) :
      fixedGaussian (A j) (μ j) 0 x = (μ j Set.univ).toReal * Real.exp (-Real.pi * quad (A j) x) := by
    have : IsFiniteMeasure (μ j) := (h.1 j).2.1
    simp [fixedGaussian, gaussian, smul_eq_mul, Measure.real]
  let D := ∏ j, (μ j Set.univ).toReal ^ p j
  have hD : 0 ≤ D := by
    exact Finset.prod_nonneg (fun i _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hprod (x : Vec d) :
      (∏ j, fixedGaussian (A j) (μ j) 0 x ^ p j) =
        D * Real.exp (-Real.pi * quad (weighted A p) x) := by
    simp_rw [hμ0, Real.mul_rpow ENNReal.toReal_nonneg (Real.exp_pos _).le, ← Real.exp_mul]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, quad_sum_smul, Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨hI,hV⟩ := GaussianIntegralMatrix hPD
  have hInt : Integrable (fun x => D * Real.exp (-Real.pi * quad (weighted A p) x)) :=
    hI.const_mul D
  unfold QFixed
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall
    (fun x => mul_nonneg hD (Real.exp_pos _).le)), integral_const_mul, hV, mul_comm]


open KakeyaGaussianReadback in
open Matrix Module in
open scoped BigOperators Matrix in
noncomputable def KakeyaGaussianReadback.average45 {d : ℕ} (A : Fin d → SqMat d) : SqMat d :=
  ((d : ℝ) - 1)⁻¹ • ∑ i, A i

open KakeyaGaussianReadback in
open Matrix Module in
open scoped BigOperators Matrix in
def KakeyaGaussianReadback.KernelInputs45 {d : ℕ} (A : Fin d → SqMat d) : Prop :=
  (∀ j, (A j).PosSemidef ∧ (A j).rank = d-1) ∧
  (⨆ j, LinearMap.ker (A j).mulVecLin) = ⊤ ∧
  ∀ j, (average45 A - A j).PosSemidef

open KakeyaGaussianReadback in
open Matrix Module in
open scoped BigOperators Matrix in
theorem KakeyaGaussianReadback.kernel_basis {d : ℕ} (hd : 1 ≤ d) {A : Fin d → SqMat d}
    (hA : KernelInputs45 A) :
    ∃ e : Basis (Fin d) ℝ (Vec d), ∀ j, LinearMap.ker (A j).mulVecLin = ℝ ∙ e j := by
  classical
  let K j := LinearMap.ker (A j).mulVecLin
  have hK (j : Fin d) : Module.finrank ℝ (K j) = 1 := by
    have hdim := LinearMap.finrank_range_add_finrank_ker (A j).mulVecLin
    have hR : Module.finrank ℝ (LinearMap.range (A j).mulVecLin) = (A j).rank := by
      have h := (A j).rank_eq_finrank_range_toLin (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
      rw [Matrix.toLin_eq_toLin'] at h
      exact h.symm
    rw [hR,(hA.1 j).2] at hdim
    have hdim' : d-1 + Module.finrank ℝ (K j) = d := by simpa [K] using hdim
    omega
  have hsp (j : Fin d) : ∃ v : Vec d, K j = ℝ ∙ v := by
    obtain ⟨v,_,hv⟩ := finrank_eq_one_iff'.mp (hK j)
    refine ⟨v.val,?_⟩
    ext x
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hx
      obtain ⟨a,ha⟩ := hv ⟨x,hx⟩
      exact ⟨a,congrArg Subtype.val ha⟩
    · rintro ⟨a,rfl⟩
      exact Submodule.smul_mem _ _ v.property
  choose v hv using hsp
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [Submodule.span_range_eq_iSup]
    simp_rw [← hv]
    exact hA.2.1
  let e := basisOfTopLeSpanOfCardEqFinrank v hspan.ge (by simp)
  refine ⟨e,?_⟩
  intro j
  rw [show e j = v j by
    exact congrFun (coe_basisOfTopLeSpanOfCardEqFinrank v hspan.ge (by simp)) j]
  exact hv j

open KakeyaGaussianReadback in
open Matrix Module in
open scoped BigOperators Matrix in
lemma KakeyaGaussianReadback.average_kernel_value {d : ℕ} (hd : 2 ≤ d) {A : Fin d → SqMat d}
    (hA : KernelInputs45 A) {k i : Fin d} (hik : i ≠ k) {x : Vec d}
    (hx : (A k) *ᵥ x = 0) : (average45 A) *ᵥ x = (A i) *ᵥ x := by
  classical
  let J : Finset (Fin d) := Finset.univ.erase k
  have hc : (J.card : ℝ) = (d : ℝ) - 1 := by
    have hcard : J.card = d-1 := by simp [J]
    rw [hcard, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hd0 : (d : ℝ)-1 ≠ 0 := by
    have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsumM : ∑ j ∈ J, (average45 A - A j) = A k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hc]
    unfold average45
    rw [smul_smul, mul_inv_cancel₀ hd0, one_smul]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    dsimp [J]
    abel
  have hsum : ∑ j ∈ J, quad (average45 A - A j) x = 0 := by
    have hq := congrArg (fun B => quad B x) hsumM
    change quad (∑ j ∈ J, (average45 A - A j)) x = quad (A k) x at hq
    simpa only [quad, Matrix.sum_mulVec, dotProduct_sum, hx, dotProduct_zero] using hq
  have hnon (j : Fin d) : 0 ≤ quad (average45 A - A j) x := by
    simpa [quad, star_trivial] using (hA.2.2 j).dotProduct_mulVec_nonneg x
  have ht₀ : quad (average45 A - A i) x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnon j)).mp hsum i (by simp [J,hik])
  have ht : (average45 A - A i) *ᵥ x = 0 :=
    (hA.2.2 i).dotProduct_mulVec_zero_iff.mp (by simpa [quad, star_trivial] using ht₀)
  exact sub_eq_zero.mp (by simpa only [Matrix.sub_mulVec] using ht)

open KakeyaGaussianReadback in
open Matrix Module in
open scoped BigOperators Matrix in
lemma KakeyaGaussianReadback.range_of_one_image {d : ℕ} (e : Basis (Fin d) ℝ (Vec d))
    (T : SqMat d) (i : Fin d) (hz : ∀ j ≠ i, T *ᵥ e j = 0) (x : Vec d) :
    ∃ a : ℝ, T *ᵥ x = a • (T *ᵥ e i) := by
  classical
  refine ⟨e.repr x i,?_⟩
  have he := congrArg T.mulVecLin (e.sum_repr x)
  change T.mulVecLin (∑ j, e.repr x j • e j) = T.mulVecLin x at he
  rw [map_sum] at he
  change T.mulVecLin x = e.repr x i • (T *ᵥ e i)
  rw [← he]
  simp only [map_smul]
  rw [Finset.sum_eq_single i]
  · rfl
  · intro j _ hji
    change e.repr x j • (T *ᵥ e j) = 0
    simp [hz j hji]
  · simp

open KakeyaGaussianReadback in
open Matrix Module in
open scoped BigOperators Matrix in
lemma KakeyaGaussianReadback.symmetric_rank_one_unique {d : ℕ} {P Q : SqMat d} {v u : Vec d}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hPv : P *ᵥ v = u) (hQv : Q *ᵥ v = u) (hu : u ≠ 0)
    (hpr : ∀ x, ∃ a : ℝ, P *ᵥ x = a • u)
    (hqr : ∀ x, ∃ b : ℝ, Q *ᵥ x = b • u) : P = Q := by
  have hnu : dotProduct v u ≠ 0 := by
    intro hz
    apply hu
    rw [← hPv]
    apply hP.dotProduct_mulVec_zero_iff.mp
    simpa [star_trivial, hPv] using hz
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨a,ha⟩ := hpr x
  obtain ⟨b,hb⟩ := hqr x
  have hs {B : SqMat d} (hsB : B.IsHermitian) :
      dotProduct v (B *ᵥ x) = dotProduct x (B *ᵥ v) := by
    simpa only [star_trivial] using hsB.star_dotProduct_mulVec_comm v x
  have hw : a * dotProduct v u = b * dotProduct v u := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← smul_eq_mul b, ← dotProduct_smul,
      ← ha, ← hb, hs hP.isHermitian, hs hQ.isHermitian, hPv, hQv]
  rw [ha, hb, mul_right_cancel₀ hnu hw]

open KakeyaGaussianReadback in
open Matrix Module in
open scoped BigOperators Matrix in
def KakeyaGaussianReadback.printedLemma45 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ A B : Fin d → SqMat d,
    KernelInputs45 A → KernelInputs45 B →
    (∀ j, j.val < d - 1 → A j = B j) →
      ∀ j, j.val = d - 1 → A j = B j

open KakeyaGaussianReadback in
open Matrix Module in
open scoped BigOperators Matrix in
theorem KakeyaGaussianReadback.provePrintedLemma45 : printedLemma45 := by
  intro d hd A B hA hB hEq
  classical
  let i : Fin d := ⟨0, by omega⟩
  let k : Fin d := ⟨1, by omega⟩
  have hik : i ≠ k := by intro h; exact zero_ne_one (congrArg Fin.val h)
  have hEq_i := hEq i (by dsimp [i]; omega)
  have hEq_k := hEq k (by dsimp [k]; omega)
  obtain ⟨e,he⟩ := kernel_basis (by omega : 1 ≤ d) hA
  obtain ⟨f,hf⟩ := kernel_basis (by omega : 1 ≤ d) hB
  have hev (j : Fin d) : (A j) *ᵥ e j = 0 := by
    change e j ∈ LinearMap.ker (A j).mulVecLin
    rw [he]
    exact Submodule.subset_span rfl
  have hfv (j : Fin d) : (B j) *ᵥ f j = 0 := by
    change f j ∈ LinearMap.ker (B j).mulVecLin
    rw [hf]
    exact Submodule.subset_span rfl
  have hvB : (B i) *ᵥ e i = 0 := by rw [← hEq_i,hev]
  let P := average45 A - A i
  let Q := average45 B - B i
  let u := (A k) *ᵥ e i
  have hu : u ≠ 0 := by
    intro hu
    have hk : e i ∈ LinearMap.ker (A k).mulVecLin := hu
    rw [he] at hk
    exact (e.linearIndependent.notMem_span_image (show i ∉ ({k} : Set (Fin d)) from hik))
      (by simpa using hk)
  have hP (j : Fin d) (hji : j ≠ i) : P *ᵥ e j = 0 := by
    change (average45 A - A i) *ᵥ e j = 0
    rw [Matrix.sub_mulVec, average_kernel_value (by omega : 2 ≤ d) hA hji.symm (hev j), sub_self]
  have hQ (j : Fin d) (hji : j ≠ i) : Q *ᵥ f j = 0 := by
    change (average45 B - B i) *ᵥ f j = 0
    rw [Matrix.sub_mulVec, average_kernel_value (by omega : 2 ≤ d) hB hji.symm (hfv j), sub_self]
  have hPu : P *ᵥ e i = u := by
    change (average45 A - A i) *ᵥ e i = u
    rw [Matrix.sub_mulVec, average_kernel_value (by omega : 2 ≤ d) hA hik.symm (hev i),
      hev i, sub_zero]
  have hQu : Q *ᵥ e i = u := by
    change (average45 B - B i) *ᵥ e i = u
    rw [Matrix.sub_mulVec, average_kernel_value (by omega : 2 ≤ d) hB hik.symm hvB, hvB,
      sub_zero, ← hEq_k]
  have hp := range_of_one_image e P i hP
  have hq (x : Vec d) : ∃ a : ℝ, Q *ᵥ x = a • u := by
    obtain ⟨a,ha⟩ := range_of_one_image f Q i hQ x
    have hm : e i ∈ LinearMap.ker (B i).mulVecLin := hvB
    rw [hf] at hm
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hm
    have hb0 : b ≠ 0 := by
      intro h
      exact e.ne_zero i (by simpa [h] using hb.symm)
    have hBu : Q *ᵥ f i = b⁻¹ • u := by
      calc
        Q *ᵥ f i = b⁻¹ • (b • (Q *ᵥ f i)) := by rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
        _ = b⁻¹ • (Q *ᵥ e i) := by rw [← Matrix.mulVec_smul, hb]
        _ = b⁻¹ • u := by rw [hQu]
    exact ⟨a*b⁻¹, by rw [ha, hBu, smul_smul]⟩
  have hPQ := symmetric_rank_one_unique (hA.2.2 i) (hB.2.2 i) hPu hQu hu
    (by simpa only [hPu] using hp) hq
  have hAvg : average45 A = average45 B := by
    apply sub_left_inj.mp
    simpa only [P,Q,hEq_i] using hPQ
  have hd0 : (d : ℝ)-1 ≠ 0 := by
    have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hSum : ∑ j, A j = ∑ j, B j := by
    simpa only [average45, smul_smul, mul_inv_cancel₀ hd0, one_smul] using
      congrArg (fun X : SqMat d => ((d : ℝ)-1) • X) hAvg
  intro l hl
  have hsmall : ∑ j ∈ Finset.univ.erase l, A j = ∑ j ∈ Finset.univ.erase l, B j := by
    apply Finset.sum_congr rfl
    intro j hj
    apply hEq
    have hne := (Finset.mem_erase.mp hj).1
    have hlt := j.isLt
    have hn : j.val ≠ l.val := fun a => hne (Fin.ext a)
    omega
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ l), hsmall] at hSum
  exact add_left_cancel hSum




open MeasureTheory Set in
open scoped BigOperators in
noncomputable def BCJTFourierArgument.clippedFourier (frequency : ℝ) : ℂ :=
  ∫ x in (-1 : ℝ)..1, Complex.exp ((frequency : ℂ) * (x : ℂ) * Complex.I)

open BCJTFourierArgument in
open MeasureTheory Set in
open scoped BigOperators in
def BCJTFourierArgument.printedOneCoordinateArgument : Prop :=
  ∀ Γ : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ →
    (∀ ξ, Function.Surjective (fderiv ℝ Γ ξ)) →
    ∀ scale > (0 : ℝ), ∀ ξ : ℝ × ℝ,
      clippedFourier (scale * Γ ξ) = clippedFourier (Γ (scale • ξ))

open BCJTFourierArgument in
open MeasureTheory Set in
open scoped BigOperators in
theorem BCJTFourierArgument.clippedExpansion {a : ℝ} (ha : a ≠ 0) :
    clippedFourier a = ((2 * Real.sin a : ℝ) : ℂ) / (a : ℂ) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  unfold clippedFourier
  simp_rw [show ∀ x : ℝ, (a : ℂ) * (x : ℂ) * Complex.I =
    ((a : ℂ) * Complex.I) * (x : ℂ) by intro x; ring]
  rw [integral_exp_mul_complex (mul_ne_zero ha' Complex.I_ne_zero)]
  simp only [Complex.ofReal_one, mul_one]
  rw [show ((a : ℂ) * Complex.I) * ((-1 : ℝ) : ℂ) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul,
    Complex.ofReal_sin, neg_mul, sub_neg_eq_add]
  field_simp [ha', Complex.I_ne_zero]
  push_cast
  ring

open BCJTFourierArgument in
open MeasureTheory Set in
open scoped BigOperators in
theorem BCJTFourierArgument.refutePrintedOneCoordinateArgument : ¬ printedOneCoordinateArgument := by
  intro h
  let Γ (ξ : ℝ × ℝ) := ξ.1 + Real.pi / 2
  have hΓ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ := contDiff_fst.add contDiff_const
  have hD (ξ : ℝ × ℝ) : Function.Surjective (fderiv ℝ Γ ξ) := by
    have hd : fderiv ℝ Γ ξ = ContinuousLinearMap.fst ℝ ℝ ℝ := by
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := ξ)).add_const
        (Real.pi / 2) |>.fderiv
    rw [hd]
    intro x
    exact ⟨(x,0),rfl⟩
  have hm := h Γ hΓ hD 2 (by norm_num) 0
  have ha : 2 * Γ 0 = Real.pi := by simp [Γ]; ring
  have hb : Γ ((2 : ℝ) • (0 : ℝ × ℝ)) = Real.pi / 2 := by simp [Γ]
  rw [ha, hb, clippedExpansion Real.pi_ne_zero, clippedExpansion (by positivity : Real.pi / 2 ≠ 0),
    Real.sin_pi, Real.sin_pi_div_two] at hm
  have hp : ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hne : (2 : ℂ) / ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := div_ne_zero (by norm_num) hp
  apply hne
  simpa using hm.symm

open BCJTFourierArgument in
open MeasureTheory Set in
open scoped BigOperators in
noncomputable def BCJTFourierArgument.printedFourierValue {n : ℕ}
    (g : (Fin n → ℝ) → ℂ) (v : Fin n → ℝ) : ℂ :=
  ∫ x, Complex.exp (((∑ i, v i * x i : ℝ) : ℂ) * Complex.I) * g x

open BCJTFourierArgument in
open MeasureTheory Set in
open scoped BigOperators in
def BCJTFourierArgument.printedArgument63 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ Γ : ((Fin n → ℝ) × ℝ) → (Fin n → ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ →
    (∀ ξ, Function.Surjective (fderiv ℝ Γ ξ)) →
    ∀ scale > (0 : ℝ), ∀ ξ : (Fin n → ℝ) × ℝ,
      ∀ g : (Fin n → ℝ) → ℂ, Integrable g →
        printedFourierValue g (scale • Γ ξ) = printedFourierValue g (Γ (scale • ξ))

open BCJTFourierArgument in
open MeasureTheory Set in
open scoped BigOperators in
noncomputable def BCJTFourierArgument.oneEval := MeasurableEquiv.funUnique (Fin 1) ℝ

open BCJTFourierArgument in
open MeasureTheory Set in
open scoped BigOperators in
noncomputable def BCJTFourierArgument.oneInput : (Fin 1 → ℝ) → ℂ :=
  fun x => (Ioc (-1 : ℝ) 1).indicator (fun _ => 1) (x 0)

open BCJTFourierArgument in
open MeasureTheory Set in
open scoped BigOperators in
theorem BCJTFourierArgument.oneInput_integrable : Integrable oneInput := by
  have h : Integrable ((Ioc (-1 : ℝ) 1).indicator (fun _ => (1 : ℂ))) := by
    exact (integrableOn_const (μ := volume) (s := Ioc (-1 : ℝ) 1) (C := (1 : ℂ))
      (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
  exact (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_of_integrable h

open BCJTFourierArgument in
open MeasureTheory Set in
open scoped BigOperators in
theorem BCJTFourierArgument.oneFourier (v : Fin 1 → ℝ) :
    printedFourierValue oneInput v = clippedFourier (v 0) := by
  let f (y : ℝ) := Complex.exp ((v 0 : ℂ) * (y : ℂ) * Complex.I) *
    (Ioc (-1 : ℝ) 1).indicator (fun _ => (1 : ℂ)) y
  have h : (fun x : Fin 1 → ℝ =>
      Complex.exp (((∑ i, v i * x i : ℝ) : ℂ) * Complex.I) * oneInput x) = f ∘ oneEval := by
    funext x
    simp [Fin.sum_univ_one, f, oneInput, oneEval, MeasurableEquiv.funUnique]
  rw [printedFourierValue,h]
  have hMap : (∫ x, f (oneEval x)) = ∫ y, f y :=
    (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' f
  change (∫ x, f (oneEval x)) = _
  rw [hMap]
  simp only [clippedFourier, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← integral_indicator measurableSet_Ioc]
  congr 1
  ext y
  by_cases hy : y ∈ Ioc (-1 : ℝ) 1 <;> simp [f,hy]

open BCJTFourierArgument in
open MeasureTheory Set in
open scoped BigOperators in
theorem BCJTFourierArgument.refutePrintedArgument63 : ¬ printedArgument63 := by
  intro h
  let Γ (ξ : (Fin 1 → ℝ) × ℝ) : Fin 1 → ℝ := ξ.1 + fun _ => Real.pi / 2
  have hΓ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ := contDiff_fst.add contDiff_const
  have hD (ξ : (Fin 1 → ℝ) × ℝ) : Function.Surjective (fderiv ℝ Γ ξ) := by
    have hd : fderiv ℝ Γ ξ = ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ :=
      (((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ).hasFDerivAt (x := ξ)).add_const
        (fun _ => Real.pi / 2)).fderiv
    rw [hd]
    intro x
    exact ⟨(x,0),rfl⟩
  have hm := h 1 (by norm_num) Γ hΓ hD 2 (by norm_num) 0 oneInput oneInput_integrable
  rw [oneFourier, oneFourier] at hm
  have ha : (((2 : ℝ) • Γ 0) : Fin 1 → ℝ) 0 = Real.pi := by simp [Γ]; ring
  have hb : Γ ((2 : ℝ) • (0 : (Fin 1 → ℝ) × ℝ)) 0 = Real.pi / 2 := by simp [Γ]
  rw [ha,hb,clippedExpansion Real.pi_ne_zero,clippedExpansion (by positivity : Real.pi / 2 ≠ 0),
    Real.sin_pi, Real.sin_pi_div_two] at hm
  have hne : (2 : ℂ) / ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (by positivity))
  exact hne (by simpa using hm.symm)



open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
abbrev KakeyaRestrictionReadback.Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaRestrictionReadback.dot {d : ℕ} (x y : Space d) : ℝ :=
  ∑ i, x i * y i

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaRestrictionReadback.unit {d : ℕ} (i : Fin d) : Space d :=
  EuclideanSpace.single i 1

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
structure KakeyaRestrictionReadback.Patch (d : ℕ) where
  domain : Set (Space (d - 1))
  parametrise : Space (d - 1) → Space d

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaRestrictionReadback.normal {d : ℕ} (S : Patch d) (x : Space (d - 1)) (i : Fin d) : ℝ :=
  (Matrix.of fun row col : Fin d =>
    if h : col.val < d - 1 then
      fderiv ℝ S.parametrise x (unit ⟨col.val, h⟩) row
    else unit i row).det

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaRestrictionReadback.smoothPatch {d : ℕ} (S : Patch d) (A : ℝ) : Prop :=
  IsCompact S.domain ∧ S.domain ∈ nhds 0 ∧
  (∃ U : Set (Space (d - 1)), IsOpen U ∧ S.domain ⊆ U ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S.parametrise U) ∧
  Set.InjOn S.parametrise S.domain ∧
  (∀ x ∈ S.domain, ∀ k : ℕ, k ≤ 2 → ‖iteratedFDeriv ℝ k S.parametrise x‖ ≤ A)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaRestrictionReadback.patchFamily {d : ℕ} (S : Fin d → Patch d) (A ν : ℝ) : Prop :=
  (∀ j, smoothPatch (S j) A) ∧
  ∀ x : Fin d → Space (d - 1), (∀ j, x j ∈ (S j).domain) →
    ν ≤ (Matrix.of fun row col : Fin d => normal (S col) (x col) row).det

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaRestrictionReadback.phase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaRestrictionReadback.extension {d : ℕ} (S : Patch d)
    (g : Space (d - 1) → ℂ) (ξ : Space d) : ℂ :=
  ∫ x in S.domain, g x * phase (dot ξ (S.parametrise x))

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaRestrictionReadback.fourier {d : ℕ} (f : Space d → ℂ) (ξ : Space d) : ℂ :=
  ∫ x, f x * phase (dot ξ x)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaRestrictionReadback.restrictionEstimate (d : ℕ) (q : ℝ≥0∞) (α : ℝ) : Prop :=
  ∀ A ν : ℝ, 0 < A → 0 < ν → ∃ C : ℝ, 0 < C ∧
    ∀ S : Fin d → Patch d, patchFamily S A ν →
    ∀ g : Fin d → Space (d - 1) → ℂ,
      (∀ j, MemLp (g j) 2 (volume.restrict (S j).domain)) →
    ∀ R : ℝ, 1 ≤ R →
      eLpNorm (fun ξ : Space d => ∏ j, extension (S j) (g j) ξ)
        (q / (d : ℝ≥0∞)) (volume.restrict (Metric.ball 0 R)) ≤
      ENNReal.ofReal (C * R ^ α) *
        ∏ j, eLpNorm (g j) 2 (volume.restrict (S j).domain)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
structure KakeyaRestrictionReadback.Tube (d : ℕ) where
  center : Space d
  frame : Fin d → Space d
  longAxis : Fin d
  orthonormal : ∀ i j, dot (frame i) (frame j) = if i = j then 1 else 0

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaRestrictionReadback.tubeSet {d : ℕ} (T : Tube d) (δ : ℝ) : Set (Space d) :=
  {x | ∀ i, |dot (T.frame i) (x - T.center)| ≤ if i = T.longAxis then 1 / 2 else δ / 2}

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaRestrictionReadback.indicator {d : ℕ} (T : Tube d) (δ : ℝ) (x : Space d) : ℝ := by
  classical
  exact if x ∈ tubeSet T δ then 1 else 0

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaRestrictionReadback.transversal {d : ℕ} (θ : ℝ) (Ts : Fin d → List (Tube d)) : Prop :=
  ∀ j, ∀ T ∈ Ts j, ‖T.frame T.longAxis - unit j‖ < θ

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaRestrictionReadback.kakeyaEstimate (d : ℕ) (q : ℝ≥0∞) (α : ℝ) : Prop :=
  ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ Ts : Fin d → List (Tube d), transversal θ Ts →
      eLpNorm (fun x : Space d => ∏ j, ((Ts j).map (fun T => indicator T δ x)).sum)
        (q / (d : ℝ≥0∞)) volume ≤
      ENNReal.ofReal (C * δ ^ (-α)) *
        ∏ j, ENNReal.ofReal (δ ^ ((d : ℝ) / q.toReal) * ((Ts j).length : ℝ))

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaRestrictionReadback.thickPatch {d : ℕ} (S : Patch d) (K R : ℝ) : Set (Space d) :=
  {ξ | ∃ x ∈ S.domain, ‖ξ - S.parametrise x‖ ≤ K / R}

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaRestrictionReadback.thickRestrictionEstimate (d : ℕ) (q : ℝ≥0∞) (α : ℝ) : Prop :=
  ∀ A ν K : ℝ, 0 < A → 0 < ν → 0 < K → ∃ C : ℝ, 0 < C ∧
    ∀ S : Fin d → Patch d, patchFamily S A ν →
    ∀ R : ℝ, 1 ≤ R → ∀ f : Fin d → Space d → ℂ,
      (∀ j, MemLp (f j) 2 volume ∧
        (∀ᵐ y ∂volume, f j y = 0 ∨ y ∈ thickPatch (S j) K R)) →
      eLpNorm (fun ξ : Space d => ∏ j, fourier (f j) ξ)
        (q / (d : ℝ≥0∞)) (volume.restrict (Metric.ball 0 R)) ≤
      ENNReal.ofReal (C * R ^ (α - (d : ℝ) / 2)) * ∏ j, eLpNorm (f j) 2 volume

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaRestrictionReadback.lowerQ (d : ℕ) : ℝ≥0∞ := 2 * (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaRestrictionReadback.proposition21 : Prop :=
  ∀ (d : ℕ) (α ε : ℝ) (q : ℝ≥0∞), 2 ≤ d → 0 ≤ α → 0 ≤ ε → lowerQ d ≤ q →
    restrictionEstimate d q α → kakeyaEstimate d (q / 2) ε →
      restrictionEstimate d q (α / 2 + ε / 4)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaRestrictionReadback.lemma22 : Prop :=
  ∀ (d : ℕ) (α : ℝ) (q : ℝ≥0∞), 2 ≤ d → 0 ≤ α → lowerQ d ≤ q →
    (restrictionEstimate d q α ↔ thickRestrictionEstimate d q α)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
theorem KakeyaRestrictionReadback.restriction_exponent_mono {d : ℕ} {q : ℝ≥0∞} {α β : ℝ}
    (h : restrictionEstimate d q α) (hαβ : α ≤ β) : restrictionEstimate d q β := by
  intro A ν hA hν
  obtain ⟨C, hC, hBound⟩ := h A ν hA hν
  refine ⟨C, hC, ?_⟩
  intro S hS g hg R hR
  refine (hBound S hS g hg R hR).trans ?_
  gcongr


open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
theorem KakeyaRestrictionReadback.endpoint_reduction (d : ℕ) (hd : 2 ≤ d) (hBootstrap : proposition21)
    (hForward : ∀ α : ℝ, 0 ≤ α →
      restrictionEstimate d (lowerQ d) α → kakeyaEstimate d (lowerQ d / 2) (2 * α))
    (hStart : ∃ α : ℝ, 0 ≤ α ∧ restrictionEstimate d (lowerQ d) α) :
    (∀ ε : ℝ, 0 < ε → restrictionEstimate d (lowerQ d) ε) ↔
      (∀ ε : ℝ, 0 < ε → kakeyaEstimate d (lowerQ d / 2) ε) := by
  constructor
  · intro h ε hε
    have h' := hForward (ε / 2) (by positivity) (h (ε / 2) (by positivity))
    rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h'
  · intro hK ε hε
    obtain ⟨a, ha, hs⟩ := hStart
    have hIter (k : ℕ) :
        restrictionEstimate d (lowerQ d) (a * (1 / 2) ^ k + ε / 2) := by
      induction k with
      | zero =>
        apply restriction_exponent_mono hs
        simp
        linarith
      | succ k hk =>
        have h := hBootstrap d (a * (1 / 2) ^ k + ε / 2) ε (lowerQ d)
          hd (by positivity) hε.le le_rfl hk (hK ε hε)
        have he : (a * (1 / 2) ^ k + ε / 2) / 2 + ε / 4 =
            a * (1 / 2) ^ (k + 1) + ε / 2 := by rw [pow_succ]; ring
        rwa [he] at h
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
      (show 0 < ε / (2 * (a + 1)) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hka := (lt_div_iff₀ (by positivity : 0 < 2 * (a + 1))).mp hk
    exact restriction_exponent_mono (hIter k) (by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k])




open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators in
noncomputable def KakeyaRestrictionReadback.surfaceJacobian {d : ℕ} (S : Patch d) (x : Space (d-1)) : ℝ≥0 :=
  Real.toNNReal (Real.sqrt (∑ i, (normal S x i)^2))

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators in
noncomputable def KakeyaRestrictionReadback.inducedSurfaceMeasure {d : ℕ} (S : Patch d) : Measure (Space d) :=
  Measure.map S.parametrise
    ((volume.restrict S.domain).withDensity fun x => (surfaceJacobian S x : ℝ≥0∞))

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators in
noncomputable def KakeyaRestrictionReadback.surfaceFourier {d : ℕ} (S : Patch d) (G : Space d → ℂ) (ξ : Space d) : ℂ :=
  ∫ y, G y * phase (dot ξ y) ∂inducedSurfaceMeasure S

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators in
def KakeyaRestrictionReadback.printedNormalizedLift : Prop :=
  ∀ (d : ℕ) (S : Patch d),
    2 ≤ d → IsCompact S.domain → S.domain ∈ nhds 0 →
    Measurable S.parametrise → Measurable (surfaceJacobian S) →
    MeasurableEmbedding (fun x : S.domain => S.parametrise x) →
    (∀ x ∈ S.domain, 0 < surfaceJacobian S x) →
    ∀ g : Space (d-1) → ℂ, Measurable g → IntegrableOn g S.domain →
      ∃ G : Space d → ℂ, Measurable G ∧
        (∀ x ∈ S.domain, G (S.parametrise x) = g x / ((surfaceJacobian S x : ℝ) : ℂ)) ∧
        ∀ ξ, extension S g ξ = surfaceFourier S G ξ

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators in
theorem KakeyaRestrictionReadback.provePrintedNormalizedLift : printedNormalizedLift := by
  intro d S hd hCompact hDomain hParam hJ hEmb hPos g hg hgInt
  let σ : S.domain → Space d := fun u => S.parametrise u
  let normalised : S.domain → ℂ := fun u => g u / ((surfaceJacobian S u : ℝ) : ℂ)
  let G := Function.extend σ normalised (fun _ => 0)
  have hMn : Measurable normalised := by
    apply Measurable.div (hg.comp measurable_subtype_coe)
    exact (Complex.continuous_ofReal.measurable.comp measurable_subtype_coe).comp
      (hJ.comp measurable_subtype_coe)
  have hMg : Measurable G := hEmb.measurable_extend hMn measurable_const
  have hL x (hx : x ∈ S.domain) : G (S.parametrise x) = g x / ((surfaceJacobian S x : ℝ) : ℂ) :=
    hEmb.injective.extend_apply normalised (fun _ => 0) ⟨x,hx⟩
  refine ⟨G, hMg, hL, ?_⟩
  intro ξ
  let μ := volume.restrict S.domain
  let f : Space d → ℂ := fun y => G y * phase (dot ξ y)
  have hf : Measurable f := by
    have hPh : Continuous (fun y : Space d => phase (dot ξ y)) := by
      unfold phase dot
      fun_prop
    exact hMg.mul hPh.measurable
  change (∫ x, g x * phase (dot ξ (S.parametrise x)) ∂μ) =
    ∫ y, f y ∂Measure.map S.parametrise (μ.withDensity fun x => (surfaceJacobian S x : ℝ≥0∞))
  rw [integral_map hParam.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hJ (fun x => f (S.parametrise x))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hCompact.isClosed.measurableSet] with x hx
  have hj : (((surfaceJacobian S x : ℝ≥0) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < (surfaceJacobian S x : ℝ) from hPos x hx).ne'
  simp only [f, hL x hx, NNReal.smul_def, Complex.real_smul]
  field_simp [hj]




open KakeyaRestrictionReadback in
open Filter MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def KakeyaRestrictionReadback.tubeSum {d : ℕ} (T : List (Tube d)) (δ : ℝ) (x : Space d) : ℝ :=
  (T.map (fun t => indicator t δ x)).sum

open KakeyaRestrictionReadback in
open Filter MeasureTheory in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.tubeSum_nonneg {d : ℕ} (T : List (Tube d)) (δ : ℝ) (x : Space d) :
    0 ≤ tubeSum T δ x := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
  unfold indicator
  split <;> positivity

open KakeyaRestrictionReadback in
open Filter MeasureTheory in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.tubeSum_le {d : ℕ} (T : List (Tube d)) (δ : ℝ) (x : Space d) :
    tubeSum T δ x ≤ T.length := by
  have h : ∀ a ∈ T.map (fun t => indicator t δ x), a ≤ (1 : ℝ) := by
    intro y hy
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    unfold indicator
    split <;> norm_num
  simpa only [tubeSum,List.length_map,nsmul_eq_mul,mul_one] using
    List.sum_le_length_nsmul (T.map (fun t => indicator t δ x)) (1 : ℝ) h

open KakeyaRestrictionReadback in
open Filter MeasureTheory in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.measurable_ind {d : ℕ} (T : Tube d) (δ : ℝ) :
    Measurable (indicator T δ) := by
  have ht : MeasurableSet (tubeSet T δ) := by
    have htube : tubeSet T δ = (⋂ i : Fin d, {x | |dot (T.frame i) (x-T.center)| ≤
        if i = T.longAxis then 1/2 else δ/2}) := by
      ext x
      simp [tubeSet]
    rw [htube]
    apply MeasurableSet.iInter
    intro i
    have hm : Continuous (fun x : Space d => |dot (T.frame i) (x-T.center)|) := by
      unfold dot
      fun_prop
    exact measurableSet_le hm.measurable measurable_const
  have he : indicator T δ = (tubeSet T δ).indicator (fun _ => 1) := by
    classical
    funext x
    by_cases hx : x ∈ tubeSet T δ <;> simp [indicator,hx]
  rw [he]
  exact measurable_const.indicator ht

open KakeyaRestrictionReadback in
open Filter MeasureTheory in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.measurable_tubeSum {d : ℕ} (T : List (Tube d)) (δ : ℝ) :
    Measurable (tubeSum T δ) := by
  induction T with
  | nil =>
    change Measurable (fun _ : Space d => (0 : ℝ))
    exact measurable_const
  | cons t T h =>
    change Measurable (fun x : Space d => indicator t δ x + tubeSum T δ x)
    exact (measurable_ind t δ).add h

open KakeyaRestrictionReadback in
open Filter MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedInfinityEndpoint : Prop :=
  ∀ d : ℕ, 2 ≤ d → kakeyaEstimate d ⊤ 0

open KakeyaRestrictionReadback in
open Filter MeasureTheory in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.provePrintedInfinityEndpoint : printedInfinityEndpoint := by
  intro d hd
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  intro δ hδ _ T _
  let F := fun x : Space d => ∏ j, tubeSum (T j) δ x
  let B : ℝ := ∏ j, ((T j).length : ℝ)
  have hf : Measurable F := Finset.measurable_prod _ (fun j _ => measurable_tubeSum (T j) δ)
  have hF (x : Space d) : 0 ≤ F x ∧ F x ≤ B := by
    exact ⟨Finset.prod_nonneg (fun j _ => tubeSum_nonneg (T j) δ x),
      Finset.prod_le_prod₀ (fun j _ => tubeSum_nonneg (T j) δ x)
        (fun j _ => tubeSum_le (T j) δ x)⟩
  have hTop : (⊤ : ℝ≥0∞) / (d : ℝ≥0∞) = ⊤ := by
    simp [ENNReal.div_eq_inv_mul]
  have hnorm : eLpNorm F ⊤ volume ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    exact Eventually.of_forall (fun x => by
      rw [← ofReal_norm, Real.norm_of_nonneg (hF x).1]
      exact ENNReal.ofReal_le_ofReal (hF x).2)
  rw [hTop]
  change eLpNorm F ⊤ volume ≤ _
  calc
    _ ≤ ENNReal.ofReal B := hnorm
    _ = _ := by
      have hp : ENNReal.ofReal B = ∏ j, ENNReal.ofReal ((T j).length : ℝ) :=
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)
      simpa using hp

open KakeyaRestrictionReadback in
open Filter MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedTheorem115 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ q : ℝ≥0∞, (d : ℝ≥0∞) / (d-1 : ℕ) < q → kakeyaEstimate d q 0) ∧
    (∀ ε > (0 : ℝ), ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ T : Fin d → List (Tube d), transversal θ T →
        eLpNorm (fun x : Space d => ∏ j, tubeSum (T j) δ x)
          ((d-1 : ℕ) : ℝ≥0∞)⁻¹ (volume.restrict (Metric.ball 0 1)) ≤
        ENNReal.ofReal (C * δ^(-ε)) * ∏ j, ENNReal.ofReal (δ^(d-1) * ((T j).length : ℝ)))

open KakeyaRestrictionReadback in
open Filter MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedTheorem51 : Prop :=
  ∀ (n d : ℕ) (hnd : n ≤ d), 3 ≤ n →
  ∀ q : ℝ≥0∞, (n : ℝ≥0∞) / ((n-1 : ℕ) : ℝ≥0∞) < q →
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ T : Fin n → List (Tube d),
        (∀ j, ∀ t ∈ T j, ‖t.frame t.longAxis - unit (Fin.castLE hnd j)‖ < θ) →
        eLpNorm (fun x : Space d => ∏ j, tubeSum (T j) δ x) (q / (n : ℝ≥0∞)) volume ≤
          ENNReal.ofReal C *
          ∏ j, ENNReal.ofReal (δ ^ ((d : ℝ) / q.toReal) * ((T j).length : ℝ))




open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.dot_inner {d : ℕ} (x y : Space d) : dot x y = inner ℝ x y := by
  simp [dot,PiLp.inner_apply,mul_comm]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.orthonormal_frame {d : ℕ} (T : Tube d) : Orthonormal ℝ T.frame := by
  rw [orthonormal_iff_ite]
  intro i j
  simpa only [← dot_inner] using T.orthonormal i j

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
noncomputable def KakeyaRestrictionReadback.frameBasis {d : ℕ} (T : Tube d) : OrthonormalBasis (Fin d) ℝ (Space d) :=
  OrthonormalBasis.mk (orthonormal_frame T)
    ((orthonormal_frame T).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.basis_frame {d : ℕ} (T : Tube d) (i : Fin d) : frameBasis T i = T.frame i := by
  simp [frameBasis]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
noncomputable def KakeyaRestrictionReadback.halfSide {d : ℕ} (T : Tube d) (δ : ℝ) (i : Fin d) : ℝ :=
  if i = T.longAxis then 1/2 else δ/2

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
noncomputable def KakeyaRestrictionReadback.coordinateBox {d : ℕ} (T : Tube d) (δ : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun i => Set.Icc (-(halfSide T δ i)) (halfSide T δ i))

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.volume_box {d : ℕ} (T : Tube d) {δ : ℝ} (hδ : 0 < δ) :
    volume (coordinateBox T δ) = ENNReal.ofReal (δ^(d-1)) := by
  classical
  rw [coordinateBox, volume_pi_pi]
  simp only [Real.volume_Icc]
  have hs (i : Fin d) : halfSide T δ i - -halfSide T δ i = if i = T.longAxis then 1 else δ := by
    unfold halfSide
    split <;> ring
  simp_rw [hs, apply_ite ENNReal.ofReal, ENNReal.ofReal_one]
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ T.longAxis)]
  rw [ite_eq_left rfl, mul_one]
  calc
    _ = ∏ _i ∈ Finset.univ.erase T.longAxis, ENNReal.ofReal δ :=
      Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hδ.le]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.volume_tubeSet {d : ℕ} (T : Tube d) {δ : ℝ} (hδ : 0 < δ) :
    volume (tubeSet T δ) = ENNReal.ofReal (δ^(d-1)) := by
  let coordinates (x : Space d) := WithLp.ofLp ((frameBasis T).repr (x - T.center))
  have htrans : MeasurePreserving (fun x : Space d => x - T.center) volume volume := by
    simpa [sub_eq_add_neg] using (measurePreserving_add_right volume (-T.center))
  have hcoords : MeasurePreserving coordinates volume volume :=
    (PiLp.volume_preserving_ofLp (Fin d)).comp
      ((frameBasis T).measurePreserving_repr.comp htrans)
  have hset : coordinates ⁻¹' coordinateBox T δ = tubeSet T δ := by
    ext x
    simp only [Set.mem_preimage, coordinateBox, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, coordinates, tubeSet, Set.mem_ofPred_eq]
    simp_rw [OrthonormalBasis.repr_apply_apply, basis_frame, ← dot_inner, ← abs_le, halfSide]
  have hm : MeasurableSet (coordinateBox T δ) := by
    apply MeasurableSet.pi Set.countable_univ
    exact fun _ _ => measurableSet_Icc
  rw [← hset, hcoords.measure_preimage hm.nullMeasurableSet]
  exact volume_box T hδ

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
def KakeyaRestrictionReadback.printedTubeVolume : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ a b δ₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < δ₀ ∧
    ∀ (T : Tube d) (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ENNReal.ofReal (a * δ^(d-1)) ≤ volume (tubeSet T δ) ∧
        volume (tubeSet T δ) ≤ ENNReal.ofReal (b * δ^(d-1))

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.provePrintedTubeVolume : printedTubeVolume := by
  intro d hd
  refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, fun T δ hδ _ => ?_⟩
  simp [volume_tubeSet T hδ]




open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
structure KakeyaRestrictionReadback.WidthOneTube (d : ℕ) where
  geometry : Tube d
  length : Option ℝ

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
noncomputable def KakeyaRestrictionReadback.widthOneSet {d : ℕ} (T : WidthOneTube d) : Set (Space d) :=
  {x | ∀ i,
    if i = T.geometry.longAxis then
      ∀ L ∈ T.length, |dot (T.geometry.frame i) (x - T.geometry.center)| ≤ L/2
    else |dot (T.geometry.frame i) (x - T.geometry.center)| ≤ 1/2}

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.measurable_widthOneSet {d : ℕ} (T : WidthOneTube d) :
    MeasurableSet (widthOneSet T) := by
  have hEq : widthOneSet T =
      ⋂ i : Fin d, {x | if i = T.geometry.longAxis then
        ∀ L ∈ T.length, |dot (T.geometry.frame i) (x - T.geometry.center)| ≤ L/2
        else |dot (T.geometry.frame i) (x - T.geometry.center)| ≤ 1/2} := by
    ext x
    simp [widthOneSet]
  rw [hEq]
  apply MeasurableSet.iInter
  intro i
  have hc : Continuous (fun x : Space d => |dot (T.geometry.frame i) (x - T.geometry.center)|) := by
    unfold dot
    fun_prop
  by_cases hi : i = T.geometry.longAxis
  · subst i
    simp only [ite_true]
    cases hL : T.length with
    | none => simp
    | some L => simpa [hL] using measurableSet_le hc.measurable (measurable_const (a := L / 2))
  · simp only [hi, ite_false]
    exact measurableSet_le hc.measurable measurable_const

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
noncomputable def KakeyaRestrictionReadback.widthOneInd {d : ℕ} (T : WidthOneTube d) : Space d → ℝ :=
  (widthOneSet T).indicator (fun _ => 1)

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
noncomputable def KakeyaRestrictionReadback.widthOneSum {d : ℕ} (T : List (WidthOneTube d)) (x : Space d) : ℝ :=
  (T.map (fun t => widthOneInd t x)).sum

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.measurable_widthOneSum {d : ℕ} (T : List (WidthOneTube d)) :
    Measurable (widthOneSum T) := by
  induction T with
  | nil =>
    change Measurable (fun _ : Space d => (0:ℝ))
    exact measurable_const
  | cons t T h =>
    change Measurable (fun x => widthOneInd t x + widthOneSum T x)
    exact (measurable_const.indicator (measurable_widthOneSet t)).add h

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.widthOne_nonneg {d : ℕ} (T : List (WidthOneTube d)) (x : Space d) :
    0 ≤ widthOneSum T x := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.widthOne_le {d : ℕ} (T : List (WidthOneTube d)) (x : Space d) :
    widthOneSum T x ≤ (T.length : ℝ) := by
  have h z (hz : z ∈ T.map (fun t => widthOneInd t x)) : z ≤ (1:ℝ) := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    by_cases ht : x ∈ widthOneSet t <;> simp [widthOneInd,ht]
  simpa [widthOneSum,nsmul_eq_mul] using List.sum_le_length_nsmul _ _ h

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
noncomputable def KakeyaRestrictionReadback.scaleCenter {d : ℕ} (r : ℝ) (T : Tube d) : Tube d :=
  { T with center := r • T.center }

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.dot_smul_right {d : ℕ} (u w : Space d) (a : ℝ) :
    dot u (a • w) = a * dot u w := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.scale_to_unit_length {d : ℕ} (T : Tube d) {r : ℝ} (hr : 0 < r)
    (x : Space d) :
    r • x ∈ tubeSet (scaleCenter r T) r ↔
      x ∈ widthOneSet ⟨T, some r⁻¹⟩ := by
  simp only [tubeSet, Set.mem_ofPred_eq, widthOneSet, scaleCenter, ← smul_sub, dot_smul_right,
    abs_mul, abs_of_pos hr]
  apply forall_congr'
  intro i
  by_cases hi : i = T.longAxis
  · simp only [hi, ite_true, Option.mem_some_iff]
    have hc : r⁻¹ / 2 = (1/2 : ℝ) / r := by ring
    constructor
    · intro h L hL
      subst L
      rw [hc]
      exact (le_div_iff₀ hr).mpr (by simpa [mul_comm] using h)
    · intro h
      have hh := h r⁻¹ rfl
      rw [hc] at hh
      simpa [mul_comm] using (le_div_iff₀ hr).mp hh
  · simp only [hi, ite_false]
    rw [show r / 2 = r * (1/2 : ℝ) by ring, mul_le_mul_iff_right₀ hr]


open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.widthOne_scale_norm {d : ℕ} {p : ℝ≥0∞} (hp₀ : p ≠ 0)
    (f : Space d → ℝ) (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x => f (r • x)) p volume =
      (ENNReal.ofReal r) ^ (-(d : ℝ) / p.toReal) * eLpNorm f p volume := by
  have hmap : Measure.map (fun x : Space d => r • x) volume =
      ENNReal.ofReal ((r^d)⁻¹) • volume := by
    simpa [abs_of_nonneg (by positivity : 0 ≤ (r^d)⁻¹)] using
      (Measure.map_addHaar_smul (μ := (volume : Measure (Space d))) hr.ne')
  have hm : Measurable (fun x : Space d => r • x) := by fun_prop
  change eLpNorm (f ∘ fun x => r • x) p volume = _
  rw [← eLpNorm_map_measure hf.aestronglyMeasurable hm.aemeasurable, hmap]
  by_cases hpT : p = ∞
  · subst p
    have hz : ENNReal.ofReal ((r^d)⁻¹) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (pow_pos hr _))
    rw [eLpNorm_smul_measure_of_ne_zero hz]
    simp
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top hp₀ hpT]
  simp only [one_div, ENNReal.toReal_inv, smul_eq_mul]
  rw [ENNReal.ofReal_inv_of_pos (pow_pos hr _), ENNReal.ofReal_pow hr.le,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg, ← ENNReal.rpow_mul]
  simp only [div_eq_mul_inv]

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
noncomputable def KakeyaRestrictionReadback.widthProduct {d : ℕ} (T : Fin d → List (WidthOneTube d))
    (x : Space d) : ℝ := ∏ j, widthOneSum (T j) x

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.widthProduct_nonneg {d : ℕ} (T : Fin d → List (WidthOneTube d)) (x : Space d) :
    0 ≤ widthProduct T x := Finset.prod_nonneg (fun j _ => widthOne_nonneg (T j) x)

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.widthProduct_measurable {d : ℕ} (T : Fin d → List (WidthOneTube d)) :
    Measurable (widthProduct T) := Finset.measurable_prod _ (fun j _ => measurable_widthOneSum (T j))

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.setLength {d : ℕ} (L : Option ℝ) (T : Fin d → List (Tube d)) :
    Fin d → List (WidthOneTube d) := fun j => (T j).map (fun t => ⟨t,L⟩)

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.eraseLength {d : ℕ} (T : Fin d → List (WidthOneTube d)) :
    Fin d → List (Tube d) := fun j => (T j).map WidthOneTube.geometry

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.scaleCenter_inv {d : ℕ} (T : Tube d) {r : ℝ} (hr : 0 < r) :
    scaleCenter r (scaleCenter r⁻¹ T) = T := by
  cases T
  simp [scaleCenter,smul_smul,hr.ne']

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.transversal_scaleCenter {d : ℕ} {θ : ℝ}
    (T : Fin d → List (Tube d)) (r : ℝ) :
    transversal θ (fun j => (T j).map (scaleCenter r)) ↔ transversal θ T := by
  constructor
  · intro h j t ht
    exact h j (scaleCenter r t) (List.mem_map.mpr ⟨t,ht,rfl⟩)
  · intro h j t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact h j u hu

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.tubeSum_scale {d : ℕ} (T : List (Tube d)) {r : ℝ} (hr : 0 < r) (x : Space d) :
    tubeSum (T.map (scaleCenter r)) r (r • x) =
      widthOneSum (T.map (fun t => ⟨t, some r⁻¹⟩)) x := by
  induction T with
  | nil => rfl
  | cons t T h =>
    change indicator (scaleCenter r t) r (r • x) + tubeSum (T.map (scaleCenter r)) r (r • x) =
      widthOneInd ⟨t, some r⁻¹⟩ x + widthOneSum (T.map (fun t => ⟨t, some r⁻¹⟩)) x
    rw [h]
    congr 1
    by_cases hx : x ∈ widthOneSet ⟨t, some r⁻¹⟩
    · simp [widthOneInd, indicator, (scale_to_unit_length t hr x).mpr hx, hx]
    · simp [widthOneInd, indicator, mt (scale_to_unit_length t hr x).mp hx, hx]

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.volumePower {d : ℕ} (q : ℝ≥0∞) (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal r) ^ ((d : ℝ) / (q / (d : ℝ≥0∞)).toReal) =
      (ENNReal.ofReal (r ^ ((d : ℝ) / q.toReal))) ^ d := by
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast]
  symm
  rw [← ENNReal.ofReal_rpow_of_nonneg hr.le (show 0 ≤ (d : ℝ) / q.toReal by positivity),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hq : q.toReal = 0
  · simp [hq]
  field_simp

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.normScaledTubes {d : ℕ} (hd : 0 < d) {q : ℝ≥0∞} (hq : q ≠ 0)
    (T : Fin d → List (Tube d)) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x : Space d => ∏ j, tubeSum ((T j).map (scaleCenter r)) r x)
      (q / (d : ℝ≥0∞)) volume =
      (ENNReal.ofReal (r ^ ((d : ℝ) / q.toReal))) ^ d *
      eLpNorm (widthProduct (setLength (some r⁻¹) T)) (q / (d : ℝ≥0∞)) volume := by
  let F := fun x : Space d => ∏ j, tubeSum ((T j).map (scaleCenter r)) r x
  have hF : Measurable F := Finset.measurable_prod _ (fun j _ => measurable_tubeSum _ r)
  have hP : q / (d : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hq, ENNReal.natCast_ne_top d⟩
  have hProduct : (fun x => F (r • x)) = widthProduct (setLength (some r⁻¹) T) := by
    funext x
    exact Finset.prod_congr rfl (fun j _ => tubeSum_scale (T j) hr x)
  have h := widthOne_scale_norm hP F hF hr
  rw [hProduct, neg_div, ENNReal.rpow_neg, volumePower q hd hr] at h
  have hR : (ENNReal.ofReal (r ^ ((d : ℝ) / q.toReal))) ^ d ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hr _))
  have hRT : (ENNReal.ofReal (r ^ ((d : ℝ) / q.toReal))) ^ d ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  calc
    _ = 1 * eLpNorm F (q / (d : ℝ≥0∞)) volume := (one_mul _).symm
    _ = _ := by rw [← ENNReal.mul_inv_cancel hR hRT, mul_assoc, ← h]

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.tube_rhs_scale {d : ℕ} (q : ℝ≥0∞) (C : ℝ)
    (T : Fin d → List (Tube d)) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (C * r^(-(0:ℝ))) *
      ∏ j, ENNReal.ofReal (r ^ ((d : ℝ) / q.toReal) * (((T j).map (scaleCenter r)).length : ℝ)) =
      (ENNReal.ofReal (r ^ ((d : ℝ) / q.toReal))) ^ d *
      (ENNReal.ofReal C * ∏ j, ((T j).length : ℝ≥0∞)) := by
  simp only [neg_zero, Real.rpow_zero, mul_one, List.length_map,
    ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ENNReal.ofReal_natCast,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ac_rfl

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.longestFinite {d : ℕ} (hd : 0 < d) {q : ℝ≥0∞} (hq : q ≠ 0)
    {θ C : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : Fin d → List (Tube d), transversal θ T →
      eLpNorm (fun x : Space d => ∏ j, tubeSum (T j) δ x) (q / (d : ℝ≥0∞)) volume ≤
        ENNReal.ofReal (C * δ ^ (-(0 : ℝ))) *
        ∏ j, ENNReal.ofReal (δ ^ ((d : ℝ) / q.toReal) * ((T j).length : ℝ)))
    (T : Fin d → List (Tube d)) (hT : transversal θ T) {L : ℝ} (hL : 1 ≤ L) :
    eLpNorm (widthProduct (setLength (some L) T)) (q / (d : ℝ≥0∞)) volume ≤
      ENNReal.ofReal C * ∏ j, ((T j).length : ℝ≥0∞) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let r := L⁻¹
  have hr : 0 < r := inv_pos.mpr hL₀
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ hL
  have hi : r⁻¹ = L := inv_inv L
  have hEst := h r hr hr₁ _ ((transversal_scaleCenter T r).2 hT)
  rw [normScaledTubes hd hq T hr, tube_rhs_scale q C T hr, hi] at hEst
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr
    (Real.rpow_pos_of_pos hr _))) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).1 hEst

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.le_widthOneInd {d : ℕ} (t u : WidthOneTube d)
    (h : widthOneSet t ⊆ widthOneSet u) (x : Space d) :
    widthOneInd t x ≤ widthOneInd u x := by
  by_cases hx : x ∈ widthOneSet t
  · simp [widthOneInd, hx, h hx]
  · simp [widthOneInd, hx, Set.indicator_nonneg]

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.widthOne_finite_mono {d : ℕ} (T : Tube d) {a b : ℝ} (h : a ≤ b) :
    widthOneSet ⟨T,some a⟩ ⊆ widthOneSet ⟨T,some b⟩ := by
  intro x hx i
  specialize hx i
  by_cases hi : i = T.longAxis
  · subst i
    simp only [ite_true, Option.mem_some_iff] at hx ⊢
    intro L hL
    subst L
    exact (hx a rfl).trans (by linarith)
  · simpa only [hi, ite_false] using hx

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.widthOne_le_inf {d : ℕ} (T : WidthOneTube d) :
    widthOneSet T ⊆ widthOneSet ⟨T.geometry,none⟩ := by
  intro x hx i
  specialize hx i
  by_cases hi : i = T.geometry.longAxis
  · simp [hi]
  · simpa only [hi, ite_false] using hx

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.widthOne_inf_list {d : ℕ} (T : List (WidthOneTube d)) (x : Space d) :
    widthOneSum T x ≤
      widthOneSum ((T.map WidthOneTube.geometry).map (fun t => ⟨t,none⟩)) x := by
  induction T with
  | nil => exact le_rfl
  | cons t T IH =>
    exact add_le_add (le_widthOneInd t ⟨t.geometry,none⟩ (widthOne_le_inf t) x) IH

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.widthOne_finite_list {d : ℕ} (T : List (Tube d)) (x : Space d)
    {a b : ℝ} (hab : a ≤ b) :
    widthOneSum (T.map (fun t => ⟨t,some a⟩)) x ≤
      widthOneSum (T.map (fun t => ⟨t,some b⟩)) x := by
  induction T with
  | nil => exact le_rfl
  | cons t T IH =>
    exact add_le_add (le_widthOneInd _ _ (widthOne_finite_mono t hab) x) IH

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.eventually_all_points_fit {d : ℕ} (T : List (Tube d)) (x : Space d) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
      widthOneSum (T.map (fun t => ⟨t,some ((m : ℝ)+1)⟩)) x =
      widthOneSum (T.map (fun t => ⟨t,none⟩)) x := by
  induction T with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons t T IH =>
    obtain ⟨n,hn⟩ := IH
    obtain ⟨k,hk⟩ := exists_nat_gt (2 * |dot (t.frame t.longAxis) (x-t.center)|)
    refine ⟨max n k, fun m hm => ?_⟩
    have hnm := le_trans (le_max_left n k) hm
    have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right n k) hm
    change widthOneInd ⟨t,some ((m : ℝ)+1)⟩ x +
      widthOneSum (T.map (fun u => ⟨u,some ((m : ℝ)+1)⟩)) x =
      widthOneInd ⟨t,none⟩ x + widthOneSum (T.map (fun u => ⟨u,none⟩)) x
    rw [hn m hnm]
    congr 1
    have hf : x ∈ widthOneSet ⟨t,some ((m : ℝ)+1)⟩ ↔ x ∈ widthOneSet ⟨t,none⟩ := by
      refine ⟨fun hx => widthOne_le_inf ⟨t,some ((m : ℝ)+1)⟩ hx, fun h i => ?_⟩
      specialize h i
      by_cases hi : i = t.longAxis
      · subst i
        simp only [ite_true, Option.mem_some_iff]
        intro L hL
        subst L
        linarith
      · simpa only [hi, ite_false] using h
    by_cases h : x ∈ widthOneSet ⟨t,none⟩ <;> simp [widthOneInd,h,hf]

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.all_width_infinite_bound {d : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0)
    (T : Fin d → List (Tube d)) {B : ℝ≥0∞}
    (hBound : ∀ n : ℕ,
      eLpNorm (widthProduct (setLength (some ((n : ℝ)+1)) T)) p volume ≤ B) :
    eLpNorm (widthProduct (setLength none T)) p volume ≤ B := by
  let F : ℕ → Space d → ℝ := fun n => widthProduct (setLength (some ((n : ℝ)+1)) T)
  let G : Space d → ℝ := widthProduct (setLength none T)
  have hMeas (n : ℕ) : Measurable (F n) := widthProduct_measurable _
  have hG : Measurable G := widthProduct_measurable _
  have hMono : Monotone F := by
    intro a b hab x
    apply Finset.prod_le_prod₀ (fun j _ => widthOne_nonneg _ _)
    intro j hj
    exact widthOne_finite_list (T j) x
      (by
        have h : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        linarith)
  have hEvent (x : Space d) : ∃ n : ℕ, F n x = G x := by
    choose f hf using fun j => eventually_all_points_fit (T j) x
    let n := Finset.univ.sup f
    exact ⟨n,Finset.prod_congr rfl fun j hj => hf j n (Finset.le_sup hj)⟩
  have hFG (n : ℕ) (x : Space d) : F n x ≤ G x := by
    apply Finset.prod_le_prod₀ (fun j _ => widthOne_nonneg _ _)
    intro j hj
    have h (t : Tube d) : widthOneSet ⟨t,some ((n : ℝ)+1)⟩ ⊆ widthOneSet ⟨t,none⟩ :=
      widthOne_le_inf _
    change widthOneSum ((T j).map (fun t => ⟨t,some ((n : ℝ)+1)⟩)) x ≤
      widthOneSum ((T j).map (fun t => ⟨t,none⟩)) x
    generalize T j = seq
    induction seq with
    | nil => exact le_rfl
    | cons t ts IH => exact add_le_add (le_widthOneInd _ _ (h t) x) IH
  have hNF (n : ℕ) (x : Space d) : ‖F n x‖ₑ = ENNReal.ofReal (F n x) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (widthProduct_nonneg _ _)]
  have hNG (x : Space d) : ‖G x‖ₑ = ENNReal.ofReal (G x) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (widthProduct_nonneg _ _)]
  by_cases hTop : p = ∞
  · subst p
    rw [eLpNorm_exponent_top hG.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    have hAE (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ₑ ≤ B := by
      have h := hBound n
      change eLpNorm (F n) ∞ volume ≤ B at h
      rw [eLpNorm_exponent_top (hMeas n).aestronglyMeasurable] at h
      filter_upwards [ae_le_eLpNormEssSup (f := F n) (μ := volume)] with x hx using hx.trans h
    filter_upwards [ae_all_iff.mpr hAE] with x hx
    obtain ⟨n,hn⟩ := hEvent x
    exact hn ▸ (hx n)
  have hPos : 0 < p.toReal := ENNReal.toReal_pos hp hTop
  let H : ℕ → Space d → ℝ≥0∞ := fun n x => ‖F n x‖ₑ ^ p.toReal
  have hH (n : ℕ) : Measurable (H n) := (hMeas n).eNorm.pow_const _
  have hHM : Monotone H := by
    intro a b hab x
    change ‖F a x‖ₑ ^ p.toReal ≤ ‖F b x‖ₑ ^ p.toReal
    rw [hNF,hNF]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hMono hab x)) hPos.le
  have hSup : (fun x => ‖G x‖ₑ ^ p.toReal) = fun x => ⨆ n, H n x := by
    funext x
    refine le_antisymm ?_ (iSup_le fun n => ?_)
    · obtain ⟨n,hn⟩ := hEvent x
      rw [← hn]
      exact le_iSup (fun n => H n x) n
    · change ‖F n x‖ₑ ^ p.toReal ≤ ‖G x‖ₑ ^ p.toReal
      rw [hNF,hNG]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hFG n x)) hPos.le
  have hLin (n : ℕ) : (∫⁻ x, H n x) ≤ B ^ p.toReal := by
    have h := hBound n
    change eLpNorm (F n) p volume ≤ B at h
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hTop (hMeas n).aestronglyMeasurable] at h
    have hh := ENNReal.rpow_le_rpow h hPos.le
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hPos.ne', ENNReal.rpow_one] at hh
  change eLpNorm G p volume ≤ B
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hTop hG.aestronglyMeasurable, hSup,
    lintegral_iSup hH hHM]
  calc
    _ ≤ (B ^ p.toReal) ^ (1/p.toReal) :=
      ENNReal.rpow_le_rpow (iSup_le hLin) (by positivity)
    _ = B := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hPos.ne', ENNReal.rpow_one]

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.widthOneEstimate (d : ℕ) (q : ℝ≥0∞) : Prop :=
  ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
    ∀ T : Fin d → List (WidthOneTube d), transversal θ (eraseLength T) →
      eLpNorm (widthProduct T) (q / (d : ℝ≥0∞)) volume ≤
        ENNReal.ofReal C * ∏ j, ((T j).length : ℝ≥0∞)

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedWidthOneEquivalence : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q : ℝ≥0∞, (d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞) ≤ q →
    (kakeyaEstimate d q 0 ↔ widthOneEstimate d q)

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.provePrintedWidthOneEquivalence : printedWidthOneEquivalence := by
  intro d hd q hq
  have hd0 : 0 < d := by omega
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (by
    apply ENNReal.div_pos
    · exact_mod_cast hd0.ne'
    · exact ENNReal.natCast_ne_top _) hq).ne'
  have hP : q / (d : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hq0, ENNReal.natCast_ne_top d⟩
  constructor
  · rintro ⟨θ,C,hθ,hC,h⟩
    refine ⟨θ,C,hθ,hC,fun T hT => ?_⟩
    have hN := all_width_infinite_bound hP (eraseLength T) (fun n =>
      longestFinite hd0 hq0 h (eraseLength T) hT (L := (n : ℝ)+1)
        (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    simp only [eraseLength, List.length_map] at hN
    apply le_trans (eLpNorm_mono_real (widthProduct_measurable T).aestronglyMeasurable
      (fun x => ?_)) hN
    rw [Real.norm_of_nonneg (widthProduct_nonneg T x)]
    exact Finset.prod_le_prod₀ (fun j _ => widthOne_nonneg _ _)
      (fun j _ => widthOne_inf_list (T j) x)
  · rintro ⟨θ,C,hθ,hC,h⟩
    refine ⟨θ,C,hθ,hC,fun r hr hr1 T hT => ?_⟩
    let U : Fin d → List (Tube d) := fun j => (T j).map (scaleCenter r⁻¹)
    have hU : (fun j => (U j).map (scaleCenter r)) = T := by
      funext j
      simp [U, List.map_map, Function.comp_def, scaleCenter_inv _ hr]
    have hTrans : transversal θ (eraseLength (setLength (some r⁻¹) U)) := by
      have he : eraseLength (setLength (some r⁻¹) U) = U := by
        funext j
        simp [setLength,eraseLength,List.map_map,Function.comp_def]
      rw [he]
      exact (transversal_scaleCenter T r⁻¹).2 hT
    have hNorm := normScaledTubes hd0 hq0 U hr
    have hRhs := tube_rhs_scale q C U hr
    have hu (j : Fin d) : (U j).map (scaleCenter r) = T j := congrFun hU j
    simp only [hu] at hNorm hRhs
    change eLpNorm (fun x => ∏ j, tubeSum (T j) r x) (q / (d : ℝ≥0∞)) volume ≤ _
    rw [hNorm,hRhs]
    exact mul_le_mul_right (by simpa only [setLength,List.length_map] using h _ hTrans) _




open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped RealInnerProductSpace ENNReal BigOperators in
theorem KakeyaRestrictionReadback.centered_frame_unit {d : ℕ} (T : Tube d) (i : Fin d) :
    ‖T.frame i‖ = 1 := (orthonormal_frame T).norm_eq_one i

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped RealInnerProductSpace ENNReal BigOperators in
theorem KakeyaRestrictionReadback.centered_norm_coord {d : ℕ} (x : Space d) :
    ‖x‖ ≤ ∑ i, |x i| := by
  classical
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  calc
    ‖x‖ = ‖∑ i, x i • B i‖ := by
      congr 1
      symm
      simpa [B] using B.sum_repr x
    _ ≤ ∑ i, ‖x i • B i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul, Real.norm_eq_abs, B.orthonormal.norm_eq_one]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped RealInnerProductSpace ENNReal BigOperators in
theorem KakeyaRestrictionReadback.centered_ball_in_tube {d : ℕ} (T : Tube d) (hT : T.center = 0)
    {δ : ℝ} (hδ : δ ≤ 1) {x : Space d} (hx : x ∈ Metric.ball 0 (δ/2)) :
    x ∈ tubeSet T δ := by
  have hN : ‖x‖ < δ/2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  intro i
  rw [hT, sub_zero, dot_inner]
  have hC := norm_inner_le_norm (𝕜 := ℝ) (T.frame i) x
  rw [centered_frame_unit, one_mul, Real.norm_eq_abs] at hC
  split <;> linarith

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped RealInnerProductSpace ENNReal BigOperators in
theorem KakeyaRestrictionReadback.centered_residual {d : ℕ} (T : Tube d) (hT : T.center = 0)
    {δ : ℝ} (hδ : 0 < δ) {x : Space d} (hx : x ∈ tubeSet T δ) :
    ‖x - dot (T.frame T.longAxis) x • T.frame T.longAxis‖ ≤ (d : ℝ) * (δ/2) := by
  let A := frameBasis T
  let u := T.frame T.longAxis
  let y := x - dot u x • u
  have hrepr (i : Fin d) : A.repr x i = dot (T.frame i) x := by
    rw [OrthonormalBasis.repr_apply_apply, show A i = T.frame i from basis_frame T i, ← dot_inner]
  have hunit : A.repr u = EuclideanSpace.single T.longAxis 1 := by
    rw [show u = A T.longAxis from (basis_frame T _).symm, OrthonormalBasis.repr_self]
  have hbound (i : Fin d) : |A.repr y i| ≤ δ/2 := by
    have hn := hx i
    rw [hT, sub_zero] at hn
    change |A.repr (x-dot u x • u) i| ≤ δ/2
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, hrepr, hunit]
    by_cases hi : i = T.longAxis
    · subst i
      simpa [u, EuclideanSpace.single] using (show 0 ≤ δ/2 by positivity)
    · simpa [EuclideanSpace.single, hi] using hn
  have h := centered_norm_coord (A.repr y)
  rw [A.repr.norm_map] at h
  refine h.trans ?_
  simpa [Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun i _ => hbound i)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped RealInnerProductSpace ENNReal BigOperators in
theorem KakeyaRestrictionReadback.centered_opposite_coord {d : ℕ} (T : Tube d) (hT : T.center = 0)
    (a b : Fin d) (hab : b ≠ a) {θ δ : ℝ} (hδ : 0 < δ)
    (hdir : ‖T.frame T.longAxis - unit a‖ < θ) {x : Space d} (hx : x ∈ tubeSet T δ) :
    |x b| ≤ (d : ℝ) * (δ/2) + θ * ‖x‖ := by
  let u := T.frame T.longAxis
  let s := dot u x
  have hunit (i : Fin d) : ‖unit i‖ = 1 := by
    simp [unit, EuclideanSpace.single, PiLp.norm_single]
  have he (i : Fin d) (z : Space d) : inner ℝ (unit i) z = z i := by
    simp [unit, EuclideanSpace.inner_single_left]
  have hn : |s| ≤ ‖x‖ := by
    rw [show s = inner ℝ u x from dot_inner _ _, ← Real.norm_eq_abs]
    simpa [u,centered_frame_unit] using norm_inner_le_norm (𝕜 := ℝ) u x
  have hz : inner ℝ (unit b) (unit a) = 0 := by
    rw [he]
    simp [unit, EuclideanSpace.single, hab]
  have hu : |inner ℝ (unit b) u| ≤ θ := by
    have hh := norm_inner_le_norm (𝕜 := ℝ) (unit b) (u - unit a)
    rw [inner_sub_right, hz, sub_zero, hunit, one_mul, Real.norm_eq_abs] at hh
    exact hh.trans hdir.le
  have hr : |inner ℝ (unit b) (x-s • u)| ≤ (d : ℝ) * (δ/2) := by
    have hh := norm_inner_le_norm (𝕜 := ℝ) (unit b) (x-s • u)
    rw [Real.norm_eq_abs, hunit, one_mul] at hh
    exact hh.trans (centered_residual T hT hδ hx)
  have hs : inner ℝ (unit b) (x-s • u) + s * inner ℝ (unit b) u = x b := by
    rw [inner_sub_right, inner_smul_right, he]
    simp
  rw [← hs]
  refine (abs_add_le _ _).trans (add_le_add hr ?_)
  rw [abs_mul, mul_comm θ]
  exact mul_le_mul hn hu (abs_nonneg _) (norm_nonneg _)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped RealInnerProductSpace ENNReal BigOperators in
theorem KakeyaRestrictionReadback.centered_tubeSum_eq {d : ℕ} (T : List (Tube d)) (δ : ℝ) (x : Space d)
    (h : ∀ t ∈ T, x ∈ tubeSet t δ) :
    tubeSum T δ x = (T.length : ℝ) := by
  induction T with
  | nil => simp [tubeSum]
  | cons t T IH =>
    have h' (u) (hu : u ∈ T) := h u (List.mem_cons_of_mem t hu)
    change indicator t δ x + tubeSum T δ x = _
    simp [indicator,h t List.mem_cons_self, IH h', add_comm]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped RealInnerProductSpace ENNReal BigOperators in
theorem KakeyaRestrictionReadback.centered_tubeSum_zero {d : ℕ} (T : List (Tube d)) (δ : ℝ) (x : Space d)
    (h : ∀ t ∈ T, x ∉ tubeSet t δ) :
    tubeSum T δ x = 0 := by
  induction T with
  | nil => rfl
  | cons t T IH =>
    have h' (u) (hu : u ∈ T) := h u (List.mem_cons_of_mem t hu)
    change indicator t δ x + tubeSum T δ x = _
    simp [indicator,h t List.mem_cons_self, IH h']

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped RealInnerProductSpace ENNReal BigOperators in
theorem KakeyaRestrictionReadback.centered_ball_norm {d : ℕ} (p : ℝ≥0∞) (hp : p ≠ 0) {δ r c : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hc : 0 ≤ c) :
    eLpNorm ((Metric.ball (0 : Space d) (δ*r)).indicator (fun _ => c)) p volume =
      (volume (Metric.ball (0 : Space d) r)) ^ (1/p.toReal) *
      ((ENNReal.ofReal δ) ^ ((d : ℝ) / p.toReal) * ENNReal.ofReal c) := by
  have hrδ : 0 < δ*r := mul_pos hδ hr
  rw [eLpNorm_indicator_const' measurableSet_ball.nullMeasurableSet
    (Metric.measure_ball_pos volume _ hrδ).ne' hp]
  have hV : volume (Metric.ball (0 : Space d) (δ*r)) =
      (ENNReal.ofReal δ)^d * volume (Metric.ball (0 : Space d) r) := by
    simpa [finrank_euclideanSpace_fin, ENNReal.ofReal_pow hδ.le] using
      (Measure.addHaar_ball_mul_of_pos (μ := (volume : Measure (Space d))) (0 : Space d) hδ r)
  rw [hV, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, mul_one_div, ← ofReal_norm, Real.norm_of_nonneg hc]
  ac_rfl

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped RealInnerProductSpace ENNReal BigOperators in
def KakeyaRestrictionReadback.printedCenteredTubeComparability : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q : ℝ≥0∞, (d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞) ≤ q →
    ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ T : Fin d → List (Tube d), transversal θ T → (∀ j, ∀ t ∈ T j, t.center = 0) →
      let F := fun x : Space d => ∏ j, tubeSum (T j) δ x
      let W := ∏ j, ENNReal.ofReal (δ ^ ((d : ℝ) / q.toReal) * ((T j).length : ℝ))
      ENNReal.ofReal c * W ≤ eLpNorm F (q / (d : ℝ≥0∞)) volume ∧
        eLpNorm F (q / (d : ℝ≥0∞)) volume ≤ ENNReal.ofReal C * W

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped RealInnerProductSpace ENNReal BigOperators in
theorem KakeyaRestrictionReadback.provePrintedCenteredTubeComparability : printedCenteredTubeComparability := by
  intro d hd q hq
  classical
  let p := q / (d : ℝ≥0∞)
  have hd0 : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hd0
  have hq0 : q ≠ 0 := ne_of_gt <| lt_of_lt_of_le
    (ENNReal.div_pos (by exact_mod_cast hd0.ne') (ENNReal.natCast_ne_top _)) hq
  have hp : p ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hq0,ENNReal.natCast_ne_top _⟩
  let θ : ℝ := 1/(2*(d:ℝ))
  let R : ℝ := (d : ℝ)^2+1
  let mass := fun r => (volume (Metric.ball (0 : Space d) r)) ^ (1/p.toReal)
  have hm₀ {r : ℝ} (hr : 0 < r) : mass r ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (Metric.measure_ball_pos volume _ hr) (by positivity)).ne'
  have hmT (r : ℝ) : mass r ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  refine ⟨θ,(mass (1/2)).toReal,(mass R).toReal,by positivity,
    ENNReal.toReal_pos (hm₀ (by norm_num)) (hmT _), ENNReal.toReal_pos (hm₀ (by dsimp [R]; positivity)) (hmT _),
    ?_⟩
  intro δ hδ hδ1 T hT hOrigin F W
  let N : ℝ := ∏ j, ((T j).length : ℝ)
  have hN : 0 ≤ N := Finset.prod_nonneg (fun _ _ => by positivity)
  have hF₀ (x : Space d) : 0 ≤ F x :=
    Finset.prod_nonneg (fun j _ => tubeSum_nonneg (T j) δ x)
  have hFMeas : Measurable F := Finset.measurable_prod _ (fun j _ => measurable_tubeSum (T j) δ)
  have hLower (x : Space d) : (Metric.ball (0 : Space d) (δ*(1/2))).indicator (fun _ => N) x ≤ F x := by
    by_cases hx : x ∈ Metric.ball (0 : Space d) (δ*(1/2))
    · rw [Set.indicator_of_mem hx]
      apply le_of_eq
      exact Finset.prod_congr rfl (fun j _ => (centered_tubeSum_eq (T j) δ x
        (fun t ht => centered_ball_in_tube t (hOrigin j t ht) hδ1
          (by simpa [div_eq_mul_inv] using hx))).symm)
    · rw [Set.indicator_of_notMem hx]
      exact hF₀ x
  have hSupport (x : Space d) (hx : F x ≠ 0) : x ∈ Metric.ball (0 : Space d) (δ*R) := by
    have hmem (j : Fin d) : ∃ t ∈ T j, x ∈ tubeSet t δ := by
      by_contra! hn
      apply hx
      exact Finset.prod_eq_zero (Finset.mem_univ j) (centered_tubeSum_zero (T j) δ x hn)
    have hCoord (i : Fin d) : |x i| ≤ (d : ℝ)*(δ/2) + θ*‖x‖ := by
      let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
      obtain ⟨j,hj⟩ := exists_ne i
      obtain ⟨t,ht,hxt⟩ := hmem j
      exact centered_opposite_coord t (hOrigin j t ht) j i (Ne.symm hj) hδ
        (hT j t ht) hxt
    have hB : ‖x‖ ≤ (d : ℝ)*((d : ℝ)*(δ/2) + θ*‖x‖) := by
      refine (centered_norm_coord x).trans ?_
      simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] using
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun i _ => hCoord i)
    have hCancel : (d : ℝ)*θ = 1/2 := by dsimp [θ]; field_simp
    have hBound : ‖x‖ ≤ (d : ℝ)^2 * δ := by
      rw [mul_add, ← mul_assoc (d : ℝ) θ ‖x‖, hCancel] at hB
      linarith
    rw [Metric.mem_ball,dist_zero_right]
    dsimp [R]
    nlinarith
  have hUpper (x : Space d) : F x ≤ (Metric.ball (0 : Space d) (δ*R)).indicator (fun _ => N) x := by
    by_cases hx : x ∈ Metric.ball (0 : Space d) (δ*R)
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_le_prod₀ (fun j _ => tubeSum_nonneg (T j) δ x)
        (fun j _ => tubeSum_le (T j) δ x)
    · rw [Set.indicator_of_notMem hx, not_ne_iff.mp (mt (hSupport x) hx)]
  have hNorm {r : ℝ} (hr : 0 < r) :
      eLpNorm ((Metric.ball (0 : Space d) (δ*r)).indicator (fun _ => N)) p volume = mass r * W := by
    rw [centered_ball_norm p hp hδ hr hN, volumePower q hd0 hδ]
    congr 1
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
    simp only [W, ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hm (r : ℝ) : ENNReal.ofReal (mass r).toReal = mass r := ENNReal.ofReal_toReal (hmT r)
  rw [hm, hm, ← hNorm (by norm_num : (0:ℝ) < 1/2), ← hNorm (show 0 < R by dsimp [R]; positivity)]
  constructor
  · apply eLpNorm_mono_real (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
    intro x
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => hN) x)]
    exact hLower x
  · exact eLpNorm_mono_real hFMeas.aestronglyMeasurable (fun x => by
      rw [Real.norm_of_nonneg (hF₀ x)]
      exact hUpper x)




open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.norm_bounded_by_coords (x : Space 2) :
    ‖x‖ ≤ |x 0| + |x 1| := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith [sq_abs (x 0), sq_abs (x 1), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.dot_sub_right {d : ℕ} (v x y : Space d) :
    dot v (x-y) = dot v x - dot v y := by
  simp only [dot, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.tube_short_diff {d : ℕ} (T : Tube d) {δ : ℝ} {x y : Space d}
    (hx : x ∈ tubeSet T δ) (hy : y ∈ tubeSet T δ)
    (i : Fin d) (hi : i ≠ T.longAxis) :
    |dot (T.frame i) (x-y)| ≤ δ := by
  have ha := hx i
  have hb := hy i
  rw [ite_eq_right hi] at ha hb
  rw [show x-y = (x-T.center) - (y-T.center) by abel, dot_sub_right]
  exact (abs_sub _ _).trans (by linarith)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.coords_residual (T : Tube 2) {δ : ℝ} (hδ : 0 ≤ δ) {x y : Space 2}
    (hx : x ∈ tubeSet T δ) (hy : y ∈ tubeSet T δ) :
    ‖(x-y) - dot (T.frame T.longAxis) (x-y) • T.frame T.longAxis‖ ≤ 2*δ := by
  let w := x-y
  let u := T.frame T.longAxis
  let B := frameBasis T
  let v := w - dot u w • u
  have hCoords (i : Fin 2) : |B.repr v i| ≤ δ := by
    have hrepr : B.repr w i = dot (T.frame i) w := by
      rw [OrthonormalBasis.repr_apply_apply, show B i = T.frame i from basis_frame T i, ← dot_inner]
    have hunit : B.repr u = EuclideanSpace.single T.longAxis 1 := by
      rw [show u = B T.longAxis from (basis_frame T T.longAxis).symm, OrthonormalBasis.repr_self]
    change |B.repr (w - dot u w • u) i| ≤ δ
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, hrepr, hunit]
    by_cases hi : i = T.longAxis
    · subst i
      simpa [u, PiLp.single_apply, EuclideanSpace.single] using hδ
    · simpa [EuclideanSpace.single, PiLp.single_apply, hi] using tube_short_diff T hx hy i hi
  have hl := norm_bounded_by_coords (B.repr v)
  rw [B.repr.norm_map] at hl
  exact hl.trans (by linarith [hCoords 0, hCoords 1])

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.frame_norm_one (T : Tube 2) (i : Fin 2) : ‖T.frame i‖ = 1 := by
  exact (orthonormal_frame T).norm_eq_one i

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.axis_inner (a : Fin 2) (w : Space 2) : inner ℝ (unit a) w = w a := by
  simp [unit, EuclideanSpace.inner_single_left]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.planar_opposite_coord (T : Tube 2) (a b : Fin 2) (hab : b ≠ a)
    (hdir : ‖T.frame T.longAxis - unit a‖ < 1/4) {δ : ℝ} (hδ : 0 ≤ δ)
    {x y : Space 2} (hx : x ∈ tubeSet T δ) (hy : y ∈ tubeSet T δ) :
    |(x-y) b| ≤ 2*δ + ‖x-y‖/4 := by
  let w := x-y
  let u := T.frame T.longAxis
  let s := dot u w
  have hunit (i : Fin 2) : ‖unit i‖ = 1 := by
    simp [unit, EuclideanSpace.single, PiLp.norm_single]
  have hn : |s| ≤ ‖w‖ := by
    rw [show s = inner ℝ u w from dot_inner _ _, ← Real.norm_eq_abs]
    simpa [u, frame_norm_one] using norm_inner_le_norm (𝕜 := ℝ) u w
  have hor : inner ℝ (unit b) (unit a) = 0 := by
    rw [axis_inner]
    simp [unit, EuclideanSpace.single, hab]
  have hd : |inner ℝ (unit b) u| ≤ 1/4 := by
    have hl := norm_inner_le_norm (𝕜 := ℝ) (unit b) (u - unit a)
    rw [inner_sub_right, hor, sub_zero, hunit, one_mul, Real.norm_eq_abs] at hl
    exact hl.trans hdir.le
  have hr : |inner ℝ (unit b) (w - s • u)| ≤ 2*δ := by
    have hh := norm_inner_le_norm (𝕜 := ℝ) (unit b) (w - s • u)
    rw [Real.norm_eq_abs, hunit, one_mul] at hh
    exact hh.trans (coords_residual T hδ hx hy)
  have hsum :
      inner ℝ (unit b) (w - s • u) + s * inner ℝ (unit b) u = w b := by
    rw [inner_sub_right, inner_smul_right, axis_inner b w]
    simp
  calc
    |w b| = |inner ℝ (unit b) (w - s • u) + s * inner ℝ (unit b) u| := by rw [hsum]
    _ ≤ |inner ℝ (unit b) (w - s • u)| + |s * inner ℝ (unit b) u| := abs_add_le _ _
    _ ≤ 2*δ + ‖w‖/4 := by
      rw [abs_mul, div_eq_mul_inv, ← one_div]
      exact add_le_add hr (mul_le_mul hn hd (abs_nonneg _) (norm_nonneg _))

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.planar_intersection_diameter (T S : Tube 2)
    (hT : ‖T.frame T.longAxis - unit 0‖ < 1/4)
    (hS : ‖S.frame S.longAxis - unit 1‖ < 1/4)
    {δ : ℝ} (hδ : 0 ≤ δ) {x y : Space 2}
    (hx : x ∈ tubeSet T δ ∩ tubeSet S δ)
    (hy : y ∈ tubeSet T δ ∩ tubeSet S δ) :
    dist x y ≤ 8*δ := by
  have h₀ := planar_opposite_coord S 1 0 (by decide) hS hδ hx.2 hy.2
  have h₁ := planar_opposite_coord T 0 1 (by decide) hT hδ hx.1 hy.1
  rw [dist_eq_norm]
  linarith [norm_bounded_by_coords (x-y)]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.planar_intersection_volume (T S : Tube 2)
    (hT : ‖T.frame T.longAxis - unit 0‖ < 1/4)
    (hS : ‖S.frame S.longAxis - unit 1‖ < 1/4)
    {δ : ℝ} (hδ : 0 < δ) :
    volume (tubeSet T δ ∩ tubeSet S δ) ≤
      ENNReal.ofReal ((8*δ)^2) * volume (Metric.closedBall (0 : Space 2) 1) := by
  by_cases hs : (tubeSet T δ ∩ tubeSet S δ).Nonempty
  · obtain ⟨y,hy⟩ := hs
    have hsub : tubeSet T δ ∩ tubeSet S δ ⊆ Metric.closedBall y (8*δ) :=
      fun _ hx => Metric.mem_closedBall.mpr (planar_intersection_diameter T S hT hS hδ.le hx hy)
    apply (measure_mono hsub).trans
    have h8 : 0 ≤ (8:ℝ)*δ := by positivity
    have hvol := Measure.addHaar_closedBall_mul volume y h8 (zero_le_one : (0:ℝ) ≤ 1)
    simpa using hvol.le
  · simp [Set.not_nonempty_iff_eq_empty.mp hs]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.measurable_tubeSet {d : ℕ} (T : Tube d) (δ : ℝ) :
    MeasurableSet (tubeSet T δ) := by
  have h : tubeSet T δ = indicator T δ ⁻¹' {(1 : ℝ)} := by
    classical
    ext x
    by_cases hx : x ∈ tubeSet T δ <;> simp [indicator,hx]
  rw [h]
  exact (measurable_ind T δ) (measurableSet_singleton _)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.nonnegative_indicator {d : ℕ} (T : Tube d) (δ : ℝ) (x : Space d) :
    0 ≤ indicator T δ x := by unfold indicator; split <;> norm_num

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.tube_pair_integral {d : ℕ} (T S : Tube d) (δ : ℝ) :
    (∫⁻ x : Space d, ENNReal.ofReal (indicator T δ x * indicator S δ x)) =
      volume (tubeSet T δ ∩ tubeSet S δ) := by
  have h_eq :
      (fun x : Space d => ENNReal.ofReal (indicator T δ x * indicator S δ x)) =
      (tubeSet T δ ∩ tubeSet S δ).indicator (fun _ => (1 : ℝ≥0∞)) := by
    classical
    funext x
    by_cases hx : x ∈ tubeSet T δ <;> by_cases hy : x ∈ tubeSet S δ <;>
      simp [indicator, hx, hy]
  rw [h_eq, lintegral_indicator_const ((measurable_tubeSet T δ).inter (measurable_tubeSet S δ)), one_mul]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.tube_sum_integral_bound {d : ℕ} (T S : List (Tube d)) (δ : ℝ) (B : ℝ≥0∞)
    (hpair : ∀ t ∈ T, ∀ s ∈ S, volume (tubeSet t δ ∩ tubeSet s δ) ≤ B) :
    (∫⁻ x : Space d, ENNReal.ofReal (tubeSum T δ x * tubeSum S δ x)) ≤
      (T.length : ℝ≥0∞) * (S.length : ℝ≥0∞) * B := by
  have hcons (t : Tube d) (L : List (Tube d)) (x : Space d) :
      tubeSum (t :: L) δ x = indicator t δ x + tubeSum L δ x := rfl
  have hleft (t : Tube d) :
      ∀ L : List (Tube d), (∀ s ∈ L, volume (tubeSet t δ ∩ tubeSet s δ) ≤ B) →
        (∫⁻ x : Space d, ENNReal.ofReal (indicator t δ x * tubeSum L δ x)) ≤ (L.length : ℝ≥0∞)*B := by
    intro L
    induction L with
    | nil => simp [tubeSum]
    | cons s tail ih =>
      intro hrows
      have hsplit (x : Space d) :
          ENNReal.ofReal (indicator t δ x * tubeSum (s :: tail) δ x) =
            ENNReal.ofReal (indicator t δ x * indicator s δ x) +
              ENNReal.ofReal (indicator t δ x * tubeSum tail δ x) := by
        rw [hcons, mul_add, ENNReal.ofReal_add]
        · exact mul_nonneg (nonnegative_indicator _ _ _) (nonnegative_indicator _ _ _)
        · exact mul_nonneg (nonnegative_indicator _ _ _) (tubeSum_nonneg _ _ _)
      simp only [hsplit]
      have hm : Measurable (fun x : Space d => ENNReal.ofReal (indicator t δ x * indicator s δ x)) :=
        ((measurable_ind t δ).mul (measurable_ind s δ)).ennreal_ofReal
      rw [lintegral_add_left hm (fun x => ENNReal.ofReal (indicator t δ x * tubeSum tail δ x)),
        tube_pair_integral]
      have h1 := hrows s (List.mem_cons_self ..)
      have h2 := ih (fun s hs => hrows s (List.mem_cons_of_mem _ hs))
      exact (add_le_add h1 h2).trans_eq (by simp [add_mul, add_comm])
  induction T with
  | nil => simp [tubeSum]
  | cons t tail ih =>
    have hsplit (x : Space d) :
        ENNReal.ofReal (tubeSum (t :: tail) δ x * tubeSum S δ x) =
          ENNReal.ofReal (indicator t δ x * tubeSum S δ x) +
            ENNReal.ofReal (tubeSum tail δ x * tubeSum S δ x) := by
      rw [hcons, add_mul, ENNReal.ofReal_add]
      · exact mul_nonneg (nonnegative_indicator _ _ _) (tubeSum_nonneg _ _ _)
      · exact mul_nonneg (tubeSum_nonneg _ _ _) (tubeSum_nonneg _ _ _)
    simp only [hsplit]
    have hm : Measurable (fun x : Space d => ENNReal.ofReal (indicator t δ x * tubeSum S δ x)) :=
      ((measurable_ind t δ).mul (measurable_tubeSum S δ)).ennreal_ofReal
    rw [lintegral_add_left hm (fun x => ENNReal.ofReal (tubeSum tail δ x * tubeSum S δ x))]
    have h1 := hleft t S (hpair t (List.mem_cons_self ..))
    have h2 := ih (fun s hs => hpair s (List.mem_cons_of_mem _ hs))
    exact (add_le_add h1 h2).trans_eq (by simp [add_mul, add_comm])

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.planar_sum_pair_bound (T S : List (Tube 2)) {δ : ℝ} (hδ : 0 < δ)
    (hT : ∀ t ∈ T, ‖t.frame t.longAxis - unit 0‖ < 1/4)
    (hS : ∀ s ∈ S, ‖s.frame s.longAxis - unit 1‖ < 1/4) :
    (∫⁻ x : Space 2, ENNReal.ofReal (tubeSum T δ x * tubeSum S δ x)) ≤
      (T.length : ℝ≥0∞) * (S.length : ℝ≥0∞) *
        (ENNReal.ofReal ((8*δ)^2) * volume (Metric.closedBall (0 : Space 2) 1)) :=
  tube_sum_integral_bound T S δ _ (fun t ht s hs => planar_intersection_volume t s (hT t ht) (hS s hs) hδ)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
def KakeyaRestrictionReadback.printedPlanarKakeyaEndpoint : Prop := kakeyaEstimate 2 2 0

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
theorem KakeyaRestrictionReadback.provePrintedPlanarKakeyaEndpoint : printedPlanarKakeyaEndpoint := by
  let V := volume (Metric.closedBall (0 : Space 2) 1)
  have hVpos : 0 < V := Metric.measure_closedBall_pos volume 0 zero_lt_one
  have hVfin : V ≠ ∞ := measure_closedBall_lt_top.ne
  let C := 64 * V.toReal
  have hc : 0 < C := mul_pos (by norm_num) (ENNReal.toReal_pos hVpos.ne' hVfin)
  refine ⟨1/4,C,by norm_num,hc,?_⟩
  intro δ hδ hδ1 Ts hTs
  have hq : (2 : ℝ≥0∞) / ↑(2 : ℕ) = 1 := ENNReal.div_self (by norm_num) (by simp)
  have hv : ENNReal.ofReal C = (64 : ℝ≥0∞) * V := by
    rw [show C = 64 * V.toReal from rfl, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hVfin]
    norm_num
  have hB : ENNReal.ofReal ((8*δ)^2) * V = ENNReal.ofReal C * ENNReal.ofReal δ ^ (2 : ℕ) := by
    rw [hv, ← ENNReal.ofReal_pow hδ.le,
      show (8*δ)^2 = 64 * δ^2 by ring, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64)]
    norm_num
    ac_rfl
  simp only [hq, Fin.prod_univ_two, neg_zero, Real.rpow_zero, mul_one]
  have hm : AEStronglyMeasurable (fun x : Space 2 => tubeSum (Ts 0) δ x * tubeSum (Ts 1) δ x)
      volume := ((measurable_tubeSum (Ts 0) δ).mul (measurable_tubeSum (Ts 1) δ)).aestronglyMeasurable
  change eLpNorm (fun x : Space 2 => tubeSum (Ts 0) δ x * tubeSum (Ts 1) δ x) 1 volume ≤ _
  rw [eLpNorm_one_eq_lintegral_eNorm hm]
  have hp : (fun x : Space 2 => ‖tubeSum (Ts 0) δ x * tubeSum (Ts 1) δ x‖ₑ) =
      fun x => ENNReal.ofReal (tubeSum (Ts 0) δ x * tubeSum (Ts 1) δ x) := by
    funext x
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (tubeSum_nonneg _ _ _) (tubeSum_nonneg _ _ _))]
  change (∫⁻ x, ‖tubeSum (Ts 0) δ x * tubeSum (Ts 1) δ x‖ₑ) ≤ _
  rw [hp]
  apply (planar_sum_pair_bound _ _ hδ (hTs 0) (hTs 1)).trans
  change _ * _ * (ENNReal.ofReal ((8*δ)^2) * V) ≤ _
  rw [hB]
  have he : ((2 : ℕ) : ℝ) / (2 : ℝ≥0∞).toReal = 1 := by norm_num
  simp only [he, Real.rpow_one, ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_natCast, pow_two]
  apply le_of_eq
  ac_rfl




open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.lp_finite_and_bounded {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) (hf : Measurable f) {B : ℝ≥0∞}
    (hB : ∀ x, ‖f x‖ₑ ≤ B) {r s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    eLpNorm' f r μ ≤ (eLpNorm' f s μ) ^ (s/r) * B ^ (1-s/r) := by
  have hr : 0 < r := hs.trans_le hsr
  have hdiff : 0 ≤ r-s := sub_nonneg.mpr hsr
  have hpow : (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ≤
      (∫⁻ x, ‖f x‖ₑ ^ s ∂μ) * B ^ (r-s) := by
    have hm : Measurable fun x => ‖f x‖ₑ ^ s := hf.eNorm.pow_const s
    rw [← lintegral_mul_const _ hm]
    apply lintegral_mono
    intro x
    calc
      ‖f x‖ₑ ^ r = ‖f x‖ₑ ^ s * ‖f x‖ₑ ^ (r-s) := by
        rw [← ENNReal.rpow_add_of_nonneg s (r-s) hs.le hdiff, add_sub_cancel]
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hB x) hdiff)
  rw [eLpNorm', eLpNorm']
  apply (ENNReal.rpow_le_rpow hpow (by positivity : 0 ≤ 1/r)).trans
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/r), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  have he₁ : 1 / s * (s / r) = 1 / r := by field_simp [hs.ne']
  have he₂ : (r - s) * (1 / r) = 1 - s / r := by field_simp [hr.ne']
  rw [he₁, he₂]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def KakeyaRestrictionReadback.endpointExponent (d : ℕ) : ℝ≥0∞ := (d : ℝ≥0∞) / (d-1 : ℕ)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.tube_weight_product {d : ℕ} (T : Fin d → List (Tube d)) {δ a : ℝ}
    (hδ : 0 < δ) (ha : 0 ≤ a) :
    (∏ j, ENNReal.ofReal (δ^a * ((T j).length : ℝ))) =
      (ENNReal.ofReal δ) ^ ((d : ℝ)*a) * ∏ j, ((T j).length : ℝ≥0∞) := by
  simp only [ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le a), ← ENNReal.ofReal_rpow_of_nonneg hδ.le ha,
    ENNReal.ofReal_natCast]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.rpow_mul_natCast, mul_comm a]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.all_kakeya_exponents_from_endpoint (d : ℕ) (hd : 2 ≤ d)
    (h : kakeyaEstimate d (endpointExponent d) 0) :
    ∀ q : ℝ≥0∞, endpointExponent d ≤ q → kakeyaEstimate d q 0 := by
  intro q hqe
  by_cases hqTop : q = ⊤
  · subst q
    exact provePrintedInfinityEndpoint d hd
  obtain ⟨θ,C,hθ,hC,hb⟩ := h
  let C₁ := max 1 C
  refine ⟨θ,C₁,hθ,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro δ hδ hδ1 T hT
  let F : Space d → ℝ := fun x => ∏ j, tubeSum (T j) δ x
  let B : ℝ≥0∞ := ∏ j, ((T j).length : ℝ≥0∞)
  let D : ℝ≥0∞ := ENNReal.ofReal δ
  let p := q / (d : ℝ≥0∞)
  let p₀ := endpointExponent d / (d : ℝ≥0∞)
  let r := p.toReal
  let s := p₀.toReal
  have hd0 : d ≠ 0 := by omega
  have hd1 : d-1 ≠ 0 := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hp₀0 : p₀ ≠ 0 := by simp [p₀, endpointExponent, ENNReal.div_eq_inv_mul, hd0]
  have hp0 : p ≠ 0 := by
    have hl : p₀ ≤ p := ENNReal.div_le_div_right hqe _
    exact (hp₀0.pos.trans_le hl).ne'
  have hpT : p ≠ ⊤ := by
    simp [p, ENNReal.div_eq_inv_mul, ENNReal.mul_eq_top, hqTop, hd0]
  have hpp : p₀ ≤ p := ENNReal.div_le_div_right hqe _
  have hp₀T : p₀ ≠ ⊤ := (hpp.trans_lt (lt_top_iff_ne_top.mpr hpT)).ne
  have hs : 0 < s := ENNReal.toReal_pos hp₀0 hp₀T
  have hr : 0 < r := ENNReal.toReal_pos hp0 hpT
  have hsr : s ≤ r := ENNReal.toReal_mono hpT hpp
  have hq0 : q ≠ 0 := by
    intro hq
    exact hp0 (by simp [p,hq])
  have hq₀T : endpointExponent d ≠ ⊤ := (hqe.trans_lt (lt_top_iff_ne_top.mpr hqTop)).ne
  have hq₀0 : endpointExponent d ≠ 0 := by
    intro hq
    exact hp₀0 (by simp [p₀,hq])
  have qReal : 0 < q.toReal := ENNReal.toReal_pos hq0 hqTop
  have q₀Real : 0 < (endpointExponent d).toReal := ENNReal.toReal_pos hq₀0 hq₀T
  have hre : r = q.toReal / d := by simp [r,p,ENNReal.toReal_div]
  have hse : s = (endpointExponent d).toReal / d := by simp [s,p₀,ENNReal.toReal_div]
  have hb1 : 0 ≤ s/r := by positivity
  have hb2 : s/r ≤ 1 := (div_le_iff₀ hr).2 (by simpa using hsr)
  have hexp : ((d : ℝ) * ((d : ℝ) / (endpointExponent d).toReal)) * (s/r) =
      (d : ℝ) * ((d : ℝ) / q.toReal) := by
    rw [hre,hse]
    field_simp [hdpos.ne',qReal.ne',q₀Real.ne']
  have hf : Measurable F := Finset.measurable_prod _ (fun j _ => measurable_tubeSum (T j) δ)
  have hFbound (x : Space d) : ‖F x‖ₑ ≤ B := by
    have hfn : 0 ≤ F x := Finset.prod_nonneg (fun j _ => tubeSum_nonneg (T j) δ x)
    rw [← ofReal_norm, Real.norm_of_nonneg hfn, show F x = ∏ j, tubeSum (T j) δ x from rfl,
      ENNReal.ofReal_prod_of_nonneg (fun j _ => tubeSum_nonneg (T j) δ x)]
    exact Finset.prod_le_prod (fun j _ => by
      simpa using ENNReal.ofReal_le_ofReal (tubeSum_le (T j) δ x))
  have h0 :
      eLpNorm' F s volume ≤ ENNReal.ofReal C * (D ^ ((d : ℝ)*((d : ℝ)/(endpointExponent d).toReal))*B) := by
    rw [← eLpNorm_eq_eLpNorm' hp₀0 hp₀T hf.aestronglyMeasurable]
    have hh := hb δ hδ hδ1 T hT
    simp only [neg_zero, Real.rpow_zero, mul_one] at hh
    rw [tube_weight_product T hδ (by positivity)] at hh
    exact hh
  have hC₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C₁ := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_left 1 C)
  have hCC : ENNReal.ofReal C ≤ ENNReal.ofReal C₁ :=
    ENNReal.ofReal_le_ofReal (le_max_right 1 C)
  have hCpow : (ENNReal.ofReal C) ^ (s/r) ≤ ENNReal.ofReal C₁ := by
    calc
      _ ≤ (ENNReal.ofReal C₁) ^ (s/r) := ENNReal.rpow_le_rpow hCC hb1
      _ ≤ (ENNReal.ofReal C₁) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hC₁ hb2
      _ = _ := ENNReal.rpow_one _
  change eLpNorm F p volume ≤ _
  rw [eLpNorm_eq_eLpNorm' hp0 hpT hf.aestronglyMeasurable]
  simp only [neg_zero, Real.rpow_zero, mul_one]
  rw [tube_weight_product T hδ (by positivity)]
  apply (lp_finite_and_bounded F hf hFbound hs hsr).trans
  refine (mul_le_mul' (ENNReal.rpow_le_rpow h0 hb1) le_rfl).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hb1, ENNReal.mul_rpow_of_nonneg _ _ hb1,
    ← ENNReal.rpow_mul, hexp, mul_assoc, mul_assoc,
    ← ENNReal.rpow_add_of_nonneg _ _ hb1 (sub_nonneg.mpr hb2)]
  have he : s/r + (1-s/r) = 1 := by ring
  rw [he, ENNReal.rpow_one]
  exact mul_le_mul' hCpow le_rfl

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedKakeyaEndpointEquivalence : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ((∀ q : ℝ≥0∞, endpointExponent d ≤ q → kakeyaEstimate d q 0) ↔
      kakeyaEstimate d (endpointExponent d) 0)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.provePrintedKakeyaEndpointEquivalence : printedKakeyaEndpointEquivalence := by
  intro d hd
  exact ⟨fun h => h (endpointExponent d) le_rfl, all_kakeya_exponents_from_endpoint d hd⟩




open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
theorem KakeyaRestrictionReadback.tube_resid_general {d : ℕ} (hd : 0 < d) (T : Tube d)
    {δ : ℝ} (hδ : 0 ≤ δ) {x y : Space d} (hx : x ∈ tubeSet T δ) (hy : y ∈ tubeSet T δ) :
    ‖(x-y) - dot (T.frame T.longAxis) (x-y) • T.frame T.longAxis‖ ≤ (d : ℝ)*δ := by
  let w := x-y
  let u := T.frame T.longAxis
  let B := frameBasis T
  let z := w - dot u w • u
  have hCoords (i : Fin d) : |B.repr z i| ≤ δ := by
    have hxcoord : B.repr w i = dot (T.frame i) w := by
      rw [OrthonormalBasis.repr_apply_apply, show B i = T.frame i from basis_frame T i, ← dot_inner]
    have hu : B.repr u = EuclideanSpace.single T.longAxis 1 := by
      rw [show u = B T.longAxis from (basis_frame T T.longAxis).symm, OrthonormalBasis.repr_self]
    change |B.repr (w - dot u w • u) i| ≤ δ
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, hxcoord, hu]
    by_cases hi : i = T.longAxis
    · subst i
      simpa [u, PiLp.single_apply, EuclideanSpace.single] using hδ
    · simpa [EuclideanSpace.single, PiLp.single_apply, hi] using tube_short_diff T hx hy i hi
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  change ‖z‖ ≤ (d : ℝ)*δ
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← B.repr.norm_map z, EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d, δ^2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hCoords i) 2
    _ = (d : ℝ)*δ^2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hnon := mul_nonneg (sq_nonneg δ) (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hd1))
      nlinarith

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
theorem KakeyaRestrictionReadback.different_axis_overlap {d : ℕ} (hd : 0 < d) (a b : Fin d) (hab : a ≠ b)
    (T S : Tube d) (hT : ‖T.frame T.longAxis - unit a‖ < 1/4)
    (hS : ‖S.frame S.longAxis - unit b‖ < 1/4)
    {δ : ℝ} (hδ : 0 < δ) :
    volume (tubeSet T δ ∩ tubeSet S δ) ≤
      ENNReal.ofReal (((4 : ℝ)*d*δ)^d) * volume (Metric.closedBall (0 : Space d) 1) := by
  by_cases hne : (tubeSet T δ ∩ tubeSet S δ).Nonempty
  · obtain ⟨y,hy⟩ := hne
    let u := T.frame T.longAxis
    let v := S.frame S.longAxis
    have hu : ‖u‖ = 1 := (orthonormal_frame T).norm_eq_one _
    have hv : ‖v‖ = 1 := (orthonormal_frame S).norm_eq_one _
    have hunit (i : Fin d) : ‖unit i‖ = 1 := by
      simp [unit, EuclideanSpace.single, PiLp.norm_single]
    have hOrth : inner ℝ (unit a) (unit b) = 0 := by
      simp [unit,EuclideanSpace.inner_single_left,EuclideanSpace.single,
        PiLp.single_apply, hab, Ne.symm hab]
    have hClose : |inner ℝ u v| ≤ 1/2 := by
      have hu' := norm_inner_le_norm (𝕜 := ℝ) (u-unit a) v
      have hv' := norm_inner_le_norm (𝕜 := ℝ) (unit a) (v-unit b)
      rw [hv, mul_one, Real.norm_eq_abs] at hu'
      rw [hunit, one_mul, Real.norm_eq_abs] at hv'
      have he : inner ℝ u v = inner ℝ (u-unit a) v + inner ℝ (unit a) (v-unit b) := by
        rw [inner_sub_left, inner_sub_right, hOrth, sub_zero, sub_add_cancel]
      rw [he]
      exact (abs_add_le _ _).trans (by linarith [hu',hv',hT,hS])
    have hSub : tubeSet T δ ∩ tubeSet S δ ⊆ Metric.closedBall y ((4 : ℝ)*d*δ) := by
      intro x hx
      let w := x-y
      let s := inner ℝ u w
      let t := inner ℝ v w
      have hTnorm : ‖w-s • u‖ ≤ (d : ℝ)*δ := by
        simpa [s, ← dot_inner] using tube_resid_general hd T hδ.le hx.1 hy.1
      have hSnorm : ‖w-t • v‖ ≤ (d : ℝ)*δ := by
        simpa [t, ← dot_inner] using tube_resid_general hd S hδ.le hx.2 hy.2
      have ht : |t| ≤ ‖w‖ := by
        rw [← Real.norm_eq_abs]
        simpa [t,hv] using norm_inner_le_norm (𝕜 := ℝ) v w
      have hs : |inner ℝ u (w-t • v)| ≤ (d : ℝ)*δ := by
        have ha := norm_inner_le_norm (𝕜 := ℝ) u (w-t • v)
        rw [hu,one_mul,Real.norm_eq_abs] at ha
        exact ha.trans hSnorm
      have hsplit : s = inner ℝ u (w-t • v) + t * inner ℝ u v := by
        rw [inner_sub_right, inner_smul_right]
        simp [s]
      have hsBound : |s| ≤ (d : ℝ)*δ + ‖w‖/2 := by
        rw [hsplit]
        apply (abs_add_le _ _).trans
        rw [abs_mul, div_eq_mul_inv, ← one_div]
        exact add_le_add hs (mul_le_mul ht hClose (abs_nonneg _) (norm_nonneg _))
      have hnorm : ‖w‖ ≤ ‖w - s • u‖ + |s| := by
        simpa [norm_smul, Real.norm_eq_abs, hu] using norm_add_le (w - s • u) (s • u)
      apply Metric.mem_closedBall.mpr
      change ‖w‖ ≤ 4 * (d : ℝ) * δ
      linarith
    apply (measure_mono hSub).trans
    have hρ : 0 ≤ (4:ℝ)*d*δ := by positivity
    have hm := Measure.addHaar_closedBall_mul volume y hρ (zero_le_one : (0:ℝ) ≤ 1)
    simpa using hm.le
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
def KakeyaRestrictionReadback.printedTwoLinearEndpoint : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
    ∀ (a b : Fin d), a ≠ b → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T S : List (Tube d),
      (∀ t ∈ T, ‖t.frame t.longAxis - unit a‖ < θ) →
      (∀ s ∈ S, ‖s.frame s.longAxis - unit b‖ < θ) →
      eLpNorm (fun x => tubeSum T δ x * tubeSum S δ x) 1 volume ≤
        ENNReal.ofReal C * ENNReal.ofReal (δ^((d : ℝ)/2) * T.length) *
          ENNReal.ofReal (δ^((d : ℝ)/2) * S.length)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
theorem KakeyaRestrictionReadback.provePrintedTwoLinearEndpoint : printedTwoLinearEndpoint := by
  intro d hd
  have hd0 : 0 < d := by omega
  let V := volume (Metric.closedBall (0 : Space d) 1)
  have hV₀ : 0 < V := Metric.measure_closedBall_pos volume 0 zero_lt_one
  have hV₁ : V ≠ ∞ := measure_closedBall_lt_top.ne
  let C := ((4 : ℝ)*d)^d * V.toReal
  have hC : 0 < C := by
    have := ENNReal.toReal_pos hV₀.ne' hV₁
    dsimp [C]
    positivity
  refine ⟨1/4,C,by norm_num,hC,?_⟩
  intro a b hab δ hδ _ T S ht hs
  have hmeas : AEStronglyMeasurable (fun x => tubeSum T δ x * tubeSum S δ x) volume :=
    ((measurable_tubeSum T δ).mul (measurable_tubeSum S δ)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
  have hPt : (fun x => ‖tubeSum T δ x * tubeSum S δ x‖ₑ) =
      fun x => ENNReal.ofReal (tubeSum T δ x * tubeSum S δ x) := by
    funext x
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (tubeSum_nonneg _ _ _) (tubeSum_nonneg _ _ _))]
  rw [hPt]
  apply (tube_sum_integral_bound T S δ _ (fun t ht' s hs' =>
    different_axis_overlap hd0 a b hab t s (ht t ht') (hs s hs') hδ)).trans
  have hdelta : δ^d = δ^((d : ℝ)/2) * δ^((d : ℝ)/2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hδ]
    congr 1
    ring
  rw [mul_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ ((4 : ℝ)*d)^d),hdelta,
    ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]
  have hCval : ENNReal.ofReal C = ENNReal.ofReal (((4 : ℝ)*d)^d) * V := by
    dsimp [C]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hV₁]
  rw [hCval]
  simp only [ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _),ENNReal.ofReal_natCast]
  change _ * _ * (_ * _ * V) ≤ _
  apply le_of_eq
  ac_rfl




open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
abbrev KakeyaRestrictionReadback.GridCoord {d n : ℕ} (hnd : n ≤ d) (j : Fin n) :=
  {i : Fin d // i.val < n ∧ i ≠ Fin.castLE hnd j}

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
theorem KakeyaRestrictionReadback.gridCoord_count {d n : ℕ} (hnd : n ≤ d) (j : Fin n) :
    Fintype.card (GridCoord hnd j) = n-1 := by
  let e : GridCoord hnd j ≃ {i : Fin n // i ≠ j} :=
    { toFun := fun i => ⟨⟨i.val.val,i.property.1⟩, fun h =>
        i.property.2 (Fin.ext (congrArg (fun x : Fin n => x.val) h))⟩
      invFun := fun i => ⟨Fin.castLE hnd i.val, i.val.isLt, fun h =>
        i.property (Fin.ext (congrArg (fun x : Fin d => x.val) h))⟩
      left_inv := fun i => Subtype.ext (Fin.ext rfl)
      right_inv := fun i => Subtype.ext (Fin.ext rfl) }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl (fun i : Fin n => i = j)]
  simp

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
noncomputable def KakeyaRestrictionReadback.gridCenter {d n m : ℕ} (hnd : n ≤ d) (j : Fin n)
    (k : GridCoord hnd j → Fin m) : Space d :=
  WithLp.toLp 2 fun i =>
    if h : i.val < n ∧ i ≠ Fin.castLE hnd j then
      (((k ⟨i,h⟩).val : ℝ) + 1/2) / m
    else if i = Fin.castLE hnd j then 1/2 else 0

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
noncomputable def KakeyaRestrictionReadback.gridTube {d n m : ℕ} (hnd : n ≤ d) (j : Fin n)
    (k : GridCoord hnd j → Fin m) : Tube d where
  center := gridCenter hnd j k
  frame := unit
  longAxis := Fin.castLE hnd j
  orthonormal := by
    intro i l
    rw [dot_inner]
    simp [unit, EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
noncomputable def KakeyaRestrictionReadback.gridFamily {d n : ℕ} (hnd : n ≤ d) (m : ℕ) (j : Fin n) : List (Tube d) :=
  ((Finset.univ : Finset (GridCoord hnd j → Fin m)).toList).map (gridTube hnd j)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
theorem KakeyaRestrictionReadback.gridFamily_length {d n : ℕ} (hnd : n ≤ d) (m : ℕ) (j : Fin n) :
    (gridFamily hnd m j).length = m^(n-1) := by
  simp [gridFamily, gridCoord_count]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
noncomputable def KakeyaRestrictionReadback.gridRegion {d : ℕ} (n : ℕ) (δ : ℝ) : Set (Space d) :=
  WithLp.ofLp ⁻¹' Set.pi Set.univ (fun i : Fin d =>
    if i.val < n then Set.Ico (0 : ℝ) 1 else Set.Icc (-(δ/2)) (δ/2))

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
theorem KakeyaRestrictionReadback.measurable_gridRegion {d : ℕ} (n : ℕ) (δ : ℝ) :
    MeasurableSet (gridRegion (d := d) n δ) := by
  apply (PiLp.volume_preserving_ofLp (Fin d)).measurable
  apply MeasurableSet.pi Set.countable_univ
  intro i _
  split
  · exact measurableSet_Ico
  · exact measurableSet_Icc

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
theorem KakeyaRestrictionReadback.volume_gridRegion {d n : ℕ} (hnd : n ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    volume (gridRegion (d := d) n δ) = ENNReal.ofReal (δ^(d-n)) := by
  let interval (i : Fin d) :=
    if i.val < n then Set.Ico (0 : ℝ) 1 else Set.Icc (-(δ/2)) (δ/2)
  have hm : MeasurableSet (Set.pi Set.univ interval) := by
    apply MeasurableSet.pi Set.countable_univ
    intro i _
    dsimp [interval]
    split
    · exact measurableSet_Ico
    · exact measurableSet_Icc
  change volume (WithLp.ofLp ⁻¹' Set.pi Set.univ interval) = _
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hm.nullMeasurableSet, volume_pi_pi]
  have hi (i : Fin d) : volume (interval i) =
      if i.val < n then (1 : ℝ≥0∞) else ENNReal.ofReal δ := by
    dsimp [interval]
    by_cases h : i.val < n <;> simp [h, Real.volume_Ico, Real.volume_Icc]
  simp_rw [hi]
  have hcard : (Finset.univ.filter (fun i : Fin d => ¬ i.val < n)).card = d - n := by
    have hsmall : (Finset.univ.filter (fun i : Fin d => i.val < n)).card = n := by
      let e : Fin n ≃ (Finset.univ.filter fun i : Fin d => i.val < n) :=
        { toFun := fun i => ⟨Fin.castLE hnd i, by simp [i.isLt]⟩
          invFun := fun i => ⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩
          left_inv := fun i => Fin.ext rfl
          right_inv := fun i => Subtype.ext (Fin.ext rfl) }
      rw [← Fintype.card_coe]
      simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin d))) (p := fun i => i.val < n)
    rw [hsmall,Finset.card_univ,Fintype.card_fin] at h
    omega
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard,
    ENNReal.ofReal_pow hδ.le]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
theorem KakeyaRestrictionReadback.coordinate_dot {d : ℕ} (i : Fin d) (x : Space d) : dot (unit i) x = x i := by
  rw [dot_inner]
  simp [unit, EuclideanSpace.inner_single_left]

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
theorem KakeyaRestrictionReadback.gridFamily_covers {d n m : ℕ} (hnd : n ≤ d) (hm : 0 < m)
    (j : Fin n) {x : Space d} (hx : x ∈ gridRegion n (1/(m:ℝ))) :
    ∃ T ∈ gridFamily hnd m j, x ∈ tubeSet T (1/(m:ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hX (i : Fin d) : x i ∈
      if i.val < n then Set.Ico (0 : ℝ) 1 else Set.Icc (-(1/(m:ℝ)/2)) (1/(m:ℝ)/2) :=
    hx i (Set.mem_univ _)
  let k (i : GridCoord hnd j) : Fin m :=
    ⟨⌊(m : ℝ)*(x i.val)⌋₊, by
      have hi := hX i.val
      rw [ite_eq_left i.property.1] at hi
      exact (Nat.floor_lt (mul_nonneg hmR.le hi.1)).2 (by
        simpa using mul_lt_mul_of_pos_left hi.2 hmR)⟩
  refine ⟨gridTube hnd j k, List.mem_map.mpr ⟨k, ?_, rfl⟩,?_⟩
  · simp
  intro i
  change |dot (unit i) (x - gridCenter hnd j k)| ≤
    if i = Fin.castLE hnd j then 1/2 else 1/(m:ℝ)/2
  rw [coordinate_dot, PiLp.sub_apply]
  by_cases ha : i = Fin.castLE hnd j
  · have hi : i.val < n := ha ▸ j.isLt
    have hx' := hX i
    rw [ite_eq_left hi] at hx'
    have hc : gridCenter hnd j k i = 1/2 := by simp [gridCenter,ha]
    rw [hc,ite_eq_left ha,abs_le]
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  · rw [ite_eq_right ha]
    by_cases hi : i.val < n
    · obtain ⟨hx₀,hx₁⟩ : 0 ≤ x i ∧ x i < 1 := by simpa [hi] using hX i
      let idx : GridCoord hnd j := ⟨i,hi,ha⟩
      have hc : gridCenter hnd j k i = (((k idx).val : ℝ) + 1/2) / m := by
        simp [gridCenter,hi,ha,idx]
      have hk₀ : ((k idx).val : ℝ) ≤ m * x i := Nat.floor_le (mul_nonneg hmR.le hx₀)
      have hk₁ : m * x i < ((k idx).val : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hc,abs_le]
      constructor
      · apply (le_of_mul_le_mul_left · hmR)
        field_simp [hmR.ne']
        linarith
      · apply (le_of_mul_le_mul_left · hmR)
        field_simp [hmR.ne']
        linarith
    · rw [show gridCenter hnd j k i = 0 by simp [gridCenter,hi,ha], sub_zero, abs_le]
      simpa [hi] using hX i

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
theorem KakeyaRestrictionReadback.grid_sum_lower {d n m : ℕ} (hnd : n ≤ d) (hm : 0 < m)
    (j : Fin n) {x : Space d} (hx : x ∈ gridRegion n (1/(m:ℝ))) :
    1 ≤ tubeSum (gridFamily hnd m j) (1/(m:ℝ)) x := by
  obtain ⟨t,ht,hxt⟩ := gridFamily_covers hnd hm j hx
  unfold tubeSum
  have hone : (1 : ℝ) ∈ (gridFamily hnd m j).map (fun t => indicator t (1/(m:ℝ)) x) :=
    List.mem_map.mpr ⟨t,ht,by simp only [indicator,ite_eq_left hxt]⟩
  apply List.single_le_sum _ 1 hone
  intro a ha
  obtain ⟨T,_,rfl⟩ := List.mem_map.mp ha
  exact nonnegative_indicator _ _ _

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
def KakeyaRestrictionReadback.belowCriticalEstimate (d n : ℕ) (hnd : n ≤ d) (q : ℝ) : Prop :=
  ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : Fin n → List (Tube d),
      (∀ j, ∀ t ∈ T j, ‖t.frame t.longAxis - unit (Fin.castLE hnd j)‖ < θ) →
      eLpNorm (fun x : Space d => ∏ j, tubeSum (T j) δ x)
        (ENNReal.ofReal q / (n : ℝ≥0∞)) volume ≤
        ENNReal.ofReal C * ∏ j, ENNReal.ofReal (δ ^ ((d : ℝ)/q) * ((T j).length : ℝ))

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
def KakeyaRestrictionReadback.printedFailureBelowCritical : Prop :=
  ∀ (d n : ℕ) (hnd : n ≤ d), 2 ≤ n →
    ∀ q : ℝ, 0 < q → q < (n : ℝ) / (n-1 : ℕ) → ¬ belowCriticalEstimate d n hnd q

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace in
set_option maxHeartbeats 1500000 in
theorem KakeyaRestrictionReadback.provePrintedFailureBelowCritical : printedFailureBelowCritical := by
  intro d n hnd hn q hq hsmall hbad
  obtain ⟨θ,C,hθ,hC,hBound⟩ := hbad
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  let γ : ℝ := n * ((n:ℝ)/q - (n-1:ℕ))
  have hγ : 0 < γ := by
    have h := (lt_div_iff₀ hn1).mp hsmall
    have h' : ((n-1 : ℕ) : ℝ) < n/q := by
      apply (lt_div_iff₀ hq).2
      linarith only [h]
    exact mul_pos hn0 (sub_pos.mpr h')
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (C ^ γ⁻¹))
  have hm₁ : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hmR : (0 : ℝ) < m := zero_lt_one.trans hm₁
  have hmNat : 0 < m := by exact_mod_cast hmR
  have hgrowth : C < (m : ℝ)^γ := by
    have hh := Real.rpow_lt_rpow (Real.rpow_nonneg hC.le _) ((le_max_right _ _).trans_lt hm) hγ
    simpa [Real.rpow_inv_rpow hC.le hγ.ne'] using hh
  let δ := 1/(m:ℝ)
  have hδ : 0 < δ := one_div_pos.mpr hmR
  have hδ1 : δ ≤ 1 := (div_le_iff₀ hmR).2 (by simpa using hm₁.le)
  let T := gridFamily hnd m
  have hdir j t (ht : t ∈ T j) : ‖t.frame t.longAxis - unit (Fin.castLE hnd j)‖ < θ := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
    simpa [gridTube] using hθ
  have hU : MeasurableSet (gridRegion (d := d) n δ) := measurable_gridRegion n δ
  let F (x : Space d) := ∏ j, tubeSum (T j) δ x
  let L : Space d → ℝ := (gridRegion (d := d) n δ).indicator (fun _ => 1)
  let p := ENNReal.ofReal q / (n : ℝ≥0∞)
  have hp0 : p ≠ 0 := by
    have hq0 : ENNReal.ofReal q ≠ 0 := by simp [not_le.mpr hq]
    simp [p,ENNReal.div_eq_inv_mul,hq0]
  have hpT : p ≠ ∞ := by
    have hnz : n ≠ 0 := by omega
    simp [p, ENNReal.div_eq_inv_mul, ENNReal.mul_eq_top, hnz]
  have hL : eLpNorm L p volume ≤ eLpNorm F p volume := by
    apply eLpNorm_mono (measurable_const.indicator hU).aestronglyMeasurable
    intro x
    by_cases hx : x ∈ gridRegion (d := d) n δ
    · have hF : 1 ≤ F x := by
        have hh : (∏ _j : Fin n, (1 : ℝ)) ≤ ∏ j, tubeSum (T j) δ x :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => grid_sum_lower hnd hmNat j hx)
        simpa [F] using hh
      simpa [L,hx,Real.norm_of_nonneg (zero_le_one.trans hF)] using hF
    · simp [L,hx]
  have hExp : 1 / p.toReal = (n:ℝ)/q := by
    simp only [p,ENNReal.toReal_div,ENNReal.toReal_ofReal hq.le,ENNReal.toReal_natCast]
    field_simp [hq.ne',hn0.ne']
  have hExp₀ : 0 ≤ (n : ℝ)/q := by positivity
  have hLvol : eLpNorm L p volume = ENNReal.ofReal ((δ^(d-n))^((n:ℝ)/q)) := by
    unfold L
    rw [eLpNorm_indicator_const hU.nullMeasurableSet hp0 hpT, hExp, volume_gridRegion hnd hδ,
      ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ δ^(d-n)) hExp₀]
    simp
  have hFinal := hL.trans (hBound δ hδ hδ1 T hdir)
  rw [hLvol] at hFinal
  have hcard j : ((T j).length : ℝ) = (m : ℝ)^(n-1) := by
    simp [T,gridFamily_length,Nat.cast_pow]
  simp_rw [hcard] at hFinal
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul hC.le] at hFinal
  have hR : (δ^(d-n))^((n:ℝ)/q) ≤ C * (δ ^ ((d : ℝ)/q) * (m:ℝ)^(n-1))^n := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    exact hFinal
  have hδpow : δ = (m:ℝ)^(-1 : ℝ) := by simp [δ,one_div,Real.rpow_neg_one]
  have hlo : (δ^(d-n))^((n:ℝ)/q) = (m:ℝ)^(-(((d-n : ℕ):ℝ) * (n/q))) := by
    rw [← Real.rpow_natCast,hδpow,← Real.rpow_mul hmR.le,← Real.rpow_mul hmR.le]
    congr 1
    ring
  have hhi : (δ^((d:ℝ)/q) * (m:ℝ)^(n-1))^n =
      (m:ℝ)^((-(d:ℝ)/q + (n-1:ℕ))*n) := by
    rw [← Real.rpow_natCast, hδpow, ← Real.rpow_mul hmR.le, ← Real.rpow_natCast,
      ← Real.rpow_add hmR, ← Real.rpow_mul hmR.le]
    congr 1
    ring
  have hexp : -(((d-n : ℕ):ℝ)*(n/q)) = ((-(d:ℝ)/q + (n-1:ℕ))*n) + γ := by
    dsimp [γ]
    rw [Nat.cast_sub hnd]
    ring
  rw [hlo,hhi,hexp,Real.rpow_add hmR] at hR
  have hz : 0 < (m : ℝ)^((-(d:ℝ)/q + (n-1:ℕ))*n) := by positivity
  exact (not_le.mpr hgrowth) ((le_of_mul_le_mul_left (by simpa [mul_comm] using hR) hz))




open KakeyaRestrictionReadback in
open scoped Topology in
noncomputable def KakeyaDomainGeometry.coordIso : Space 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := t • unit 0
  left_inv x := by
    ext i
    fin_cases i
    simp [unit]
  right_inv t := by simp [unit]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
@[simp]
theorem KakeyaDomainGeometry.coordIso_apply (x : Space 1) : coordIso x = x 0 := rfl

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
noncomputable def KakeyaDomainGeometry.center (N : ℕ) (j : Fin (N + 1)) : Space 1 :=
  (2 * Real.pi * (j.val : ℝ)) • unit 0

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
noncomputable def KakeyaDomainGeometry.domain (N : ℕ) : Set (Space 1) :=
  ⋃ j : Fin (N + 1), Metric.closedBall (center N j) (1/8)

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
noncomputable def KakeyaDomainGeometry.scale (N : ℕ) : ℝ := 1 / (4 + 8 * Real.pi * N)

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
noncomputable def KakeyaDomainGeometry.curveReal (N : ℕ) (j : Fin 2) (t : ℝ) : Space 2 :=
  Real.sin t • unit j + (scale N * t) • unit (Fin.rev j)

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
noncomputable def KakeyaDomainGeometry.curve (N : ℕ) (j : Fin 2) (x : Space 1) : Space 2 :=
  Real.sin (x 0) • unit j + (scale N * x 0) • unit (Fin.rev j)

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
noncomputable def KakeyaDomainGeometry.patches (N : ℕ) (j : Fin 2) : Patch 2 :=
  ⟨domain N, curve N j⟩

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.domain_compact (N : ℕ) : IsCompact (domain N) := by
  exact isCompact_iUnion fun _ => isCompact_closedBall _ _

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.domain_nhds (N : ℕ) : domain N ∈ nhds (0 : Space 1) := by
  apply Filter.mem_of_superset (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1/8 by norm_num))
  intro x hx
  refine Set.mem_iUnion.2 ⟨0, Metric.mem_closedBall.2 ?_⟩
  simpa [center] using (Metric.mem_ball.1 hx).le

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.close_center {N : ℕ} {x : Space 1} (hx : x ∈ domain N) :
    ∃ j : Fin (N + 1), |x 0 - 2 * Real.pi * j.val| ≤ 1/8 := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
  have h := Metric.mem_closedBall.1 hj
  rw [← coordIso.isometry.dist_eq x (center N j), Real.dist_eq] at h
  exact ⟨j, by simpa [center, unit, PiLp.single_apply] using h⟩

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.abs_coord_le {N : ℕ} {x : Space 1} (hx : x ∈ domain N) :
    |x 0| ≤ 2 * Real.pi * N + 1/8 := by
  obtain ⟨j, hj⟩ := close_center hx
  have hjN : (j.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hprod := mul_le_mul_of_nonneg_left hjN (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
  have habs := abs_add_le (x 0 - 2 * Real.pi * j.val) (2 * Real.pi * j.val)
  rw [sub_add_cancel, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * j.val)] at habs
  linarith

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.scale_pos (N : ℕ) : 0 < scale N := by
  unfold scale
  positivity

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.scale_le (N : ℕ) : scale N ≤ 1/4 := by
  have h : (0 : ℝ) < 4 + 8 * Real.pi * N := by positivity
  rw [scale, div_le_iff₀ h]
  have hp : (0 : ℝ) ≤ Real.pi * N := by positivity
  linarith

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.scale_abs_coord_le {N : ℕ} {x : Space 1} (hx : x ∈ domain N) :
    |scale N * x 0| ≤ 1/4 := by
  have h : (0 : ℝ) < 4 + 8 * Real.pi * N := by positivity
  rw [abs_mul, abs_of_pos (scale_pos N), scale, one_div_mul_eq_div, div_le_iff₀ h]
  linarith [abs_coord_le hx]

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.half_le_cos {N : ℕ} {x : Space 1} (hx : x ∈ domain N) :
    (1/2 : ℝ) ≤ Real.cos (x 0) := by
  obtain ⟨j, hj⟩ := close_center hx
  have hper := Real.cos_sub_nat_mul_two_pi (x 0) j.val
  rw [show (j.val : ℝ) * (2 * Real.pi) = 2 * Real.pi * j.val by ring] at hper
  rw [← hper]
  have hsq : (x 0 - 2 * Real.pi * j.val)^2 ≤ (1/8 : ℝ)^2 := by
    rw [← sq_abs (x 0 - 2 * Real.pi * j.val)]
    exact pow_le_pow_left₀ (abs_nonneg _) hj 2
  have hcos : 1 - (x 0 - 2 * Real.pi * j.val)^2 / 2 ≤
      Real.cos (x 0 - 2 * Real.pi * j.val) := Real.one_sub_sq_div_two_le_cos
  linarith

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.norm_unit {d : ℕ} (i : Fin d) : ‖unit i‖ = 1 := by
  simp [unit, EuclideanSpace.single, PiLp.norm_single]

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.norm_smul_unit {d : ℕ} (i : Fin d) (t : ℝ) :
    ‖t • unit i‖ = |t| := by rw [norm_smul, norm_unit, mul_one, Real.norm_eq_abs]

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.curveReal_hasDerivAt (N : ℕ) (j : Fin 2) (t : ℝ) :
    HasDerivAt (curveReal N j)
      (Real.cos t • unit j + scale N • unit (Fin.rev j)) t := by
  have hlinear : HasDerivAt (fun s : ℝ => scale N * s) (scale N) t := by
    simpa using (hasDerivAt_id t).const_mul (scale N)
  exact ((Real.hasDerivAt_sin t).smul_const (unit j)).add
    (hlinear.smul_const (unit (Fin.rev j)))

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.curveReal_deriv (N : ℕ) (j : Fin 2) :
    deriv (curveReal N j) = fun t => Real.cos t • unit j + scale N • unit (Fin.rev j) :=
  funext fun t => (curveReal_hasDerivAt N j t).deriv

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.curveReal_deriv₂ (N : ℕ) (j : Fin 2) (t : ℝ) :
    iteratedDeriv 2 (curveReal N j) t = -Real.sin t • unit j := by
  change iteratedDeriv (1 + 1) (curveReal N j) t = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, curveReal_deriv]
  simpa using (((Real.hasDerivAt_cos t).smul_const (unit j)).add
    (hasDerivAt_const t (scale N • unit (Fin.rev j)))).deriv

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.curve_smooth (N : ℕ) (j : Fin 2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (curve N j) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (curveReal N j) := by
    unfold curveReal
    fun_prop
  exact h.comp (coordIso.toContinuousLinearEquiv.contDiff)

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.curve_continuous (N : ℕ) (j : Fin 2) : Continuous (curve N j) :=
  (curve_smooth N j).continuous

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.curve_norm_le {N : ℕ} {x : Space 1} (j : Fin 2) (hx : x ∈ domain N) :
    ‖curve N j x‖ ≤ 5/4 := by
  unfold curve
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_unit, norm_smul_unit]
  linarith [Real.abs_sin_le_one (x 0), scale_abs_coord_le hx]

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.deriv_bound {N : ℕ} {x : Space 1} (j : Fin 2) (hx : x ∈ domain N)
    (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k (curve N j) x‖ ≤ 5/4 := by
  change ‖iteratedFDeriv ℝ k (curveReal N j ∘ coordIso) x‖ ≤ 5/4
  rw [coordIso.norm_iteratedFDeriv_comp_right, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  interval_cases k
  · rw [iteratedDeriv_zero]
    exact curve_norm_le j hx
  · rw [iteratedDeriv_one, curveReal_deriv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_unit, norm_smul_unit, abs_of_pos (scale_pos N)]
    linarith [Real.abs_cos_le_one (coordIso x), scale_le N]
  · rw [curveReal_deriv₂, norm_smul_unit, abs_neg]
    exact (Real.abs_sin_le_one _).trans (by norm_num)

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.curve_summed_c2_bound {N : ℕ} {x : Space 1} (j : Fin 2) (hx : x ∈ domain N) :
    ‖iteratedFDeriv ℝ 0 (curve N j) x‖ + ‖iteratedFDeriv ℝ 1 (curve N j) x‖ +
      ‖iteratedFDeriv ℝ 2 (curve N j) x‖ ≤ 4 := by
  linarith [deriv_bound j hx 0 (by decide), deriv_bound j hx 1 (by decide),
    deriv_bound j hx 2 (by decide)]

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.curve_fderiv_unit (N : ℕ) (j : Fin 2) (x : Space 1) :
    fderiv ℝ (curve N j) x (unit 0) =
      Real.cos (x 0) • unit j + scale N • unit (Fin.rev j) := by
  have h := ((curveReal_hasDerivAt N j (coordIso x)).hasFDerivAt).comp x
    (coordIso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
  change fderiv ℝ (curveReal N j ∘ coordIso) x (unit 0) = _
  rw [h.fderiv]
  simp [ContinuousLinearMap.comp_apply, unit]

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.normalComponents (N : ℕ) (j : Fin 2) (x : Space 1) (i : Fin 2) :
    normal (patches N j) x i =
      if i = 0 then -(fderiv ℝ (curve N j) x (unit 0) 1)
      else fderiv ℝ (curve N j) x (unit 0) 0 := by
  fin_cases i <;>
    norm_num [normal, patches, Matrix.det_fin_two, unit, PiLp.single_apply]

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.uniform_patch_family (N : ℕ) : patchFamily (patches N) 4 (1/8) := by
  refine ⟨?_, ?_⟩
  · intro j
    have hi : Function.Injective (curve N j) := by
      intro x y he
      have eq := congrArg (fun v : Space 2 => v (Fin.rev j)) he
      have aux : scale N * x 0 = scale N * y 0 := by
        fin_cases j <;> norm_num [curve, unit, PiLp.single_apply, Fin.rev] at eq ⊢ <;> exact eq
      have hxy := mul_left_cancel₀ (scale_pos N).ne' aux
      ext i
      fin_cases i
      exact hxy
    exact ⟨domain_compact N, domain_nhds N, ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      (curve_smooth N j).contDiffOn⟩, hi.injOn, fun _ hx k hk =>
        (deriv_bound j hx k hk).trans (by norm_num)⟩
  · intro x hx
    have h0 := half_le_cos (hx 0)
    have h1 := half_le_cos (hx 1)
    have hs := scale_le N
    have hsp := scale_pos N
    have hprod : (1/4 : ℝ) ≤ Real.cos (x 0 0) * Real.cos (x 1 0) := by
      convert mul_le_mul h0 h1 (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith) using 1
      norm_num
    have hs2 : scale N ^ 2 ≤ (1/4 : ℝ) ^ 2 := pow_le_pow_left₀ hsp.le hs 2
    simp only [Matrix.det_fin_two, Matrix.of_apply, normalComponents,
      show (1 : Fin 2) ≠ 0 by decide, ite_false, curve_fderiv_unit]
    simp [unit, show Fin.rev (0 : Fin 2) = 1 by rfl,
      show Fin.rev (1 : Fin 2) = 0 by rfl]
    nlinarith

open KakeyaDomainGeometry in
open KakeyaRestrictionReadback in
open scoped Topology in
theorem KakeyaDomainGeometry.curve_injective (N : ℕ) (j : Fin 2) : Function.Injective (curve N j) := by
  intro x y h
  have hj : Fin.rev j ≠ j := by fin_cases j <;> decide
  have hc := congrArg (fun z : Space 2 => z (Fin.rev j)) h
  change (curve N j x) (Fin.rev j) = (curve N j y) (Fin.rev j) at hc
  simp [curve, unit, hj, (scale_pos N).ne'] at hc
  apply coordIso.injective
  exact hc




open KakeyaRestrictionReadback in
def BCJTAffineNormalization.printedCommonAffineNormalization : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/2 →
    ∀ (A ν : ℝ) (S : Fin d → Patch d), 0 < A → 0 < ν → patchFamily S A ν →
      ∃ C : Fin d → List (Set (Space (d-1))),
        (∀ j, ∀ y ∈ (S j).domain, ∃ W ∈ C j, y ∈ W) ∧
        (∀ U : Fin d → Set (Space (d-1)), (∀ j, U j ∈ C j) →
          ∃ F : AffineEquiv ℝ (Space d) (Space d),
            (∀ j, ∀ y ∈ U j, F ((S j).parametrise y) ∈ Metric.ball (unit j) ρ) ∧
            ∀ x : Fin d → Space (d - 1), (∀ j, x j ∈ U j) →
              ν₀ ≤ (Matrix.of fun row col : Fin d =>
                normal ⟨U col, fun w => F ((S col).parametrise w)⟩ (x col) row).det)

open BCJTAffineNormalization in
open KakeyaRestrictionReadback in
theorem BCJTAffineNormalization.unit_axes_separated : (1 : ℝ) ≤ dist (unit (0 : Fin 2)) (unit 1) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have ho : ((unit (0 : Fin 2) - unit 1 : Space 2) (0 : Fin 2)) = 1 := by
    norm_num [unit, EuclideanSpace.single, PiLp.single_apply, PiLp.sub_apply]
  have hz : ((unit (0 : Fin 2) - unit 1 : Space 2) (1 : Fin 2)) = -1 := by
    norm_num [unit, EuclideanSpace.single, PiLp.single_apply, PiLp.sub_apply]
  rw [ho,hz]
  norm_num

open BCJTAffineNormalization in
open KakeyaRestrictionReadback in
theorem BCJTAffineNormalization.refutePrintedCommonAffineNormalization : ¬ printedCommonAffineNormalization := by
  classical
  intro h
  let S := KakeyaDomainGeometry.patches 0
  obtain ⟨ν₀, _, hCases⟩ := h 2 le_rfl
  obtain ⟨C, hCover, hNormalize⟩ := hCases (1/4) (by norm_num) (by norm_num)
    4 (1/8) S (by norm_num) (by norm_num) (KakeyaDomainGeometry.uniform_patch_family 0)
  have hAt (j : Fin 2) : (0 : Space 1) ∈ (S j).domain :=
    mem_of_mem_nhds (KakeyaDomainGeometry.domain_nhds 0)
  let U (j : Fin 2) := Classical.choose (hCover j 0 (hAt j))
  have hU j : U j ∈ C j ∧ 0 ∈ U j := Classical.choose_spec (hCover j 0 (hAt j))
  obtain ⟨F, hIncl, _⟩ := hNormalize U fun j => (hU j).1
  have hBase (j : Fin 2) : (S j).parametrise 0 = 0 := by
    simp [S, KakeyaDomainGeometry.patches, KakeyaDomainGeometry.curve]
  have hDist (j : Fin 2) : dist (F 0) (unit j) < 1/4 := by
    simpa [hBase] using Metric.mem_ball.mp (hIncl j 0 (hU j).2)
  have hTri := dist_triangle (unit (0 : Fin 2)) (F 0) (unit 1)
  rw [dist_comm (unit (0 : Fin 2)) (F 0)] at hTri
  linarith [unit_axes_separated, hDist 0, hDist 1]




open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
noncomputable def BCJTDomainUniformity.targetBall : Set (Space 2) := Metric.ball 0 (1/8)

open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
theorem BCJTDomainUniformity.ballFinite : volume targetBall ≠ ∞ := measure_ball_lt_top.ne
open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
theorem BCJTDomainUniformity.ballPos : 0 < volume targetBall := Metric.measure_ball_pos volume 0 (by norm_num)
open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
theorem BCJTDomainUniformity.ballInUnit : targetBall ⊆ Metric.ball (0 : Space 2) 1 := by
  intro x hx
  exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans (by norm_num))

open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
theorem BCJTDomainUniformity.lowerCos {x : ℝ} (hx : |x| ≤ 1) : (1/2 : ℝ) ≤ Real.cos x := by
  have hsq : x ^ 2 ≤ 1 := by
    rw [← sq_abs x]
    simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
theorem BCJTDomainUniformity.extension_lower (S : Patch 2)
    (hS : MeasurableSet S.domain)
    (hM : volume S.domain ≠ ∞)
    (hV : ∀ x ∈ S.domain, ‖S.parametrise x‖ ≤ 4)
    (hScont : Continuous S.parametrise)
    {ξ : Space 2} (hξ : ξ ∈ targetBall) :
    (volume S.domain).toReal / 2 ≤ ‖extension S (fun _ => 1) ξ‖ := by
  let μ := volume.restrict S.domain
  have hμ : IsFiniteMeasure μ := ⟨by simpa [μ] using hM.lt_top⟩
  let f (x : Space (2-1)) := phase (dot ξ (S.parametrise x))
  have hc : Continuous f := by
    unfold f phase dot
    fun_prop
  have hI : Integrable f μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono' hc.aestronglyMeasurable
    exact Eventually.of_forall (fun x => by simp [f,phase,Complex.norm_exp_ofReal_mul_I])
  have hB : ∀ᵐ x ∂μ, (1/2 : ℝ) ≤ (f x).re := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have hinner : dot ξ (S.parametrise x) = inner ℝ ξ (S.parametrise x) := by
      simp [dot,PiLp.inner_apply, mul_comm]
    have hphase : |dot ξ (S.parametrise x)| ≤ 1 := by
      rw [hinner, ← Real.norm_eq_abs]
      have hξ' : ‖ξ‖ ≤ 1/8 := (by simpa [targetBall,Metric.mem_ball,dist_zero_right] using hξ :
        ‖ξ‖ < 1/8).le
      calc
        _ ≤ ‖ξ‖ * ‖S.parametrise x‖ := norm_inner_le_norm ξ _
        _ ≤ (1/8 : ℝ) * 4 := mul_le_mul hξ' (hV x hx) (norm_nonneg _) (by norm_num)
        _ ≤ 1 := by norm_num
    simpa [f,phase,Complex.exp_re,Complex.mul_re,Complex.mul_im] using lowerCos hphase
  have hLe := integral_mono_ae (integrable_const (1/2 : ℝ)) hI.re hB
  rw [integral_re hI, integral_const] at hLe
  have hF : extension S (fun _ => 1) ξ = ∫ x, f x ∂μ := by
    simp [extension, f, μ]
  rw [hF]
  refine le_trans ?_ (Complex.re_le_norm _)
  simpa [μ,Measure.real,smul_eq_mul,div_eq_mul_inv,Measure.restrict_apply_univ] using hLe

open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
noncomputable def BCJTDomainUniformity.domainMass (S : Patch 2) : ℝ :=
  (volume S.domain).toReal

open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
theorem BCJTDomainUniformity.ennReal_four_over_two : (4 : ℝ≥0∞) / 2 = 2 := by
  have hTwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  have hFour : (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) := by norm_num
  rw [hFour, hTwo, ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
theorem BCJTDomainUniformity.noDomainUniformRestriction
    (patch : ℕ → Fin 2 → Patch 2) {A ν m : ℝ} (hA : 0 < A) (hν : 0 < ν) (hm : 0 < m)
    (hFam : ∀ N, patchFamily (patch N) A ν)
    (hCont : ∀ N j, Continuous (patch N j).parametrise)
    (hV : ∀ N j x, x ∈ (patch N j).domain → ‖(patch N j).parametrise x‖ ≤ 4)
    (hMass : ∀ N j, domainMass (patch N j) = (N + 1 : ℕ) * m)
    (q : ℝ≥0∞) (hq0 : q / ((2 : ℕ) : ℝ≥0∞) ≠ 0)
    (eps : ℝ) : ¬ restrictionEstimate 2 q eps := by
  intro h
  obtain ⟨C,hC,hBound⟩ := h A ν hA hν
  let pOut := q / ((2 : ℕ) : ℝ≥0∞)
  let b := (volume targetBall).toReal ^ (1 / pOut.toReal)
  have hbpos : 0 < b := Real.rpow_pos_of_pos (ENNReal.toReal_pos ballPos.ne' ballFinite) _
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * C / (m*b))
  let a := ((N + 1 : ℕ) : ℝ) * m
  have ha : 0 < a := by dsimp [a]; positivity
  have hp (j : Fin 2) : IsCompact (patch N j).domain := ((hFam N).1 j).1
  have hmeas (j : Fin 2) : MeasurableSet (patch N j).domain := (hp j).isClosed.measurableSet
  have hfinite (j : Fin 2) : volume (patch N j).domain ≠ ∞ := (hp j).measure_lt_top.ne
  have hinput (j : Fin 2) : MemLp (fun _ : Space 1 => (1 : ℂ)) 2
      (volume.restrict (patch N j).domain) := by
    have : IsFiniteMeasure (volume.restrict (patch N j).domain) := ⟨by simpa using (hfinite j).lt_top⟩
    exact memLp_const _
  let g : Fin 2 → Space 1 → ℂ := fun _ _ => 1
  have hn := hBound (patch N) (hFam N) g hinput 1 le_rfl
  let F : Space 2 → ℂ := fun ξ => ∏ j, extension (patch N j) (g j) ξ
  let low : Space 2 → ℝ := targetBall.indicator (fun _ => (a/2)^2)
  let volUnit : Measure (Space 2) := volume.restrict (Metric.ball 0 1)
  have hlower : eLpNorm low pOut volUnit ≤ eLpNorm F pOut volUnit := by
    have hc : AEStronglyMeasurable low volUnit :=
      (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
    apply eLpNorm_mono hc
    intro ξ
    by_cases hx : ξ ∈ targetBall
    · have hL (j : Fin 2) : a/2 ≤ ‖extension (patch N j) (g j) ξ‖ := by
        have hy := extension_lower (patch N j) (hmeas j) (hfinite j)
          (hV N j) (hCont N j) hx
        change domainMass (patch N j) / 2 ≤ ‖extension (patch N j) (fun _ => 1) ξ‖ at hy
        simpa only [hMass N j, a, g] using hy
      simp only [low, Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg ((a/2))),
        F, Fin.prod_univ_two, norm_mul]
      rw [pow_two]
      exact mul_le_mul (hL 0) (hL 1) (by positivity) (norm_nonneg _)
    · simp [low, hx]
  have hv (j : Fin 2) :
      volume (patch N j).domain = ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_toReal (hfinite j)]
    exact congrArg ENNReal.ofReal (hMass N j)
  have hIn (j : Fin 2) :
      eLpNorm (g j) 2 (volume.restrict (patch N j).domain) = (ENNReal.ofReal a) ^ (1/2 : ℝ) := by
    have hne : volume.restrict (patch N j).domain ≠ 0 := by
      intro hz
      have ht := congrArg (fun μ : Measure (Space 1) => μ Set.univ) hz
      simp [hv j, ENNReal.ofReal_eq_zero, not_le.mpr ha] at ht
    rw [eLpNorm_const _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) hne]
    norm_num [g, hv j, one_div]
  have hSquare : (ENNReal.ofReal a)^(1/2 : ℝ) * (ENNReal.ofReal a)^(1/2 : ℝ) =
      ENNReal.ofReal a := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ))]
    norm_num
  have hUpper : eLpNorm F pOut volUnit ≤ ENNReal.ofReal (C * a) := by
    simpa only [F,volUnit,pOut,Fin.prod_univ_two,hIn,hSquare,Real.one_rpow,
      mul_one, ENNReal.ofReal_mul hC.le] using hn
  have hLowExact : eLpNorm low pOut volUnit =
      ENNReal.ofReal ((a / 2)^2) * (volume targetBall) ^ (1 / pOut.toReal) := by
    have htarget : MeasurableSet targetBall := measurableSet_ball
    have hsize : volUnit targetBall = volume targetBall := by
      dsimp [volUnit]
      rw [Measure.restrict_apply htarget, Set.inter_eq_left.mpr ballInUnit]
    unfold low
    rw [eLpNorm_indicator_const' htarget.nullMeasurableSet (hsize.trans_ne ballPos.ne') hq0,
      hsize, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlower.trans hUpper)
  rw [hLowExact, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (mul_nonneg hC.le ha.le)] at hle
  change (a/2)^2*b ≤ C*a at hle
  have hBig : 4 * C < a * b := by
    have hb : 0 < m*b := mul_pos hm hbpos
    have hh := (div_lt_iff₀ hb).mp hN
    have hh' : (N:ℝ) * (m*b) < (N+1 : ℝ) * (m*b) :=
      mul_lt_mul_of_pos_right (by linarith) hb
    have hEq : (N+1 : ℝ) * (m*b) = a*b := by dsimp [a]; push_cast; ring
    exact hEq ▸ hh.trans hh'
  have hh := mul_lt_mul_of_pos_right hBig ha
  nlinarith only [hh, hle]


open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
open KakeyaDomainGeometry in
theorem BCJTDomainUniformity.disjoint_domain_balls (N : ℕ) :
    Pairwise (fun i j : Fin (N+1) =>
      Disjoint (Metric.closedBall (center N i) (1/8))
        (Metric.closedBall (center N j) (1/8))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hnear := (dist_triangle (center N i) x (center N j)).trans
    (add_le_add (by simpa [dist_comm] using Metric.mem_closedBall.mp hxi)
      (Metric.mem_closedBall.mp hxj))
  rw [← coordIso.isometry.dist_eq, Real.dist_eq] at hnear
  have hc (k : Fin (N+1)) : coordIso (center N k) = 2 * Real.pi * (k.val : ℝ) := by
    simp [center, unit]
  rw [hc i, hc j, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)] at hnear
  have hfar : (1 : ℝ) ≤ |(i.val : ℝ) - j.val| := by
    rcases lt_or_gt_of_ne (fun h : i.val = j.val => hij (Fin.ext h)) with h | h
    · have h' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hπ := mul_le_mul_of_nonneg_left hfar (by positivity : 0 ≤ 2*Real.pi)
  have hSin := Real.sin_le (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
  rw [Real.sin_pi_div_two] at hSin
  linarith

open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
open KakeyaDomainGeometry in
noncomputable def BCJTDomainUniformity.unitDomainVolume : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Space 1) (1/8))

open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
open KakeyaDomainGeometry in
theorem BCJTDomainUniformity.domain_volume (N : ℕ) : volume (domain N) = ↑(N+1) * unitDomainVolume := by
  rw [domain, measure_iUnion (disjoint_domain_balls N) (fun _ => measurableSet_closedBall),
    tsum_fintype]
  simp [Measure.addHaar_closedBall_center, unitDomainVolume, Finset.sum_const, nsmul_eq_mul]

open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
open KakeyaDomainGeometry in
def BCJTDomainUniformity.printedTheorem116 : Prop :=
  ∀ (d : ℕ) (A ν ε : ℝ) (p p' q : ℝ≥0∞),
    2 ≤ d → 0 < A → 0 < ν → 0 < ε → 1 / p + 1 / p' = 1 →
    lowerQ d ≤ q →
    p' ≤ (((d - 1 : ℕ) : ℝ≥0∞) / (d : ℝ≥0∞)) * q →
    ∃ C : ℝ, 0 < C ∧
      ∀ S : Fin d → Patch d, patchFamily S A ν →
      ∀ g : Fin d → Space (d - 1) → ℂ,
        (∀ j, MemLp (g j) p (volume.restrict (S j).domain)) →
      ∀ R : ℝ, 1 ≤ R →
        eLpNorm (fun ξ : Space d => ∏ j, extension (S j) (g j) ξ)
          (q / (d : ℝ≥0∞)) (volume.restrict (Metric.ball 0 R)) ≤
          ENNReal.ofReal (C * R ^ ε) *
            ∏ j, eLpNorm (g j) p (volume.restrict (S j).domain)

open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
open KakeyaDomainGeometry in
theorem BCJTDomainUniformity.refuteRestrictionEstimate2At (q : ℝ≥0∞) (hq : q / ((2 : ℕ) : ℝ≥0∞) ≠ 0)
    (α : ℝ) : ¬ restrictionEstimate 2 q α := by
  have hPos : 0 < unitDomainVolume := Metric.measure_closedBall_pos volume 0 (by norm_num)
  have hFin : unitDomainVolume ≠ ∞ := measure_closedBall_lt_top.ne
  have hMass N (j : Fin 2) :
      domainMass (patches N j) = (N+1 : ℕ) * unitDomainVolume.toReal := by
    change (volume (domain N)).toReal = _
    rw [domain_volume, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hV N (j : Fin 2) (x : Space 1) (hx : x ∈ (patches N j).domain) :
      ‖(patches N j).parametrise x‖ ≤ 4 :=
    (curve_norm_le j hx).trans (by norm_num)
  exact noDomainUniformRestriction patches (by norm_num)
    (by norm_num) (ENNReal.toReal_pos hPos.ne' hFin) uniform_patch_family
    curve_continuous hV hMass q hq α

open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
open KakeyaDomainGeometry in
theorem BCJTDomainUniformity.refuteRestrictionEstimate2 (α : ℝ) : ¬ restrictionEstimate 2 4 α := by
  apply refuteRestrictionEstimate2At _ _ α
  have hh : (4 : ℝ≥0∞) / (↑(2 : ℕ) : ℝ≥0∞) = 2 := by simpa using ennReal_four_over_two
  rw [hh]
  norm_num

open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
open KakeyaDomainGeometry in
theorem BCJTDomainUniformity.refutePrintedTheorem116 : ¬ printedTheorem116 := by
  intro h
  apply refuteRestrictionEstimate2 1
  intro A ν hA hν
  have hTwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  have hInv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [hTwo, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), one_div]
  have hc : (1 : ℝ≥0∞) / 2 + 1 / 2 = 1 := by
    rw [one_div, hInv, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine h 2 A ν 1 2 2 4 le_rfl hA hν zero_lt_one hc ?_ ?_
  · norm_num [lowerQ]
  · norm_num [ENNReal.div_eq_inv_mul]
    rw [← ENNReal.div_eq_inv_mul, ennReal_four_over_two]




open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.norm_phase_one (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp_ofReal_mul_I]

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.fourier_continuous {d : ℕ} {f : Space d → ℂ} (hf : Integrable f volume) :
    Continuous (fourier f) := by
  unfold fourier
  apply continuous_of_dominated (bound := fun x => ‖f x‖)
  · intro ξ
    have hc : Continuous (fun x => phase (dot ξ x)) := by
      unfold phase dot
      fun_prop
    exact hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
  · exact fun ξ => Eventually.of_forall (fun x => by simp [norm_phase_one])
  · exact hf.norm
  · exact Eventually.of_forall (fun x => by
      unfold phase dot
      fun_prop)

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.l1_thick_bound {d : ℕ} {U : Set (Space d)} (hU : MeasurableSet U)
    {f : Space d → ℂ} (hf : MemLp f 2 volume) (hs : ∀ᵐ x ∂volume, f x = 0 ∨ x ∈ U) :
    eLpNorm f 1 volume ≤ eLpNorm f 2 volume * (volume U) ^ (1/2 : ℝ) := by
  have heq : f =ᵐ[volume] U.indicator f := by
    filter_upwards [hs] with x hx
    by_cases hxU : x ∈ U
    · simp [hxU]
    · simp [hxU, hx.resolve_right hxU]
  calc
    _ = eLpNorm f 1 (volume.restrict U) := by
      rw [eLpNorm_congr_ae heq, eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet]
    _ ≤ eLpNorm f 2 (volume.restrict U) * ((volume.restrict U) Set.univ) ^
        (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hf.aestronglyMeasurable.restrict
    _ ≤ _ := by
      have hpow : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1/2 : ℝ) := by norm_num
      rw [hpow, Measure.restrict_apply_univ]
      exact mul_le_mul' (eLpNorm_restrict_le f 2 volume U) le_rfl

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.fourier_eNorm_bound {d : ℕ} {f : Space d → ℂ} (hf : Integrable f volume)
    (ξ : Space d) : ‖fourier f ξ‖ₑ ≤ eLpNorm f 1 volume := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  unfold fourier
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply lintegral_mono
  intro x
  simp [← ofReal_norm, norm_phase_one]

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.proveThickRestrictionAtInfinity : thickRestrictionEstimate 2 ⊤ 1 := by
  intro A ν K hA hν hK
  let U : Set (Space 2) := Metric.closedBall 0 (A+K+1)
  have hMeas : MeasurableSet U := measurableSet_closedBall
  let m := volume U
  have hm0 : 0 < m := Metric.measure_closedBall_pos volume 0 (by positivity)
  have hmTop : m ≠ ∞ := measure_closedBall_lt_top.ne
  let C := m.toReal
  have hC : 0 < C := ENNReal.toReal_pos hm0.ne' hmTop
  refine ⟨C,hC,?_⟩
  intro S hS R hR f hf
  have hsupport j : ∀ᵐ y ∂volume, f j y = 0 ∨ y ∈ U := by
    filter_upwards [(hf j).2] with y hy
    rcases hy with hy | ⟨x,hx,hx'⟩
    · exact Or.inl hy
    · right
      have hax := ((hS.1 j).2.2.2.2 x hx) 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero] at hax
      have hKR : K / R ≤ K := (div_le_iff₀ (zero_lt_one.trans_le hR)).2
        (by simpa using mul_le_mul_of_nonneg_left hR hK.le)
      change dist y 0 ≤ A+K+1
      rw [dist_zero_right]
      calc
        ‖y‖ = ‖(y - (S j).parametrise x) + (S j).parametrise x‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - (S j).parametrise x‖ + ‖(S j).parametrise x‖ := norm_add_le _ _
        _ ≤ A+K+1 := by linarith [hx'.trans hKR]
  have hl1 j : eLpNorm (f j) 1 volume ≤ eLpNorm (f j) 2 volume * m ^ (1/2 : ℝ) :=
    l1_thick_bound hMeas (hf j).1 (hsupport j)
  have hInt j : Integrable (f j) volume := by
    exact memLp_one_iff_integrable.mp ((hl1 j).trans_lt
      (ENNReal.mul_lt_top (hf j).1.eLpNorm_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hmTop)))
  have htop : (⊤ : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) = ⊤ := by simp [ENNReal.div_eq_inv_mul]
  have hpow : (1 : ℝ) - ((2 : ℕ) : ℝ) / 2 = 0 := by norm_num
  rw [htop, hpow, Real.rpow_zero, mul_one]
  let F : Space 2 → ℂ := fun ξ => fourier (f 0) ξ * fourier (f 1) ξ
  have hFc : Continuous F := (fourier_continuous (hInt 0)).mul (fourier_continuous (hInt 1))
  simp only [Fin.prod_univ_two]
  change eLpNorm F ⊤ (volume.restrict (Metric.ball 0 R)) ≤ _
  rw [eLpNorm_exponent_top hFc.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  apply Eventually.of_forall
  intro ξ
  have hm₂ : m ^ (1/2 : ℝ) * m ^ (1/2 : ℝ) = m := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num : 0 ≤ (1/2 : ℝ))]
    norm_num
  calc
    ‖F ξ‖ₑ ≤ (eLpNorm (f 0) 2 volume * m ^ (1/2 : ℝ)) *
        (eLpNorm (f 1) 2 volume * m ^ (1/2 : ℝ)) := by
      rw [show F ξ = fourier (f 0) ξ * fourier (f 1) ξ from rfl, eNorm_mul]
      exact mul_le_mul' ((fourier_eNorm_bound (hInt 0) ξ).trans (hl1 0))
        ((fourier_eNorm_bound (hInt 1) ξ).trans (hl1 1))
    _ = (m ^ (1/2 : ℝ) * m ^ (1/2 : ℝ)) * (eLpNorm (f 0) 2 volume * eLpNorm (f 1) 2 volume) := by
      ac_rfl
    _ = _ := by rw [hm₂, ← ENNReal.ofReal_toReal hmTop]

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.refutePrintedLemma22 : ¬ lemma22 := by
  intro h
  have hn : (⊤ : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) ≠ 0 := by simp [ENNReal.div_eq_inv_mul]
  exact BCJTDomainUniformity.refuteRestrictionEstimate2At ⊤ hn 1
    ((h 2 1 ⊤ le_rfl zero_le_one le_top).mpr proveThickRestrictionAtInfinity)




open KakeyaRestrictionReadback in
open scoped ENNReal in
theorem KakeyaRestrictionReadback.kakeya_increase_loss {d : ℕ} {q : ℝ≥0∞} {ε : ℝ}
    (h : kakeyaEstimate d q 0) (hε : 0 ≤ ε) : kakeyaEstimate d q ε := by
  obtain ⟨θ,C,hθ,hC,hEstimate⟩ := h
  refine ⟨θ,C,hθ,hC,?_⟩
  intro δ hδ hδ₁ T hT
  apply (hEstimate δ hδ hδ₁ T hT).trans
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by linarith)) hC.le

open KakeyaRestrictionReadback in
open scoped ENNReal in
def KakeyaRestrictionReadback.printedRestrictionKakeyaEquivalence : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ((∀ ε : ℝ, 0 < ε → restrictionEstimate d (lowerQ d) ε) ↔
      (∀ ε : ℝ, 0 < ε → kakeyaEstimate d ((d : ℝ≥0∞) / (d-1 : ℕ)) ε))

open KakeyaRestrictionReadback in
open scoped ENNReal in
theorem KakeyaRestrictionReadback.refutePrintedRestrictionKakeyaEquivalence : ¬ printedRestrictionKakeyaEquivalence := by
  intro h
  have hK : ∀ ε : ℝ, 0 < ε → kakeyaEstimate 2 (↑(2 : ℕ) / (2-1 : ℕ)) ε := by
    intro ε hε
    norm_num
    exact kakeya_increase_loss provePrintedPlanarKakeyaEndpoint hε.le
  have hR := (h 2 le_rfl).mpr hK
  apply BCJTDomainUniformity.refuteRestrictionEstimate2 1
  have hq : lowerQ 2 = 4 := by norm_num [lowerQ,two_mul]
  simpa only [hq] using hR 1 zero_lt_one




open KakeyaRestrictionReadback in
open scoped ENNReal in
def KakeyaRestrictionReadback.printedInitialRestriction : Prop :=
  ∀ d : ℕ, 2 ≤ d → restrictionEstimate d (lowerQ d) ((d : ℝ) * ((d : ℝ) - 1) / 2)

open KakeyaRestrictionReadback in
open scoped ENNReal in
theorem KakeyaRestrictionReadback.refutePrintedInitialRestriction : ¬ printedInitialRestriction := by
  intro h
  apply BCJTDomainUniformity.refuteRestrictionEstimate2 1
  have hq : lowerQ 2 = 4 := by norm_num [lowerQ]
  have hval : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  have h2 := h 2 le_rfl
  rw [hq, hval] at h2
  exact h2



open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
abbrev KakeyaSmallFrequencyReadback.V (d : ℕ) := Fin d → ℝ
open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
abbrev KakeyaSmallFrequencyReadback.Phase (d : ℕ) := V (d - 1) → V d → ℝ
open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
abbrev KakeyaSmallFrequencyReadback.Cutoff (d : ℕ) := V (d - 1) × V d → ℝ

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.derivatives {d : ℕ} : List (Fin d) → (V d → ℝ) → V d → ℝ
  | [], f => f
  | j :: js, f => fun x => fderiv ℝ (derivatives js f) x (Pi.single j 1)

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.mixed {d : ℕ} (φ : Phase d)
    (β : List (Fin (d - 1))) (γ : List (Fin d)) (x : V (d - 1)) (ξ : V d) : ℝ :=
  derivatives γ (fun y => derivatives β (fun u => φ u y) x) ξ

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.normal {d : ℕ} (φ : Phase d) (x : V (d - 1)) (ξ : V d) (i : Fin d) : ℝ :=
  (Matrix.of fun row col : Fin d =>
    if h : col.val < d - 1 then mixed φ [⟨col.val, h⟩] [row] x ξ
    else if row = i then 1 else 0).det

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaSmallFrequencyReadback.SmoothCompact {d : ℕ} (ψ : Cutoff d) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaSmallFrequencyReadback.Transversal {d : ℕ} (φ : Fin d → Phase d) (ψ : Fin d → Cutoff d) (ν : ℝ) : Prop :=
  ∀ (x : Fin d → V (d - 1)) (ξ : V d),
    (∀ j, (x j, ξ) ∈ tsupport (ψ j)) →
      ν < (Matrix.of fun row col : Fin d => normal (φ col) (x col) ξ row).det

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaSmallFrequencyReadback.UniformDerivatives {d : ℕ} (φ : Fin d → Phase d)
    (A : List (Fin (d - 1)) → ℝ) : Prop :=
  ∀ (j : Fin d) (β : List (Fin (d - 1))) (γ : List (Fin d)),
      γ.length ≤ 2 → ∀ x ξ, |mixed (φ j) β γ x ξ| ≤ A β

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.oscillator {d : ℕ} (φ : Phase d) (ψ : Cutoff d)
    (freq : ℝ) (g : V (d - 1) → ℂ) (ξ : V d) : ℂ :=
  ∫ x, Complex.exp ((↑(freq * φ x ξ) : ℂ) * Complex.I) * (↑(ψ (x, ξ)) : ℂ) * g x

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaSmallFrequencyReadback.theorem62FixedData : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (ν ε : ℝ) (p p' q : ℝ≥0∞),
    0 < ν → 0 < ε → 1 / p + 1 / p' = 1 →
    2 * (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞) ≤ q →
    p' ≤ ((d - 1 : ℕ) : ℝ≥0∞) / (d : ℝ≥0∞) * q →
    ∀ (φ : Fin d → Phase d) (ψ : Fin d → Cutoff d) (A : List (Fin (d - 1)) → ℝ),
      (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V (d - 1) × V d => φ j z.1 z.2) ∧ SmoothCompact (ψ j)) →
      Transversal φ ψ ν → UniformDerivatives φ A →
      ∃ C : ℝ, 0 < C ∧ ∀ freq : ℝ, 0 < freq →
        ∀ g : Fin d → V (d - 1) → ℂ, (∀ j, MemLp (g j) p volume) →
          eLpNorm (fun ξ : V d => ∏ j, oscillator (φ j) (ψ j) freq (g j) ξ)
            (q / (d : ℝ≥0∞)) volume ≤
          ENNReal.ofReal (C * freq ^ (ε - (d : ℝ) ^ 2 / q.toReal)) *
            ∏ j, eLpNorm (g j) p volume

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaSmallFrequencyReadback.FiniteDependence {d : ℕ} (m : ℕ) (C : (List (Fin (d - 1)) → ℝ) → ℝ) : Prop :=
  ∀ A B, (∀ β, β.length ≤ m → A β = B β) → C A = C B

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaSmallFrequencyReadback.theorem62 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (ν ε : ℝ) (p p' q : ℝ≥0∞),
    0 < ν → 0 < ε → 1 / p + 1 / p' = 1 →
    2 * (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞) ≤ q →
    p' ≤ ((d - 1 : ℕ) : ℝ≥0∞) / (d : ℝ≥0∞) * q →
    ∃ m C, FiniteDependence (d := d) m C ∧ ∀ A, 0 < C A ∧
      ∀ (φ : Fin d → Phase d) (ψ : Fin d → Cutoff d),
        (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V (d - 1) × V d => φ j z.1 z.2)
          ∧ SmoothCompact (ψ j)) →
        Transversal φ ψ ν → UniformDerivatives φ A →
          ∀ freq : ℝ, 0 < freq →
          ∀ g : Fin d → V (d - 1) → ℂ, (∀ j, MemLp (g j) p volume) →
            eLpNorm (fun ξ : V d => ∏ j, oscillator (φ j) (ψ j) freq (g j) ξ)
              (q / (d : ℝ≥0∞)) volume ≤
            ENNReal.ofReal (C A * freq ^ (ε - (d : ℝ) ^ 2 / q.toReal)) *
              ∏ j, eLpNorm (g j) p volume

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.wave (k : ℕ) (t : ℝ) : ℝ :=
  Real.sin (t + (k : ℝ) * (Real.pi / 2))

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.wave_zero (x : ℝ) : wave 0 x = Real.sin x := by simp [wave]

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.wave_one (x : ℝ) : wave 1 x = Real.cos x := by
  simp [wave, Real.sin_add_pi_div_two]

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.wave_deriv (k : ℕ) (x : ℝ) : HasDerivAt (wave k) (wave (k + 1) x) x := by
  have h := ((hasDerivAt_id x).add_const ((k : ℝ) * (Real.pi / 2))).sin
  have he : wave (k + 1) x = Real.cos (x + (k : ℝ) * (Real.pi / 2)) := by
    unfold wave
    rw [Nat.cast_succ, show x + ((k : ℝ) + 1) * (Real.pi / 2) =
      (x + (k : ℝ) * (Real.pi / 2)) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  rw [he]
  change HasDerivAt (fun t : ℝ => Real.sin (t + (k : ℝ) * (Real.pi / 2)))
    (Real.cos (x + (k : ℝ) * (Real.pi / 2))) x
  simpa only [id_eq, mul_one] using h

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.coordinate_wave {d : ℕ} (i j : Fin d) (k : ℕ) (c : ℝ) (u : V d) :
    fderiv ℝ (fun z : V d => c * wave k (z i)) u (Pi.single j 1) =
      if j = i then c * wave (k + 1) (u i) else 0 := by
  let L : V d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hs : HasDerivAt (fun y : ℝ => c * wave k y) (c * wave (k + 1) (u i)) (u i) :=
    (wave_deriv k (u i)).const_mul c
  have h := hs.hasFDerivAt.comp u L.hasFDerivAt
  change HasFDerivAt (fun z : V d => c * wave k (z i)) _ u at h
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, L,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  split <;> simp_all [eq_comm]

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.partial_wave {d : ℕ} (i : Fin d) (ks : List (Fin d)) (k : ℕ) (c : ℝ)
    (u : V d) :
    derivatives ks (fun z : V d => c * wave k (z i)) u =
      if ∀ j ∈ ks, j = i then c * wave (k + ks.length) (u i) else 0 := by
  classical
  induction ks generalizing u with
  | nil => simp [derivatives]
  | cons j ls ih =>
    simp only [derivatives]
    by_cases hls : ∀ j ∈ ls, j = i
    · have he : derivatives ls (fun z : V d => c * wave k (z i)) =
          fun z => c * wave (k + ls.length) (z i) := by
        funext z
        rw [ih z]
        split
        · rfl
        · rename_i hn
          exact (hn hls).elim
      rw [he, coordinate_wave]
      have hCons : (∀ a ∈ j :: ls, a = i) ↔ j = i := by
        constructor
        · intro h
          exact h j (List.mem_cons_self ..)
        · intro hj a ha
          rcases List.mem_cons.mp ha with h | h
          · exact h.trans hj
          · exact hls a h
      split
      · rename_i hj
        split
        · simp [Nat.add_assoc]
        · rename_i ha
          exact (ha (hCons.mpr hj)).elim
      · rename_i hj
        split
        · rename_i ha
          exact (hj (hCons.mp ha)).elim
        · rfl
    · have he : derivatives ls (fun z : V d => c * wave k (z i)) = fun _ => 0 := by
        funext z
        rw [ih z]
        split
        · rename_i hy
          exact (hls hy).elim
        · rfl
      rw [he, fderiv_const_apply]
      have hCons : ¬ (∀ a ∈ j :: ls, a = i) :=
        fun h => hls (fun a ha => h a (List.mem_cons_of_mem _ ha))
      split
      · rename_i hy
        exact (hCons hy).elim
      · rfl

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.φ (j : Fin 2) : Phase 2 :=
  fun x ξ => Real.sin (x 0) * Real.sin (ξ j)

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.φ_smooth (j : Fin 2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V 1 × V 2 => φ j z.1 z.2) := by
  unfold φ
  fun_prop

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.x_partial (j : Fin 2) (β : List (Fin 1)) (x : V 1) (ξ : V 2) :
    derivatives β (fun z => φ j z ξ) x = wave β.length (x 0) * Real.sin (ξ j) := by
  have hEvery : ∀ k ∈ β, k = (0 : Fin 1) := fun k _ => Subsingleton.elim k 0
  have he : (fun z : V 1 => φ j z ξ) = fun z => Real.sin (ξ j) * wave 0 (z 0) := by
    funext z
    rw [φ, wave_zero, mul_comm]
  rw [he, partial_wave]
  split
  · rw [zero_add, mul_comm]
  · rename_i hn
    exact (hn hEvery).elim

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.mixed_formula (j : Fin 2) (β : List (Fin 1)) (γ : List (Fin 2))
    (x : V 1) (ξ : V 2) :
    mixed (φ j) β γ x ξ =
      if ∀ k ∈ γ, k = j then wave β.length (x 0) * wave γ.length (ξ j) else 0 := by
  classical
  unfold mixed
  have he : (fun y : V 2 => derivatives β (fun u => φ j u y) x) =
      fun y => wave β.length (x 0) * wave 0 (y j) := by
    funext y
    rw [x_partial, wave_zero]
  rw [he, partial_wave]
  simp

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.derivatives_bounded : UniformDerivatives φ (fun _ => 1) := by
  intro j β γ _ x ξ
  rw [mixed_formula]
  split
  · rw [abs_mul]
    unfold wave
    simpa only [mul_one] using mul_le_mul
      (Real.abs_sin_le_one (x 0 + (β.length : ℝ) * (Real.pi / 2)))
      (Real.abs_sin_le_one (ξ j + (γ.length : ℝ) * (Real.pi / 2)))
      (abs_nonneg _) zero_le_one
  · simp

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.normal_formula (j r : Fin 2) (x : V 1) (y : V 2) :
    normal (φ j) x y r =
      if j = 0 ∧ r = 1 then Real.cos (x 0) * Real.cos (y 0)
      else if j = 1 ∧ r = 0 then -(Real.cos (x 0) * Real.cos (y 1))
      else 0 := by
  rw [normal, Matrix.det_fin_two]
  fin_cases j <;> fin_cases r <;> norm_num [Matrix.of_apply, mixed_formula, wave_one]

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.cutoffBump : ContDiffBump (0 : V 1 × V 2) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.ψ (_ : Fin 2) : Cutoff 2 := cutoffBump

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.cutoff_smooth (j : Fin 2) : SmoothCompact (ψ j) :=
  ⟨cutoffBump.contDiff, cutoffBump.hasCompactSupport⟩

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.cosine_half {x : ℝ} (h : |x| ≤ 1) : 1 / 2 ≤ Real.cos x := by
  have hSq : x ^ 2 ≤ 1 := by
    calc
      x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = 1 := by norm_num
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := x)]

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.cutoff_transversal : Transversal φ ψ (1 / 32) := by
  intro x ξ hSupp
  have hBounds (j : Fin 2) :
      |x j 0| ≤ (1 : ℝ) ∧ ∀ i : Fin 2, |ξ i| ≤ 1 := by
    have hz := hSupp j
    change (x j, ξ) ∈ tsupport cutoffBump at hz
    rw [cutoffBump.tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hz
    change ‖(x j, ξ)‖ ≤ (1 / 4 : ℝ) at hz
    have hx : ‖x j‖ ≤ ‖(x j, ξ)‖ := le_max_left _ _
    have hy : ‖ξ‖ ≤ ‖(x j, ξ)‖ := le_max_right _ _
    refine ⟨?_, ?_⟩
    · exact (norm_le_pi_norm (x j) 0).trans (hx.trans (hz.trans (by norm_num)))
    · intro i
      exact (norm_le_pi_norm ξ i).trans (hy.trans (hz.trans (by norm_num)))
  rw [Matrix.det_fin_two]
  simp [normal_formula]
  have h0 := mul_le_mul (cosine_half (hBounds 0).1) (cosine_half ((hBounds 0).2 0))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith [cosine_half (hBounds 0).1])
  have h1 := mul_le_mul (cosine_half (hBounds 1).1) (cosine_half ((hBounds 1).2 1))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith [cosine_half (hBounds 1).1])
  have h := mul_le_mul h1 h0 (by norm_num : (0 : ℝ) ≤ 1 / 2 * (1 / 2))
    (by linarith : 0 ≤ Real.cos (x 1 0) * Real.cos (ξ 1))
  norm_num at h
  linarith

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.inputBall : Set (V 1) := Metric.ball 0 (1 / 8)

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.outputBall : Set (V 2) := Metric.ball 0 (1 / 8)

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.input : V 1 → ℂ :=
  inputBall.indicator (fun _ => 1)

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.input_measurable : MeasurableSet inputBall := measurableSet_ball

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.output_measurable : MeasurableSet outputBall := measurableSet_ball

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.input_finite : volume inputBall ≠ ∞ := measure_ball_lt_top.ne

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.output_finite : volume outputBall ≠ ∞ := measure_ball_lt_top.ne

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.input_pos : 0 < volume inputBall := by
  rw [inputBall, Real.volume_pi_ball _ (by norm_num)]
  positivity

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.output_pos : 0 < volume outputBall := by
  rw [outputBall, Real.volume_pi_ball _ (by norm_num)]
  positivity

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.input_L2 : MemLp input 2 volume :=
  memLp_indicator_const 2 input_measurable.nullMeasurableSet 1 (.inr input_finite)

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.cutoff_one (j : Fin 2) {x : V 1} {ξ : V 2}
    (hx : x ∈ inputBall) (hξ : ξ ∈ outputBall) : ψ j (x, ξ) = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  change dist (x, ξ) 0 ≤ (1 / 8 : ℝ)
  rw [dist_zero_right]
  change max ‖x‖ ‖ξ‖ ≤ (1 / 8 : ℝ)
  change dist x 0 < (1 / 8 : ℝ) at hx
  change dist ξ 0 < (1 / 8 : ℝ) at hξ
  rw [dist_zero_right] at hx hξ
  exact max_le hx.le hξ.le

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.amplitude : ℝ := (volume inputBall).toReal / 2

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.amplitude_pos : 0 < amplitude :=
  div_pos (ENNReal.toReal_pos input_pos.ne' input_finite) (by norm_num)

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.phase_bounded (j : Fin 2) (x : V 1) (ξ : V 2) : |φ j x ξ| ≤ 1 := by
  unfold φ
  rw [abs_mul]
  simpa using mul_le_mul (Real.abs_sin_le_one (x 0)) (Real.abs_sin_le_one (ξ j))
    (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.oscillator_lower {freq : ℝ} (hf : 0 < freq) (hf' : freq ≤ 1)
    (j : Fin 2) {ξ : V 2} (hξ : ξ ∈ outputBall) :
    amplitude ≤ ‖oscillator (φ j) (ψ j) freq input ξ‖ := by
  let k : V 1 → ℂ := fun x => Complex.exp ((↑(freq * φ j x ξ) : ℂ) * Complex.I)
  let _ : IsFiniteMeasure (volume.restrict inputBall) :=
    ⟨by simpa using input_finite.lt_top⟩
  have hI : IntegrableOn k inputBall := by
    have hm : Continuous k := by
      unfold k φ
      fun_prop
    apply (integrable_const (μ := volume.restrict inputBall) (1 : ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards with x
    change ‖Complex.exp ((↑(freq * φ j x ξ) : ℂ) * Complex.I)‖ ≤ 1
    rw [Complex.norm_exp_ofReal_mul_I]
  have hEq : oscillator (φ j) (ψ j) freq input ξ = ∫ x in inputBall, k x := by
    unfold oscillator
    rw [← integral_indicator input_measurable]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ inputBall
    · simp [input, hx, cutoff_one j hx hξ, k]
    · simp [input, hx]
  have hP (x : V 1) : 1 / 2 ≤ (k x).re := by
    have hφ : |freq * φ j x ξ| ≤ 1 := by
      rw [abs_mul, abs_of_pos hf]
      exact (mul_le_mul_of_nonneg_left (phase_bounded j x ξ) hf.le).trans (by simpa using hf')
    simpa [k, Complex.exp_re, Complex.mul_re, Complex.mul_im] using cosine_half hφ
  have hInt : (∫ _x in inputBall, (1 / 2 : ℝ)) ≤ ∫ x in inputBall, (k x).re :=
    integral_mono (integrable_const _) hI.re hP
  have hRe : (∫ x in inputBall, (k x).re) = (∫ x in inputBall, k x).re := integral_re hI
  rw [hRe] at hInt
  have hLeft : (∫ _x in inputBall, (1 / 2 : ℝ)) = amplitude := by
    simp [amplitude, integral_const, measureReal_def, smul_eq_mul, div_eq_mul_inv]
  rw [hEq]
  exact (hLeft ▸ hInt).trans (Complex.re_le_norm _)

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.lowerFunction : V 2 → ℝ :=
  outputBall.indicator (fun _ => amplitude ^ 2)

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.lowerNorm : ℝ≥0∞ :=
  eLpNorm lowerFunction 2 volume

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.lowerNorm_pos : 0 < lowerNorm := by
  rw [lowerNorm, lowerFunction, eLpNorm_indicator_const output_measurable.nullMeasurableSet
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]
  rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_pos amplitude_pos)).ne'
    (ENNReal.rpow_pos output_pos output_finite).ne'

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.lowerNorm_finite : lowerNorm ≠ ∞ :=
  (memLp_indicator_const 2 output_measurable.nullMeasurableSet (amplitude ^ 2)
    (.inr output_finite)).eLpNorm_lt_top.ne

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.norm_lower {freq : ℝ} (hf : 0 < freq) (hf' : freq ≤ 1) :
    lowerNorm ≤ eLpNorm (fun ξ : V 2 => ∏ j, oscillator (φ j) (ψ j) freq input ξ) 2 volume := by
  unfold lowerNorm
  apply eLpNorm_mono (measurable_const.indicator output_measurable).aestronglyMeasurable
  intro ξ
  by_cases hξ : ξ ∈ outputBall
  · simp only [Set.indicator_of_mem hξ, Real.norm_of_nonneg (sq_nonneg _),
      Fin.prod_univ_two, norm_mul]
    rw [pow_two]
    exact mul_le_mul (oscillator_lower hf hf' 0 hξ) (oscillator_lower hf hf' 1 hξ)
      amplitude_pos.le (norm_nonneg _)
  · simp [hξ, mul_nonneg (norm_nonneg _) (norm_nonneg _)]

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
theorem KakeyaSmallFrequencyReadback.fixed_data_counterexample : ¬ theorem62FixedData := by
  intro h
  have hTwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  have hFour : (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) := by norm_num
  have hInv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [hTwo, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), one_div]
  have hConj : (1 : ℝ≥0∞) / 2 + 1 / 2 = 1 := by
    rw [one_div, hInv, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hDual : (2 : ℝ≥0∞) ≤ 2⁻¹ * 4 := by
    rw [hInv, hFour, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  obtain ⟨C, hC, hBound⟩ := h 2 (by decide) (1 / 32) 2 2 2 4
    (by norm_num) (by norm_num) hConj (by norm_num) (by simpa using hDual)
    φ ψ (fun _ => 1) (fun j => ⟨φ_smooth j, cutoff_smooth j⟩)
    cutoff_transversal derivatives_bounded
  let gNorm := (eLpNorm input 2 volume).toReal
  have hgNorm : 0 ≤ gNorm := ENNReal.toReal_nonneg
  let c := lowerNorm.toReal
  have hc : 0 < c := ENNReal.toReal_pos lowerNorm_pos.ne' lowerNorm_finite
  let freq := min (1 / 2) (c / (2 * (C * gNorm ^ 2 + 1)))
  have hDen : 0 < 2 * (C * gNorm ^ 2 + 1) := by positivity
  have hf : 0 < freq := lt_min (by norm_num) (div_pos hc hDen)
  have hf' : freq ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hSmall : freq * (2 * (C * gNorm ^ 2 + 1)) ≤ c :=
    (le_div_iff₀ hDen).mp (min_le_right _ _)
  have hEstimate := hBound freq hf (fun _ => input) (fun _ => input_L2)
  have hq2 : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [hFour, hTwo, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hx : (2 : ℝ) - 2 * 2 / 4 = 1 := by norm_num
  have hScale : ENNReal.ofReal (C * freq ^ ((2 : ℝ) - 2 * 2 / 4)) = ENNReal.ofReal (C * freq) := by
    rw [hx, Real.rpow_one]
  have hEstimate' : eLpNorm (fun ξ : V 2 => ∏ j, oscillator (φ j) (ψ j) freq input ξ)
      2 volume ≤ ENNReal.ofReal (C * freq) * eLpNorm input 2 volume ^ (2 : ℕ) := by
    simpa [Fin.prod_univ_two, pow_two, hq2, hScale] using hEstimate
  have hFinal := (norm_lower hf hf').trans hEstimate'
  have hRightFinite :
      ENNReal.ofReal (C * freq) * eLpNorm input 2 volume ^ (2 : ℕ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top input_L2.eLpNorm_lt_top.ne)
  have hVal := ENNReal.toReal_mono hRightFinite hFinal
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC.le hf.le), ENNReal.toReal_pow] at hVal
  change c ≤ (C * freq) * gNorm ^ 2 at hVal
  nlinarith only [hSmall, hVal, hf, hc]

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
theorem KakeyaSmallFrequencyReadback.theorem62_counterexample : ¬ theorem62 := by
  intro h
  apply fixed_data_counterexample
  intro d hd ν ε p p' q hν hε hConj hq hp φ ψ A hSmooth hTrans hDeriv
  obtain ⟨m, C, _, hC⟩ := h d hd ν ε p p' q hν hε hConj hq hp
  exact ⟨C A, (hC A).1, (hC A).2 φ ψ hSmooth hTrans hDeriv⟩

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.euclideanLength {d : ℕ} (v : V d) : ℝ :=
  Real.sqrt (∑ i, v i ^ 2)

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaSmallFrequencyReadback.curvedTube {d : ℕ} (φ : Phase d) (ψ : Cutoff d) (δ : ℝ)
    (a ω : V (d - 1)) : Set (V d) :=
  {ξ | euclideanLength (fun k => mixed φ [k] [] a ξ - ω k) ≤ δ ∧ (a, ξ) ∈ tsupport ψ}

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.tubeIndicator {d : ℕ} (φ : Phase d) (ψ : Cutoff d) (δ : ℝ)
    (pair : V (d - 1) × V (d - 1)) : V d → ℝ :=
  (curvedTube φ ψ δ pair.1 pair.2).indicator (fun _ => 1)

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
def KakeyaSmallFrequencyReadback.theorem65 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (ν ε : ℝ) (q : ℝ≥0∞), 0 < ν → 0 < ε →
    (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞) ≤ q →
    ∃ m C, FiniteDependence (d := d) m C ∧ ∀ A, 0 < C A ∧
      ∀ (φ : Fin d → Phase d) (ψ : Fin d → Cutoff d),
        (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V (d - 1) × V d => φ j z.1 z.2)
          ∧ SmoothCompact (ψ j)) →
        Transversal φ ψ ν → UniformDerivatives φ A →
          ∀ δ : ℝ, 0 < δ → ∀ Ts : Fin d → List (V (d - 1) × V (d - 1)),
            eLpNorm (fun ξ : V d => ∏ j, ((Ts j).map (fun pair =>
                tubeIndicator (φ j) (ψ j) δ pair ξ)).sum) (q / (d : ℝ≥0∞)) volume ≤
              ENNReal.ofReal (C A * δ ^ ((d : ℝ) ^ 2 / q.toReal - ε)) *
                ∏ j, ((Ts j).length : ℝ≥0∞)

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.output_fits_tube {δ : ℝ} (hδ : 1 ≤ δ) (j : Fin 2) {ξ : V 2}
    (hξ : ξ ∈ outputBall) : ξ ∈ curvedTube (φ j) (ψ j) δ 0 0 := by
  have hx : (0 : V 1) ∈ inputBall := Metric.mem_ball_self (by norm_num)
  constructor
  · have hn : mixed (φ j) [(0 : Fin 1)] [] (0 : V 1) ξ = Real.sin (ξ j) := by
      rw [mixed_formula]
      simp [wave_one, wave_zero]
    change Real.sqrt (∑ i : Fin 1, (mixed (φ j) [i] [] (0 : V 1) ξ - (0 : V 1) i) ^ 2) ≤ δ
    rw [Fin.sum_univ_one]
    simpa [hn, Real.sqrt_sq_eq_abs] using (Real.abs_sin_le_one (ξ j)).trans hδ
  · apply subset_closure
    change ψ j ((0 : V 1), ξ) ≠ 0
    rw [cutoff_one j hx hξ]
    norm_num

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def KakeyaSmallFrequencyReadback.tubeProduct (δ : ℝ) (ξ : V 2) : ℝ :=
  ∏ j : Fin 2, tubeIndicator (φ j) (ψ j) δ (0, 0) ξ

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
lemma KakeyaSmallFrequencyReadback.tube_norm_lower {δ : ℝ} (hδ : 1 ≤ δ) :
    volume outputBall ≤ eLpNorm (tubeProduct δ) 1 volume := by
  have h := eLpNorm_indicator_const (c := (1 : ℝ)) (μ := volume) output_measurable.nullMeasurableSet
    one_ne_zero ENNReal.one_ne_top
  have hE : eLpNorm (outputBall.indicator (fun _ : V 2 => (1 : ℝ))) 1 volume =
      volume outputBall := by simpa using h
  rw [← hE]
  apply eLpNorm_mono (measurable_const.indicator output_measurable).aestronglyMeasurable
  intro ξ
  by_cases hξ : ξ ∈ outputBall
  · have h₀ := output_fits_tube hδ 0 hξ
    have h₁ := output_fits_tube hδ 1 hξ
    simp [hξ, tubeProduct, Fin.prod_univ_two, tubeIndicator, h₀, h₁]
  · simp [hξ]

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
theorem KakeyaSmallFrequencyReadback.theorem65_counterexample : ¬ theorem65 := by
  intro h
  obtain ⟨m, C, _, hC⟩ := h 2 (by decide) (1 / 32) 3 2 (by norm_num) (by norm_num) (by norm_num)
  let A : List (Fin 1) → ℝ := fun _ => 1
  obtain ⟨hPos, hBounds⟩ := hC A
  let c := (volume outputBall).toReal
  have hc : 0 < c := ENNReal.toReal_pos output_pos.ne' output_finite
  let δ := 1 + C A / c
  have hδ : 1 ≤ δ := le_add_of_nonneg_right (div_nonneg hPos.le hc.le)
  have hp : 0 < δ := zero_lt_one.trans_le hδ
  have hBound := hBounds φ ψ (fun j => ⟨φ_smooth j, cutoff_smooth j⟩)
    cutoff_transversal derivatives_bounded δ hp (fun _ => [(0, 0)])
  have hQ : (2 : ℝ≥0∞) / 2 = 1 := ENNReal.div_self (by norm_num) (by simp)
  have hExp : (2 : ℝ) ^ 2 * (2 : ℝ)⁻¹ - 3 = -1 := by norm_num
  have hBound' : eLpNorm (tubeProduct δ) 1 volume ≤ ENNReal.ofReal (C A / δ) := by
    change eLpNorm (fun ξ : V 2 => ∏ j : Fin 2, tubeIndicator (φ j) (ψ j) δ (0, 0) ξ)
      1 volume ≤ _
    simpa [hQ, hExp, Real.rpow_neg_one, div_eq_mul_inv, Fin.prod_univ_two] using hBound
  have hLe := (tube_norm_lower hδ).trans hBound'
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe
  rw [ENNReal.toReal_ofReal (div_nonneg hPos.le hp.le)] at hReal
  change c ≤ C A / δ at hReal
  have hContra := (le_div_iff₀ hp).mp hReal
  have hEq : c * δ = c + C A := by
    dsimp [δ]
    field_simp [hc.ne']
  rw [hEq] at hContra
  linarith




open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
noncomputable def KakeyaSmallFrequencyReadback.radialHeight (z : V 1 × V 2) : ℝ :=
  (1/8 : ℝ)^2 - (z.1 0)^2 - (z.2 0)^2 - (z.2 1)^2

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
noncomputable def KakeyaSmallFrequencyReadback.radialCutoff (_ : Fin 2) : Cutoff 2 :=
  expNegInvGlue ∘ radialHeight

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
lemma KakeyaSmallFrequencyReadback.radialHeight_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) radialHeight := by
  unfold radialHeight
  fun_prop

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
lemma KakeyaSmallFrequencyReadback.radialHeight_nonnegative {j : Fin 2} {z : V 1 × V 2}
    (hz : z ∈ tsupport (radialCutoff j)) : 0 ≤ radialHeight z := by
  refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const radialHeight_smooth.continuous) hz
  change 0 ≤ radialHeight z
  apply le_of_lt
  exact lt_of_not_ge (fun h => hz (expNegInvGlue.zero_of_nonpos h))

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
lemma KakeyaSmallFrequencyReadback.radial_into_bump (j : Fin 2) :
    tsupport (radialCutoff j) ⊆ tsupport (ψ j) := by
  intro z hz
  have h := radialHeight_nonnegative hz
  unfold radialHeight at h
  have hx : |z.1 0| ≤ (1/4 : ℝ) := by
    by_contra! hn
    have hh := sq_abs (z.1 0)
    nlinarith [sq_nonneg (z.2 0), sq_nonneg (z.2 1), mul_pos
      (sub_pos.mpr hn) (show 0 < |z.1 0| + (1/4 : ℝ) by positivity)]
  have hy0 : |z.2 0| ≤ (1/4 : ℝ) := by
    by_contra! hn
    have hh := sq_abs (z.2 0)
    nlinarith [sq_nonneg (z.1 0), sq_nonneg (z.2 1), mul_pos
      (sub_pos.mpr hn) (show 0 < |z.2 0| + (1/4 : ℝ) by positivity)]
  have hy1 : |z.2 1| ≤ (1/4 : ℝ) := by
    by_contra! hn
    have hh := sq_abs (z.2 1)
    nlinarith [sq_nonneg (z.1 0), sq_nonneg (z.2 0), mul_pos
      (sub_pos.mpr hn) (show 0 < |z.2 1| + (1/4 : ℝ) by positivity)]
  change z ∈ tsupport cutoffBump
  rw [cutoffBump.tsupport_eq, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  change ‖z.1‖ ≤ (1/4 : ℝ) ∧ ‖z.2‖ ≤ (1/4 : ℝ)
  refine ⟨(pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_,
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_⟩
  · change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim i 0
    simpa [hi, Real.norm_eq_abs] using hx
  · fin_cases i
    · simpa [Real.norm_eq_abs] using hy0
    · simpa [Real.norm_eq_abs] using hy1

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
lemma KakeyaSmallFrequencyReadback.radial_smooth_compact (j : Fin 2) : SmoothCompact (radialCutoff j) := by
  refine ⟨expNegInvGlue.contDiff.comp radialHeight_smooth, ?_⟩
  exact (cutoff_smooth j).2.of_isClosed_subset isClosed_closure (radial_into_bump j)

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
lemma KakeyaSmallFrequencyReadback.radial_transversal : Transversal φ radialCutoff (1 / 32) := by
  intro x ξ h
  exact cutoff_transversal x ξ (fun j => radial_into_bump j (h j))

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
noncomputable def KakeyaSmallFrequencyReadback.radialTip : V 1 := fun _ => 1/8

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
lemma KakeyaSmallFrequencyReadback.radial_contains_tip (j : Fin 2) : (radialTip, (0 : V 2)) ∈ tsupport (radialCutoff j) := by
  let F : ℝ → V 1 × V 2 := fun t => (t • radialTip, 0)
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hOne : (1 : ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, le_rfl⟩
  have hZero : F 1 = (radialTip, 0) := by simp [F]
  apply hZero ▸ closure_minimal ?_ isClosed_closure
    (image_closure_subset_closure_image hF (mem_image_of_mem F hOne))
  rintro _ ⟨t, ht, rfl⟩
  have ht' : 0 < t ∧ t < 1 := ht
  apply subset_closure
  change expNegInvGlue (radialHeight (F t)) ≠ 0
  apply (expNegInvGlue.pos_of_pos ?_).ne'
  simp [radialHeight, F, radialTip]
  nlinarith [mul_pos (sub_pos.mpr ht'.2) (show 0 < 1+t by linarith)]

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
lemma KakeyaSmallFrequencyReadback.radial_tip_slice (j : Fin 2) {ξ : V 2}
    (h : (radialTip, ξ) ∈ tsupport (radialCutoff j)) : ξ = 0 := by
  have hs := radialHeight_nonnegative h
  simp [radialHeight, radialTip] at hs
  have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 1)]
  have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0)]
  funext i
  fin_cases i <;> assumption

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
lemma KakeyaSmallFrequencyReadback.radial_tube_singleton (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    curvedTube (φ j) (radialCutoff j) δ radialTip 0 = {(0 : V 2)} := by
  ext ξ
  constructor
  · intro h
    exact radial_tip_slice j h.2
  · intro h
    have hξ : ξ = 0 := h
    subst ξ
    refine ⟨?_, radial_contains_tip j⟩
    have hD (i : Fin 1) : mixed (φ j) [i] [] radialTip 0 = 0 := by
      rw [mixed_formula]
      simp [wave_zero]
    simp [euclideanLength, hD, hδ.le]

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
def KakeyaSmallFrequencyReadback.positiveNeighbourhood {d : ℕ} (s : Set (V d)) (r : ℝ) : Set (V d) :=
  ⋃ y ∈ s, Metric.ball y r

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
def KakeyaSmallFrequencyReadback.printedCurvedTubeNeighbourhood : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (ν : ℝ), 0 < ν →
  ∀ (A : List (Fin (d-1)) → ℝ), ∃ c C δ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ₀ ∧
    ∀ (ph : Fin d → Phase d) (ps : Fin d → Cutoff d),
      (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V (d - 1) × V d => ph j z.1 z.2)
        ∧ SmoothCompact (ps j)) → Transversal ph ps ν →
      (∀ j β γ, β.length ≤ 1 → γ.length ≤ 2 → ∀ x ξ, |mixed (ph j) β γ x ξ| ≤ A β) →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ j a ω,
        (curvedTube (ph j) (ps j) δ a ω).Nonempty →
        ∃ (γ : ℝ → V d) (I : Set ℝ), I.Nonempty ∧
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ I ∧
          positiveNeighbourhood (γ '' I) (c*δ) ⊆ curvedTube (ph j) (ps j) δ a ω ∧
          curvedTube (ph j) (ps j) δ a ω ⊆ positiveNeighbourhood (γ '' I) (C*δ)

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
theorem KakeyaSmallFrequencyReadback.refutePrintedCurvedTubeNeighbourhood : ¬ printedCurvedTubeNeighbourhood := by
  intro h
  obtain ⟨c, C, δ₀, hc, hC, hδ, h⟩ := h 2 (by norm_num) (1/32) (by norm_num) (fun _ => 1)
  have hS := radial_tube_singleton 0 hδ
  have hN : (curvedTube (φ 0) (radialCutoff 0) δ₀ radialTip 0).Nonempty := by
    rw [hS]
    exact singleton_nonempty _
  obtain ⟨γ, I, hI, _, hLower, _⟩ := h φ radialCutoff
    (fun j => ⟨φ_smooth j, radial_smooth_compact j⟩) radial_transversal
    (fun j β γ _ => derivatives_bounded j β γ) δ₀ hδ le_rfl 0 radialTip 0 hN
  obtain ⟨y, hy⟩ := hI
  have hB : Metric.ball (γ y) (c*δ₀) ⊆ ({(0 : V 2)} : Set (V 2)) := by
    rw [← hS]
    apply subset_trans ?_ hLower
    exact subset_iUnion_of_subset (γ y) (subset_iUnion_of_subset (mem_image_of_mem γ hy) subset_rfl)
  have hInterior := interior_mono hB
  rw [Metric.isOpen_ball.interior_eq, interior_singleton] at hInterior
  exact hInterior (Metric.mem_ball_self (mul_pos hc hδ))




open KakeyaSmallFrequencyReadback in
open scoped BigOperators in
noncomputable def KakeyaSmallFrequencyReadback.linearPhase {d : ℕ} (Γ : V d → V (d-1)) : Phase d :=
  fun x ξ => ∑ i, x i * Γ ξ i

open KakeyaSmallFrequencyReadback in
open scoped BigOperators in
theorem KakeyaSmallFrequencyReadback.linearPhase_partial {d : ℕ} (Γ : V d → V (d-1))
    (a : V (d-1)) (ξ : V d) (k : Fin (d-1)) :
    mixed (linearPhase Γ) [k] [] a ξ = Γ ξ k := by
  classical
  let L : V (d-1) →L[ℝ] ℝ := ∑ i, (Γ ξ i) • ContinuousLinearMap.proj i
  have h : (fun x => linearPhase Γ x ξ) = L := by
    funext x
    simp only [linearPhase,L,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  change fderiv ℝ (fun x => linearPhase Γ x ξ) a (Pi.single k 1) = _
  rw [h, L.fderiv]
  simp [L, Pi.single_apply, eq_comm]

open KakeyaSmallFrequencyReadback in
open scoped BigOperators in
def KakeyaSmallFrequencyReadback.cutoffSlice {d : ℕ} (ps : Cutoff d) (a : V (d-1)) : Set (V d) :=
  {ξ | (a,ξ) ∈ tsupport ps}

open KakeyaSmallFrequencyReadback in
open scoped BigOperators in
def KakeyaSmallFrequencyReadback.restrictedFibre {d : ℕ} (Γ : V d → V (d-1))
    (ps : Cutoff d) (a ω : V (d-1)) : Set (V d) :=
  {ξ ∈ cutoffSlice ps a | Γ ξ = ω}

open KakeyaSmallFrequencyReadback in
open scoped BigOperators in
def KakeyaSmallFrequencyReadback.printedCutoffFibreIdentity : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∀ (Γ : V d → V (d-1)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ →
      (∀ ξ, Function.Surjective (fderiv ℝ Γ ξ)) →
      ∀ (ps : Cutoff d), SmoothCompact ps →
        ∀ (δ : ℝ), 0 < δ → ∀ a ω,
           curvedTube (linearPhase Γ) ps δ a ω =
             ⋃ z ∈ {z | euclideanLength (z-ω) ≤ δ}, restrictedFibre Γ ps a z

open KakeyaSmallFrequencyReadback in
open scoped BigOperators in
theorem KakeyaSmallFrequencyReadback.provePrintedCutoffFibreIdentity : printedCutoffFibreIdentity := by
  intro d hd Γ hΓ hs ps hps δ hδ a ω
  ext ξ
  change (euclideanLength (fun k => mixed (linearPhase Γ) [k] [] a ξ - ω k) ≤ δ ∧
    (a,ξ) ∈ tsupport ps) ↔ _
  simp only [linearPhase_partial, Set.mem_iUnion, Set.mem_setOf_eq, restrictedFibre,
    cutoffSlice, and_assoc]
  constructor
  · rintro ⟨hξ,hSupp⟩
    exact ⟨Γ ξ,hξ,hSupp,rfl⟩
  · rintro ⟨z,hz,hSupp,rfl⟩
    exact ⟨hz,hSupp⟩



open KakeyaGaussianReadback in
open MeasureTheory Matrix in
open scoped ENNReal BigOperators Matrix MatrixOrder in
noncomputable def KakeyaGaussianReadback.standardGaussian {d : ℕ} (x : Vec d) : ℝ :=
  Real.exp (-Real.pi * ∑ i, x i ^ 2)

open KakeyaGaussianReadback in
open MeasureTheory Matrix in
open scoped ENNReal BigOperators Matrix MatrixOrder in
lemma KakeyaGaussianReadback.standardGaussian_integral (d : ℕ) :
    (∫⁻ x : Vec d, ENNReal.ofReal (standardGaussian x)) = 1 := by
  let g := fun x : ℝ => Real.exp (-Real.pi * x ^ 2)
  have hg : Integrable g := integrable_exp_neg_mul_sq Real.pi_pos
  have he : standardGaussian (d := d) = fun x => ∏ i, g (x i) := by
    funext x
    simp only [g, standardGaussian, ← Real.exp_sum, Finset.mul_sum]
  have hI : Integrable (standardGaussian (d := d)) := by
    rw [he]
    exact Integrable.fintype_prod (fun _ => hg)
  have gInt : (∫ x : ℝ, g x) = 1 := by
    change (∫ x : ℝ, Real.exp (-Real.pi * x ^ 2)) = 1
    rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)), he,
      integral_fintype_prod_volume_eq_prod]
  simp [gInt]


open KakeyaGaussianReadback in
open MeasureTheory Matrix in
open scoped ENNReal BigOperators Matrix MatrixOrder in
theorem KakeyaGaussianReadback.gaussian_determinant {d : ℕ} (A : SqMat d) (hA : A.PosDef) :
    (∫⁻ x : Vec d, ENNReal.ofReal (Real.exp (-Real.pi * quad A x))) =
      ENNReal.ofReal (Real.sqrt (1 / A.det)) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  have hd : A.det = B.det ^ 2 := by
    rw [hB, Matrix.star_eq_conjTranspose, Matrix.det_mul, Matrix.det_conjTranspose]
    simp [pow_two]
  have hb : B.det ≠ 0 := by
    intro h
    have hh := hA.det_pos
    rw [hd, h] at hh
    norm_num at hh
  have hQuad (x : Vec d) : quad A x = ∑ i, (B *ᵥ x) i ^ 2 := by
    rw [quad, hB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    simp [dotProduct, pow_two]
  have hF : Measurable (fun y : Vec d => ENNReal.ofReal (standardGaussian y)) := by
    unfold standardGaussian
    fun_prop
  have hMap : Measurable (Matrix.toLin' B : Vec d → Vec d) :=
    (Matrix.toLin' B).continuous_of_finiteDimensional.measurable
  calc
    (∫⁻ x : Vec d, ENNReal.ofReal (Real.exp (-Real.pi * quad A x))) =
        ∫⁻ x : Vec d, ENNReal.ofReal (standardGaussian (Matrix.toLin' B x)) := by
      apply lintegral_congr
      intro x
      rw [standardGaussian, Matrix.toLin'_apply, hQuad]
    _ = ∫⁻ y : Vec d, ENNReal.ofReal (standardGaussian y) ∂(volume.map (Matrix.toLin' B)) :=
      (lintegral_map hF hMap).symm
    _ = ENNReal.ofReal (Real.sqrt (1 / A.det)) := by
      rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hb, lintegral_smul_measure,
        standardGaussian_integral, smul_eq_mul, mul_one, hd, Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_sq_eq_abs, one_div, abs_inv]

open KakeyaGaussianReadback in
open MeasureTheory Matrix in
open scoped ENNReal BigOperators Matrix MatrixOrder in
lemma KakeyaGaussianReadback.weighted_quad {d n : ℕ} (A : Fin n → SqMat d) (p : Fin n → ℝ) (x : Vec d) :
    quad (weighted A p) x = ∑ j, p j * quad (A j) x := by
  simp [weighted, quad, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]


open KakeyaGaussianReadback in
open MeasureTheory Matrix in
open scoped ENNReal BigOperators Matrix MatrixOrder in
theorem KakeyaGaussianReadback.fixed_initial {d n : ℕ} (A : Fin n → SqMat d) (μ : Fin n → Measure (Vec d))
    (p : Fin n → ℝ) (h : FixedAssumptions A μ p) :
      QFixed A μ p 0 = ENNReal.ofReal
        (Real.sqrt (1 / (weighted A p).det) * ∏ j, (μ j Set.univ).toReal ^ p j) := by
  have hW : (weighted A p).PosDef := by
    apply (Matrix.posSemidef_sum Finset.univ (fun j _ =>
      ((h.1 j).1.smul (h.1 j).2.2.2.le))).posDef_iff_det_ne_zero.mpr
    exact h.2.1
  let m := ∏ j, (μ j Set.univ).toReal ^ p j
  have hm : 0 ≤ m := Finset.prod_nonneg (fun _ _ =>
    Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have he (x : Vec d) :
      (∏ j, fixedGaussian (A j) (μ j) 0 x ^ p j) =
        Real.exp (-Real.pi * quad (weighted A p) x) * m := by
    have hpoint (j : Fin n) : fixedGaussian (A j) (μ j) 0 x =
        Real.exp (-Real.pi * quad (A j) x) * (μ j Set.univ).toReal := by
      simp [fixedGaussian, gaussian, integral_const, measureReal_def, smul_eq_mul, mul_comm]
    simp_rw [hpoint, Real.mul_rpow (Real.exp_nonneg _) ENNReal.toReal_nonneg,
      ← Real.exp_mul, Finset.prod_mul_distrib, ← Real.exp_sum]
    dsimp [m]
    rw [weighted_quad]
    congr 2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hF : Measurable (fun x : Vec d => ENNReal.ofReal (Real.exp (-Real.pi * quad (weighted A p) x))) := by
    unfold quad dotProduct Matrix.mulVec
    fun_prop
  unfold QFixed
  simp_rw [he, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_mul_const _ hF, gaussian_determinant _ hW, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

open KakeyaGaussianReadback in
open MeasureTheory Matrix in
open scoped ENNReal BigOperators Matrix MatrixOrder in
theorem KakeyaGaussianReadback.corollary32_of_proposition31 (h : proposition31) : corollary32 := by
  intro d n hd hn A μ p hData
  refine ⟨?_, fixed_initial A μ p hData⟩
  exact h d n hd hn A μ p hData (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) by simp)
    (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num) zero_le_one




open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
def KakeyaVariableBootstrap.phaseData (d : ℕ) (φ : Fin d → Phase d) (ψ : Fin d → Cutoff d)
    (ν : ℝ) (A : List (Fin (d - 1)) → ℝ) : Prop :=
  (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun z : V (d - 1) × V d => φ j z.1 z.2) ∧ SmoothCompact (ψ j)) ∧
    Transversal φ ψ ν ∧ UniformDerivatives φ A

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
abbrev KakeyaVariableBootstrap.TubeParameter (d : ℕ) := V (d - 1) × V (d - 1)

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
noncomputable def KakeyaVariableBootstrap.tubeFamilySum {d : ℕ} (φ : Phase d) (ψ : Cutoff d) (δ : ℝ)
    (T : List (TubeParameter d)) (ξ : V d) : ℝ :=
  (T.map fun t => tubeIndicator φ ψ δ t ξ).sum

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
noncomputable def KakeyaVariableBootstrap.weightedTubeFamilySum {d : ℕ} (φ : Phase d) (ψ : Cutoff d) (δ : ℝ)
    (T : List (TubeParameter d)) (w : Fin T.length → ℝ) (ξ : V d) : ℝ :=
  ∑ i : Fin T.length, w i * tubeIndicator φ ψ δ (T.get i) ξ

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
def KakeyaVariableBootstrap.curvyKakeyaEstimate (d : ℕ) (q : ℝ≥0∞) (α : ℝ) : Prop :=
  ∀ ν : ℝ, 0 < ν →
    ∃ m C, FiniteDependence (d := d) m C ∧ ∀ A, 0 < C A ∧
      ∀ (φ : Fin d → Phase d) (ψ : Fin d → Cutoff d), phaseData d φ ψ ν A →
        ∀ δ : ℝ, 0 < δ → ∀ T : Fin d → List (TubeParameter d),
          eLpNorm (fun ξ : V d => ∏ j, tubeFamilySum (φ j) (ψ j) δ (T j) ξ)
              (q / (d : ℝ≥0∞)) volume ≤
            ENNReal.ofReal (C A * δ ^ (-α)) *
              ∏ j, ENNReal.ofReal (δ ^ ((d : ℝ) / q.toReal) * ((T j).length : ℝ))

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
def KakeyaVariableBootstrap.weightedCurvyKakeyaEstimate (d : ℕ) (q : ℝ≥0∞) (α : ℝ) : Prop :=
  ∀ ν : ℝ, 0 < ν →
    ∃ m C, FiniteDependence (d := d) m C ∧ ∀ A, 0 < C A ∧
      ∀ (φ : Fin d → Phase d) (ψ : Fin d → Cutoff d), phaseData d φ ψ ν A →
        ∀ δ : ℝ, 0 < δ → ∀ T : Fin d → List (TubeParameter d),
          ∀ w : ∀ j, Fin (T j).length → ℝ, (∀ j i, 0 ≤ w j i) →
            eLpNorm (fun ξ : V d => ∏ j, weightedTubeFamilySum (φ j) (ψ j) δ (T j) (w j) ξ)
                (q / (d : ℝ≥0∞)) volume ≤
              ENNReal.ofReal (C A * δ ^ (-α)) *
                ∏ j, ENNReal.ofReal (δ ^ ((d : ℝ) / q.toReal) * (∑ i, w j i))

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
def KakeyaVariableBootstrap.oscillatoryRestrictionEstimate (d : ℕ) (q : ℝ≥0∞) (α : ℝ) : Prop :=
  ∀ ν : ℝ, 0 < ν →
    ∃ m C, FiniteDependence (d := d) m C ∧ ∀ A, 0 < C A ∧
      ∀ (φ : Fin d → Phase d) (ψ : Fin d → Cutoff d), phaseData d φ ψ ν A →
        ∀ freq : ℝ, 0 < freq → ∀ g : Fin d → V (d - 1) → ℂ,
          (∀ j, MemLp (g j) 2 volume) →
            eLpNorm (fun ξ : V d => ∏ j, oscillator (φ j) (ψ j) freq (g j) ξ)
                (q / (d : ℝ≥0∞)) volume ≤
              ENNReal.ofReal (C A * freq ^ α) *
                ∏ j, (ENNReal.ofReal (freq ^ (-(d : ℝ) / q.toReal)) * eLpNorm (g j) 2 volume)

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
def KakeyaVariableBootstrap.remark67 : Prop :=
  ∀ (d : ℕ) (α : ℝ) (q : ℝ≥0∞), 2 ≤ d → 0 < α →
    (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞) ≤ q →
      (curvyKakeyaEstimate d q α ↔ weightedCurvyKakeyaEstimate d q α)

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
def KakeyaVariableBootstrap.proposition68 : Prop :=
  ∀ (d : ℕ) (α ε : ℝ) (q : ℝ≥0∞), 2 ≤ d → 0 < α → 0 < ε →
    (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞) < q →
      curvyKakeyaEstimate d q α → KakeyaRestrictionReadback.kakeyaEstimate d q ε →
        curvyKakeyaEstimate d q (α / 2 + ε / 2)

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
def KakeyaVariableBootstrap.proposition69 : Prop :=
  ∀ (d : ℕ) (α ε ε₀ : ℝ) (q : ℝ≥0∞), 2 ≤ d → 0 < α → 0 < ε → 0 < ε₀ →
    2 * (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞) < q →
      oscillatoryRestrictionEstimate d q α → curvyKakeyaEstimate d (q / 2) ε →
        oscillatoryRestrictionEstimate d q (α / 2 + ε / 4 + ε₀)

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
theorem KakeyaVariableBootstrap.unweightedTubeFamilySum_eq {d : ℕ} (φ : Phase d) (ψ : Cutoff d)
    (δ : ℝ) (T : List (TubeParameter d)) (ξ : V d) :
    weightedTubeFamilySum φ ψ δ T (fun _ => 1) ξ = tubeFamilySum φ ψ δ T ξ := by
  simp only [weightedTubeFamilySum, one_mul, tubeFamilySum]
  induction T with
  | nil => simp
  | cons t T ih =>
    simp [Fin.sum_univ_succ]
    exact ih

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
theorem KakeyaVariableBootstrap.unweighted_of_weighted {d : ℕ} {q : ℝ≥0∞} {α : ℝ}
    (h : weightedCurvyKakeyaEstimate d q α) : curvyKakeyaEstimate d q α := by
  intro ν hν
  obtain ⟨m, C, hC, h⟩ := h ν hν
  refine ⟨m, C, hC, fun A => ⟨(h A).1, ?_⟩⟩
  intro φ ψ hD δ hδ T
  simpa [unweightedTubeFamilySum_eq] using
    (h A).2 φ ψ hD δ hδ T (fun _ _ => 1) (fun _ _ => zero_le_one)




open KakeyaSmallFrequencyReadback in
noncomputable def KakeyaVariableRank.mixedMatrix {d : ℕ} (φ : Phase d) (x : V (d - 1)) (ξ : V d) :
    Matrix (Fin d) (Fin (d - 1)) ℝ :=
  Matrix.of fun row col => mixed φ [col] [row] x ξ

open KakeyaVariableRank in
open KakeyaSmallFrequencyReadback in
noncomputable def KakeyaVariableRank.augmented {n : ℕ} (D : Matrix (Fin (n+1)) (Fin n) ℝ)
    (i : Fin (n+1)) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  let cols : Fin (n+1) → V (n+1) := Fin.snoc D.col (Pi.single i 1)
  Matrix.of fun row col => cols col row

open KakeyaVariableRank in
open KakeyaSmallFrequencyReadback in
theorem KakeyaVariableRank.augmented_col {n : ℕ} (D : Matrix (Fin (n+1)) (Fin n) ℝ)
    (i : Fin (n+1)) : (augmented D i).col = Fin.snoc D.col (Pi.single i 1) := rfl

open KakeyaVariableRank in
open KakeyaSmallFrequencyReadback in
theorem KakeyaVariableRank.some_augmented_det_nonzero_iff {n : ℕ}
    (D : Matrix (Fin (n+1)) (Fin n) ℝ) :
    (∃ i, (augmented D i).det ≠ 0) ↔ D.rank = n := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols]
  have hr : LinearIndependent ℝ D.col ↔
      Module.finrank ℝ (Submodule.span ℝ (Set.range D.col)) = n := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, eq_comm]
  rw [← hr]
  constructor
  · rintro ⟨i, hi⟩
    have h := Matrix.linearIndependent_cols_of_det_ne_zero hi
    rw [augmented_col, linearIndependent_finSnoc] at h
    exact h.1
  · intro h
    let S := Submodule.span ℝ (Set.range D.col)
    have hS : S ≠ ⊤ := by
      intro he
      have hn := hr.1 h
      change Module.finrank ℝ S = n at hn
      rw [he] at hn
      simp [finrank_top] at hn
    have hout : ∃ i : Fin (n+1), Pi.single i (1 : ℝ) ∉ S := by
      contrapose! hS
      apply top_unique
      rw [← (Pi.basisFun ℝ (Fin (n+1))).span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simpa [Pi.basisFun_apply] using hS i
    obtain ⟨i, hi⟩ := hout
    refine ⟨i, ?_⟩
    apply isUnit_iff_ne_zero.1
    apply (Matrix.isUnit_iff_isUnit_det _).1
    rw [← Matrix.linearIndependent_col_iff_isUnit, augmented_col, linearIndependent_finSnoc]
    exact ⟨h, hi⟩

open KakeyaVariableRank in
open KakeyaSmallFrequencyReadback in
theorem KakeyaVariableRank.normal_eq_det {n : ℕ} (φ : Phase (n+1))
    (x : V ((n+1)-1)) (ξ : V (n+1)) (i : Fin (n+1)) :
    normal φ x ξ i = (augmented (mixedMatrix φ x ξ) i).det := by
  unfold normal augmented
  congr 1
  ext row col
  induction col using Fin.lastCases with
  | last => simp [Pi.single_apply]
  | cast j => simp [mixedMatrix]

open KakeyaVariableRank in
open KakeyaSmallFrequencyReadback in
def KakeyaVariableRank.remark64 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∀ (φ : Fin d → Phase d) (x : Fin d → V (d - 1)) (ξ : V d),
      (∀ j, normal (φ j) (x j) ξ ≠ 0) ↔
        ∀ j, (mixedMatrix (φ j) (x j) ξ).rank = d - 1

open KakeyaVariableRank in
open KakeyaSmallFrequencyReadback in
theorem KakeyaVariableRank.proveRemark64 : remark64 := by
  intro d hd φ x ξ
  cases d with
  | zero => omega
  | succ n =>
    have equiv (j : Fin (n+1)) :
        normal (φ j) (x j) ξ ≠ 0 ↔ (mixedMatrix (φ j) (x j) ξ).rank = n := by
      rw [← some_augmented_det_nonzero_iff]
      constructor
      · intro h
        by_contra! hzero
        apply h
        funext i
        simpa [normal_eq_det] using hzero i
      · rintro ⟨i, hi⟩ h
        apply hi
        have hz := congrFun h i
        simpa [normal_eq_det] using hz
    exact forall_congr' equiv




open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
theorem KakeyaVariableBootstrap.indicator_nonneg {d : ℕ} (φ : Phase d) (ψ : Cutoff d)
    (δ : ℝ) (t : TubeParameter d) (ξ : V d) : 0 ≤ tubeIndicator φ ψ δ t ξ := by
  classical
  unfold tubeIndicator
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
set_option maxHeartbeats 1000000 in
theorem KakeyaVariableBootstrap.indicator_measurable {d : ℕ} (φ : Phase d) (ψ : Cutoff d)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V (d-1) × V d => φ z.1 z.2))
    (δ : ℝ) (t : TubeParameter d) : Measurable (tubeIndicator φ ψ δ t) := by
  let F := fun z : V (d-1) × V d => φ z.1 z.2
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := hφ
  have hmixed (k : Fin (d-1)) : Continuous (fun ξ : V d => mixed φ [k] [] t.1 ξ) := by
    have heq (ξ : V d) : mixed φ [k] [] t.1 ξ =
        fderiv ℝ F (t.1, ξ) (Pi.single k 1, 0) := by
      have h := ((hF.differentiable (by simp)) (t.1,ξ)).hasFDerivAt.comp t.1
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) t.1 ξ)
      change fderiv ℝ (F ∘ fun z => (z, ξ)) t.1 (Pi.single k 1) = _
      rw [h.fderiv]
      rfl
    have hc : Continuous (fun p : (V (d-1) × V d) × (V (d-1) × V d) =>
        fderiv ℝ F p.1 p.2) := hF.continuous_fderiv_apply (by simp)
    let v : V (d-1) × V d := (Pi.single k 1, 0)
    have hmap : Continuous (fun ξ : V d => ((t.1, ξ), v)) :=
      (continuous_const.prodMk continuous_id).prodMk
        (continuous_const : Continuous (fun _ : V d => v))
    exact (hc.comp hmap).congr (fun ξ => (heq ξ).symm)
  have hlen : Continuous (fun ξ : V d =>
      euclideanLength fun k => mixed φ [k] [] t.1 ξ - t.2 k) := by
    unfold euclideanLength
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun k _ =>
      ((hmixed k).sub continuous_const).pow 2)
  have hpair : Continuous (fun ξ : V d => (t.1, ξ)) := continuous_const.prodMk continuous_id
  unfold tubeIndicator
  apply measurable_const.indicator
  change MeasurableSet
    ({ξ | euclideanLength (fun k => mixed φ [k] [] t.1 ξ - t.2 k) ≤ δ} ∩
      (fun ξ => (t.1, ξ)) ⁻¹' tsupport ψ)
  exact ((isClosed_le hlen continuous_const).inter ((isClosed_tsupport ψ).preimage hpair)).measurableSet

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
noncomputable def KakeyaVariableBootstrap.replicated {d : ℕ} (T : List (TubeParameter d))
    (m : Fin T.length → ℕ) : List (TubeParameter d) :=
  (List.ofFn fun i => List.replicate (m i) (T.get i)).flatten

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
theorem KakeyaVariableBootstrap.replicated_length {d : ℕ} (T : List (TubeParameter d))
    (m : Fin T.length → ℕ) : ((replicated T m).length : ℝ) = ∑ i, (m i : ℝ) := by
  simp [replicated, List.sum_ofFn, Nat.cast_sum]

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
theorem KakeyaVariableBootstrap.replicated_sum {d : ℕ} (φ : Phase d) (ψ : Cutoff d) (δ : ℝ)
    (T : List (TubeParameter d)) (m : Fin T.length → ℕ) (ξ : V d) :
    tubeFamilySum φ ψ δ (replicated T m) ξ =
      ∑ i, (m i : ℝ) * tubeIndicator φ ψ δ (T.get i) ξ := by
  simp [tubeFamilySum, replicated, List.sum_ofFn, nsmul_eq_mul]

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
theorem KakeyaVariableBootstrap.choose_multiplicities {d : ℕ} (T : Fin d → List (TubeParameter d))
    (w : ∀ j, Fin (T j).length → ℝ) (hw : ∀ j i, 0 ≤ w j i) :
    ∃ t : ℝ, 0 < t ∧ ∃ m : ∀ j, Fin (T j).length → ℕ,
      ∀ j i, w j i ≤ t * m j i ∧ t * m j i ≤ 2 * w j i := by
  classical
  let b (s : Σ j, Fin (T j).length) := if w s.1 s.2 = 0 then 1 else min 1 (w s.1 s.2)
  have hb (s : Σ j, Fin (T j).length) : 0 < b s := by
    unfold b
    split_ifs with h
    · norm_num
    · exact lt_min zero_lt_one (lt_of_le_of_ne (hw s.1 s.2) (Ne.symm h))
  have hb' (s : Σ j, Fin (T j).length) : b s ≤ 1 := by
    unfold b
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  let t := ∏ s, b s
  have ht : 0 < t := Finset.prod_pos fun s _ => hb s
  have htb (s : Σ j, Fin (T j).length) : t ≤ b s := by
    have h := Finset.prod_le_prod_of_subset_of_le_one₀
      (Finset.singleton_subset_iff.2 (Finset.mem_univ s))
      (fun s _ => (hb s).le) (fun s _ _ => hb' s)
    simpa [t] using h
  refine ⟨t, ht, fun j i => ⌈w j i / t⌉₊, ?_⟩
  intro j i
  by_cases h : w j i = 0
  · simp [h]
  · have htw : t ≤ w j i := (htb ⟨j,i⟩).trans (by simp [b, h])
    have hdiv : 0 ≤ w j i / t := div_nonneg (hw j i) ht.le
    have hupper := Nat.ceil_lt_add_one hdiv
    have hmul : t * (⌈w j i / t⌉₊ : ℝ) ≤ w j i + t := by
      have hm := mul_le_mul_of_nonneg_left hupper.le ht.le
      rwa [mul_add, ← mul_div_assoc, mul_comm t (w j i), mul_div_cancel_right₀ _ ht.ne', mul_one] at hm
    have hlower := (div_le_iff₀ ht).1 (Nat.le_ceil (w j i / t))
    exact ⟨by simpa only [mul_comm] using hlower, hmul.trans (by linarith)⟩

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
theorem KakeyaVariableBootstrap.weighted_of_unweighted {d : ℕ} {q : ℝ≥0∞} {α : ℝ}
    (h : curvyKakeyaEstimate d q α) : weightedCurvyKakeyaEstimate d q α := by
  intro ν hν
  obtain ⟨M, C, hC, h⟩ := h ν hν
  refine ⟨M, fun A => 2^d * C A, fun A B hAB => ?_,
    fun A => ⟨mul_pos (by positivity) (h A).1, ?_⟩⟩
  · change 2^d * C A = 2^d * C B
    rw [hC A B hAB]
  intro φ ψ hD δ hδ T w hw
  obtain ⟨t, ht, m, hm⟩ := choose_multiplicities T w hw
  let T' (j : Fin d) := replicated (T j) (m j)
  let F (ξ : V d) := ∏ j, weightedTubeFamilySum (φ j) (ψ j) δ (T j) (w j) ξ
  let G (ξ : V d) := ∏ j, tubeFamilySum (φ j) (ψ j) δ (T' j) ξ
  let e := δ ^ ((d : ℝ) / q.toReal)
  let a := ENNReal.ofReal (C A * δ ^ (-α))
  have he : 0 ≤ e := by positivity
  have hF : Measurable F := by
    apply Finset.measurable_prod
    intro j _
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (indicator_measurable _ _ (hD.1 j).1 _ _)
  have hFw (ξ : V d) (j : Fin d) :
      0 ≤ weightedTubeFamilySum (φ j) (ψ j) δ (T j) (w j) ξ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw j i) (indicator_nonneg _ _ _ _ _)
  have hGnonneg (ξ : V d) (j : Fin d) :
      0 ≤ tubeFamilySum (φ j) (ψ j) δ (T' j) ξ := by
    rw [replicated_sum]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (indicator_nonneg _ _ _ _ _)
  have hpointwise (ξ : V d) : ‖F ξ‖ ≤ ‖(t^d • G) ξ‖ := by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun j _ => hFw ξ j)),
      Pi.smul_apply, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le _) (Finset.prod_nonneg (fun j _ => hGnonneg ξ j)))]
    have hscale : t^d * G ξ =
        ∏ j, t * tubeFamilySum (φ j) (ψ j) δ (T' j) ξ := by
      simpa [G] using (Finset.pow_card_mul_prod (s := Finset.univ) (f := fun j =>
        tubeFamilySum (φ j) (ψ j) δ (T' j) ξ) (b := t))
    change (∏ j, weightedTubeFamilySum (φ j) (ψ j) δ (T j) (w j) ξ) ≤ t^d * G ξ
    rw [hscale]
    apply Finset.prod_le_prod₀ (fun j _ => hFw ξ j)
    intro j _
    rw [replicated_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (hm j i).1 (indicator_nonneg (φ j) (ψ j) δ ((T j).get i) ξ)
  have hnorm := eLpNorm_mono (p := q / (d : ℝ≥0∞)) (μ := volume) hF.aestronglyMeasurable hpointwise
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (pow_nonneg ht.le _)] at hnorm
  have hcount (j : Fin d) : t * ((T' j).length : ℝ) ≤ 2 * ∑ i, w j i := by
    rw [replicated_length, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hm j i).2
  have hprod :
      ENNReal.ofReal (t^d) * (∏ j, ENNReal.ofReal (e * ((T' j).length : ℝ))) ≤
      ENNReal.ofReal ((2 : ℝ)^d) * (∏ j, ENNReal.ofReal (e * (∑ i, w j i))) := by
    calc
      _ = ∏ j, ENNReal.ofReal (t * (e * ((T' j).length : ℝ))) := by
        simp [ENNReal.ofReal_mul ht.le, Finset.prod_mul_distrib, ENNReal.ofReal_pow ht.le]
      _ ≤ ∏ j, ENNReal.ofReal (2 * (e * (∑ i, w j i))) := by
        apply Finset.prod_le_prod
        intro j _
        apply ENNReal.ofReal_le_ofReal
        rw [mul_left_comm t e, mul_left_comm (2 : ℝ) e]
        exact mul_le_mul_of_nonneg_left (hcount j) he
      _ = _ := by
        simp [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), Finset.prod_mul_distrib,
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ ENNReal.ofReal (t^d) * eLpNorm G (q / (d : ℝ≥0∞)) volume := hnorm
    _ ≤ ENNReal.ofReal (t^d) * (a * (∏ j, ENNReal.ofReal (e * ((T' j).length : ℝ)))) := by
      exact mul_le_mul_right ((h A).2 φ ψ hD δ hδ T') _
    _ = a * (ENNReal.ofReal (t^d) * (∏ j, ENNReal.ofReal (e * ((T' j).length : ℝ)))) := by ac_rfl
    _ ≤ a * (ENNReal.ofReal ((2 : ℝ)^d) * (∏ j, ENNReal.ofReal (e * (∑ i, w j i)))) :=
      mul_le_mul_right hprod _
    _ = _ := by
      rw [show (2 : ℝ)^d * C A * δ ^ (-α) = 2^d * (C A * δ ^ (-α)) by ring,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ d)]
      dsimp [a, e]
      ac_rfl

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
theorem KakeyaVariableBootstrap.proveRemark67 : remark67 := by
  intro d α q _ _ _
  exact ⟨weighted_of_unweighted, unweighted_of_weighted⟩




open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
abbrev KakeyaPolynomialReadback.Vec (d : ℕ) := Fin d → ℝ
open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
abbrev KakeyaPolynomialReadback.Cube (n : ℕ) := Fin n → unitInterval

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
def KakeyaPolynomialReadback.RapidDecrease {d : ℕ} (g : Vec d → ℝ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ (-(N : ℝ))

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
def KakeyaPolynomialReadback.PolynomialGrowth {d : ℕ} (g : Vec d → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ (N : ℝ)

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
def KakeyaPolynomialReadback.PolynomialInParameters {d n : ℕ} (G : Vec n → Vec d → ℝ) : Prop :=
  ∃ S : Finset (Fin n → ℕ), ∃ w : (Fin n → ℕ) → Vec d → ℝ,
    (∀ α ∈ S, Measurable (w α) ∧ PolynomialGrowth (w α)) ∧
    ∀ p x, G p x = ∑ α ∈ S, w α x * ∏ j, p j ^ α j

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
noncomputable def KakeyaPolynomialReadback.weightedIntegral {d n : ℕ} (F : Fin n → Vec d → ℝ)
    (G : Vec n → Vec d → ℝ) (p : Vec n) : ℝ :=
  ∫ x, G p x * ∏ j, (F j x) ^ p j

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
def KakeyaPolynomialReadback.lemma82 : Prop :=
  ∀ (d n : ℕ) (F : Fin n → Vec d → ℝ) (G₁ G₂ : Vec n → Vec d → ℝ),
    (∀ j, Measurable (F j) ∧ (∀ x, 0 ≤ F j x) ∧ ∃ B : ℝ, ∀ x, F j x ≤ B) →
    RapidDecrease (fun x => ∏ j, F j x) →
    PolynomialInParameters G₁ → PolynomialInParameters G₂ →
    (∀ k : Fin n → ℕ, weightedIntegral F G₁ (fun j => k j) =
      weightedIntegral F G₂ (fun j => k j)) →
    ∀ p : Vec n, (∀ j, 0 < p j) → weightedIntegral F G₁ p = weightedIntegral F G₂ p

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
noncomputable def KakeyaPolynomialReadback.coordinate {n : ℕ} (j : Fin n) : C(Cube n, ℝ) :=
  ⟨fun x => x j, continuous_subtype_val.comp (continuous_apply j)⟩

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
noncomputable def KakeyaPolynomialReadback.evalOnCube (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(Cube n, ℝ) :=
  MvPolynomial.aeval coordinate

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.polynomialSeparates (n : ℕ) : (evalOnCube n).range.SeparatesPoints := by
  intro x y h
  obtain ⟨j, hj⟩ : ∃ j : Fin n, x j ≠ y j := by
    by_contra! hsame
    exact h (funext hsame)
  have hm : coordinate j ∈ (evalOnCube n).range :=
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, MvPolynomial.aeval_X _ _⟩
  refine ⟨(coordinate j : Cube n → ℝ), ⟨coordinate j, hm, rfl⟩, ?_⟩
  exact fun heq => hj (Subtype.ext heq)

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
noncomputable def KakeyaPolynomialReadback.integralMap {n : ℕ} (μ : Measure (Cube n)) [IsFiniteMeasure μ] :
    C(Cube n, ℝ) →L[ℝ] ℝ := by
  let Lint : C(Cube n, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => by
        change (∫ x, f x + g x ∂μ) = _
        exact integral_add
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
      map_smul' := fun r f => by
        change (∫ x, r * f x ∂μ) = r * _
        exact integral_const_mul r _ }
  exact Lint.mkContinuous (μ Set.univ).toReal (by
    intro f
    change ‖∫ x, f x ∂μ‖ ≤ (μ Set.univ).toReal * ‖f‖
    simpa only [Measure.real, mul_comm] using
      (norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x)
        (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)))

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.integralMap_apply {n : ℕ} (μ : Measure (Cube n)) [IsFiniteMeasure μ]
    (f : C(Cube n, ℝ)) : integralMap μ f = ∫ x, f x ∂μ := rfl

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.measure_eq_of_monomial_moments {n : ℕ} (μ ν : Measure (Cube n))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k : Fin n → ℕ,
      (∫ x, ∏ j, ((x j : ℝ) ^ k j) ∂μ) = ∫ x, ∏ j, ((x j : ℝ) ^ k j) ∂ν) :
    μ = ν := by
  classical
  let L := integralMap μ
  let R := integralMap ν
  have hpoly (p : MvPolynomial (Fin n) ℝ) : L (evalOnCube n p) = R (evalOnCube n p) := by
    conv_lhs => rw [p.as_sum]
    conv_rhs => rw [p.as_sum]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro α _
    have he : ∀ x, evalOnCube n (MvPolynomial.monomial α (p.coeff α)) x =
        p.coeff α * ∏ j, (x j : ℝ) ^ α j := by
      intro x
      simp [evalOnCube, MvPolynomial.aeval_monomial, coordinate, Finsupp.prod]
      left
      refine Finset.prod_subset (Finset.subset_univ α.support) ?_
      intro j _ hj
      simp [Finsupp.notMem_support_iff.mp hj]
    dsimp only [L, R]
    rw [integralMap_apply, integralMap_apply]
    simp_rw [he, integral_const_mul]
    rw [h]
  have hclosed : IsClosed {f | L f = R f} := isClosed_eq L.continuous R.continuous
  have hrange : (evalOnCube n).range.carrier ⊆ {f | L f = R f} := by
    rintro _ ⟨p, rfl⟩
    exact hpoly p
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hs : f.toContinuousMap ∈ closure (evalOnCube n).range.carrier := by
    change f.toContinuousMap ∈ closure (↑(evalOnCube n).range : Set C(Cube n, ℝ))
    rw [← Subalgebra.topologicalClosure_coe,
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ (polynomialSeparates n)]
    trivial
  have hm := closure_minimal hrange hclosed hs
  change integralMap μ f.toContinuousMap = integralMap ν f.toContinuousMap at hm
  simpa only [integralMap_apply, CompactlySupportedContinuousMap.coe_toContinuousMap] using hm

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.real_prod_rpow {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.mul_rpow (hf i (by simp))
      (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.integrable_unit_weight {d n : ℕ} (F : Vec d → Cube n) (hF : Measurable F)
    (v : Vec d → ℝ) (hv : Measurable v) (hg : PolynomialGrowth v)
    (hdecay : RapidDecrease (fun x => ∏ j, (F x j : ℝ))) (p : Vec n)
    (hp : ∀ j, 0 < p j) :
    Integrable (fun x => v x * ∏ j, (F x j : ℝ) ^ p j) := by
  obtain ⟨B, hB, N, hN⟩ := hg
  let b (j : Fin n) := min 1 (p j)
  let r : ℝ := ∏ j, b j
  have hb (j : Fin n) : 0 < b j := lt_min zero_lt_one (hp j)
  have hr : 0 < r := Finset.prod_pos fun j _ => hb j
  have hrl (j : Fin n) : r ≤ p j := by
    have h := Finset.prod_le_prod_of_subset_of_le_one₀
      (Finset.singleton_subset_iff.2 (Finset.mem_univ j)) (fun i _ => (hb i).le)
      (fun i _ _ => min_le_left 1 (p i))
    exact (by simpa [r] using h : r ≤ b j).trans (min_le_right _ _)
  let D := (Module.finrank ℝ (Vec d) : ℝ) + 1
  obtain ⟨M, hM⟩ := exists_nat_gt ((D + N) / r)
  have hM' : (N : ℝ) - (M : ℝ) * r ≤ -D := by
    have := (div_lt_iff₀ hr).1 hM
    linarith
  obtain ⟨C, hC, hbound⟩ := hdecay M
  have hboundD : (Module.finrank ℝ (Vec d) : ℝ) < D := by dsimp [D]; linarith
  refine ((integrable_one_add_norm hboundD).const_mul (B * C ^ r)).mono' ?_ ?_
  · exact (hv.mul (Finset.measurable_prod _ fun j _ =>
      ((measurable_subtype_coe.comp (measurable_pi_apply j) |>.comp hF).pow_const (p j)))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    let a : ℝ := 1 + ‖x‖
    have ha : 0 < a := by dsimp [a]; positivity
    have ha' : 1 ≤ a := by dsimp [a]; linarith [norm_nonneg x]
    have hnonneg (j : Fin n) : 0 ≤ (F x j : ℝ) := (F x j).2.1
    have hfprod : 0 ≤ ∏ j, (F x j : ℝ) := Finset.prod_nonneg fun j _ => hnonneg j
    have hprod :
        (∏ j, (F x j : ℝ) ^ p j) ≤ C ^ r * a ^ (-(M : ℝ) * r) := by
      calc
        _ ≤ ∏ j, (F x j : ℝ) ^ r := Finset.prod_le_prod₀
          (fun j _ => Real.rpow_nonneg (hnonneg j) _)
          (fun j _ => Real.rpow_le_rpow_of_exponent_ge' (hnonneg j) (F x j).2.2 hr.le (hrl j))
        _ = (∏ j, (F x j : ℝ)) ^ r := (real_prod_rpow _ _ (fun j _ => hnonneg j) _).symm
        _ ≤ (C * a ^ (-(M : ℝ))) ^ r :=
          Real.rpow_le_rpow hfprod (by simpa [a, abs_of_nonneg hfprod] using hbound x) hr.le
        _ = _ := by rw [Real.mul_rpow hC (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg
      (fun j _ => Real.rpow_nonneg (hnonneg j) _))]
    calc
      _ ≤ (B * a ^ (N : ℝ)) * (C ^ r * a ^ (-(M : ℝ) * r)) :=
        mul_le_mul (hN x) hprod (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hnonneg j) _)
          (mul_nonneg hB (Real.rpow_nonneg ha.le _))
      _ = B * C ^ r * a ^ ((N : ℝ) - (M : ℝ) * r) := by
        rw [show (N : ℝ) - (M : ℝ) * r = (N : ℝ) + (-(M : ℝ) * r) by ring, Real.rpow_add ha]
        ring
      _ ≤ B * C ^ r * a ^ (-D) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ha' hM') (mul_nonneg hB (Real.rpow_nonneg hC _))

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
abbrev KakeyaPolynomialReadback.Auxiliary {n : ℕ} (k : Fin n → ℕ) := (j : Fin n) → Fin (k j) → unitInterval

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
noncomputable def KakeyaPolynomialReadback.auxiliaryMeasure {n : ℕ} (k : Fin n → ℕ) : Measure (Auxiliary k) :=
  Measure.pi fun j => Measure.pi (fun _ : Fin (k j) => (volume : Measure unitInterval))

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
instance KakeyaPolynomialReadback.auxiliaryFinite {n : ℕ} (k : Fin n → ℕ) : IsFiniteMeasure (auxiliaryMeasure k) := by
  unfold auxiliaryMeasure
  infer_instance

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.uniform_integrable (p : ℝ) (hp : 0 < p) :
    Integrable (fun x : unitInterval => (x : ℝ) ^ (p - 1)) := by
  have h : IntervalIntegrable (fun x : ℝ => x ^ (p - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hin : IntegrableOn (fun x : ℝ => x ^ (p - 1)) (Set.Icc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 h
  exact (unitInterval.measurePreserving_coe.integrable_comp_emb
    unitInterval.measurableEmbedding_coe).2 hin

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.uniform_integral (p : ℝ) (hp : 0 < p) :
    (∫ x : unitInterval, (x : ℝ) ^ (p - 1)) = p⁻¹ := by
  calc
    _ = ∫ x in Set.Icc (0 : ℝ) 1, x ^ (p - 1) :=
      unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe _
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel,
        Real.one_rpow, Real.zero_rpow hp.ne', sub_zero, one_div]

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
noncomputable def KakeyaPolynomialReadback.auxiliaryPower {n : ℕ} (k : Fin n → ℕ) (p : Vec n)
    (u : Auxiliary k) : ℝ :=
  ∏ j : Fin n, ∏ i : Fin (k j), (u j i : ℝ) ^ (p j - 1)

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.auxiliary_integrable {n : ℕ} (k : Fin n → ℕ) (p : Vec n) (hp : ∀ j, 0 < p j) :
    Integrable (auxiliaryPower k p) (auxiliaryMeasure k) := by
  let f (j : Fin n) (u : Fin (k j) → unitInterval) := ∏ i, (u i : ℝ) ^ (p j - 1)
  have hi (j : Fin n) : Integrable (f j)
      (Measure.pi fun _ : Fin (k j) => (volume : Measure unitInterval)) :=
    Integrable.fintype_prod (f := fun _ (x : unitInterval) => (x : ℝ) ^ (p j - 1))
      (μ := fun _ : Fin (k j) => volume) (fun _ => uniform_integrable (p j) (hp j))
  exact Integrable.fintype_prod_dep (f := f) hi

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.auxiliary_integral {n : ℕ} (k : Fin n → ℕ) (p : Vec n) (hp : ∀ j, 0 < p j) :
    (∫ u, auxiliaryPower k p u ∂auxiliaryMeasure k) = ∏ j, (p j)⁻¹ ^ k j := by
  unfold auxiliaryPower auxiliaryMeasure
  rw [integral_fintype_prod_eq_prod
    (fun j (u : Fin (k j) → unitInterval) => ∏ i, (u i : ℝ) ^ (p j - 1))]
  apply Finset.prod_congr rfl
  intro j _
  rw [integral_fintype_prod_eq_pow (fun x : unitInterval => (x : ℝ) ^ (p j - 1)),
    uniform_integral (p j) (hp j), Fintype.card_fin]

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
noncomputable def KakeyaPolynomialReadback.cubeProduct {d n : ℕ} (F : Vec d → Cube n) (k : Fin n → ℕ)
    (z : Vec d × Auxiliary k) : Cube n :=
  fun j => F z.1 j * ∏ i, z.2 j i

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.cubeProduct_measurable {d n : ℕ} (F : Vec d → Cube n)
    (hF : Measurable F) (k : Fin n → ℕ) : Measurable (cubeProduct F k) := by
  apply measurable_pi_iff.2
  intro j
  apply Measurable.mul
  · exact (measurable_pi_apply j).comp (hF.comp measurable_fst)
  · exact Finset.measurable_prod _ fun i _ =>
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
noncomputable def KakeyaPolynomialReadback.coordinatePower {n : ℕ} (p : Vec n) (y : Cube n) : ℝ :=
  ∏ j, (y j : ℝ) ^ (p j - 1)

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.coordinatePower_measurable {n : ℕ} (p : Vec n) :
    Measurable (coordinatePower p) :=
  Finset.measurable_prod _ fun j _ => (measurable_subtype_coe.comp
    (measurable_pi_apply j)).pow_const (p j - 1)

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
def KakeyaPolynomialReadback.unitCoe : unitInterval →* ℝ where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.coordinatePower_cubeProduct {d n : ℕ} (F : Vec d → Cube n) (k : Fin n → ℕ)
    (p : Vec n) (hp : ∀ j, 0 < p j) (z : Vec d × Auxiliary k) :
    (∏ j, (F z.1 j : ℝ)) * coordinatePower p (cubeProduct F k z) =
      (∏ j, (F z.1 j : ℝ) ^ p j) * auxiliaryPower k p z.2 := by
  simp only [coordinatePower, cubeProduct, auxiliaryPower, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hprod : 0 ≤ ∏ i : Fin (k j), (z.2 j i : ℝ) :=
    Finset.prod_nonneg fun i _ => (z.2 j i).2.1
  change (F z.1 j : ℝ) * (unitCoe (F z.1 j * ∏ i : Fin (k j), z.2 j i)) ^ (p j - 1) = _
  rw [map_mul, map_prod]
  change (F z.1 j : ℝ) * ((F z.1 j : ℝ) * ∏ i : Fin (k j), (z.2 j i : ℝ)) ^ (p j - 1) = _
  rw [Real.mul_rpow (F z.1 j).2.1 hprod,
    real_prod_rpow _ _ (fun i _ => (z.2 j i).2.1), ← mul_assoc]
  congr 1
  rcases (F z.1 j).2.1.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul, Real.zero_rpow (hp j).ne']
  · calc
      _ = (F z.1 j : ℝ) ^ (1 : ℝ) * (F z.1 j : ℝ) ^ (p j - 1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hpos, show 1 + (p j - 1) = p j by ring]

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
noncomputable def KakeyaPolynomialReadback.coefficientDensity {d n : ℕ} (F : Vec d → Cube n)
    (w : Vec d → ℝ) (k : Fin n → ℕ) (z : Vec d × Auxiliary k) : ℝ≥0 :=
  Real.toNNReal (w z.1 * ∏ j, (F z.1 j : ℝ))

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.coefficientDensity_measurable {d n : ℕ} (F : Vec d → Cube n) (hF : Measurable F)
    (w : Vec d → ℝ) (hw : Measurable w) (k : Fin n → ℕ) :
    Measurable (coefficientDensity F w k) := by
  unfold coefficientDensity
  have hp : Measurable (fun x => ∏ j, (F x j : ℝ)) :=
    Finset.measurable_prod _ fun j _ =>
      measurable_subtype_coe.comp ((measurable_pi_apply j).comp hF)
  exact ((hw.mul hp).comp measurable_fst).real_toNNReal

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
noncomputable def KakeyaPolynomialReadback.pushMoments {d n : ℕ} (F : Vec d → Cube n)
    (w : Vec d → ℝ) (k : Fin n → ℕ) : Measure (Cube n) :=
  (((volume : Measure (Vec d)).prod (auxiliaryMeasure k)).withDensity
    (fun z => (coefficientDensity F w k z : ℝ≥0∞))).map (cubeProduct F k)

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.density_integrable {d n : ℕ} (F : Vec d → Cube n) (hF : Measurable F)
    (w : Vec d → ℝ) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hwg : PolynomialGrowth w)
    (hdecay : RapidDecrease (fun x => ∏ j, (F x j : ℝ))) (k : Fin n → ℕ) :
    IsFiniteMeasure (((volume : Measure (Vec d)).prod (auxiliaryMeasure k)).withDensity
      (fun z => (coefficientDensity F w k z : ℝ≥0∞))) := by
  have hi : Integrable (fun x => w x * ∏ j, (F x j : ℝ)) := by
    simpa using integrable_unit_weight F hF w hw hwg hdecay (fun _ => 1) (fun _ => zero_lt_one)
  have hj : Integrable (fun z : Vec d × Auxiliary k => w z.1 * ∏ j, (F z.1 j : ℝ))
      (volume.prod (auxiliaryMeasure k)) := by
    simpa using hi.mul_prod (integrable_const (1 : ℝ) (μ := auxiliaryMeasure k))
  apply isFiniteMeasure_withDensity
  change (∫⁻ z : Vec d × Auxiliary k, ENNReal.ofReal (w z.1 * ∏ j, (F z.1 j : ℝ))
    ∂volume.prod (auxiliaryMeasure k)) ≠ ∞
  rw [← ofReal_integral_eq_lintegral_ofReal hj
    (Filter.Eventually.of_forall fun z => mul_nonneg (hw0 z.1) (Finset.prod_nonneg fun j _ => (F z.1 j).2.1))]
  exact ENNReal.ofReal_ne_top

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.moment_formula {d n : ℕ} (F : Vec d → Cube n) (hF : Measurable F)
    (hdecay : RapidDecrease (fun x => ∏ j, (F x j : ℝ)))
    (w : Vec d → ℝ) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hwg : PolynomialGrowth w)
    (k : Fin n → ℕ) (p : Vec n) (hp : ∀ j, 0 < p j) :
    Integrable (coordinatePower p) (pushMoments F w k) ∧
    (∫ y, coordinatePower p y ∂pushMoments F w k) =
      (∫ x, w x * ∏ j, (F x j : ℝ) ^ p j) * (∏ j, (p j)⁻¹ ^ k j) := by
  have hFub : ∀ z : Vec d × Auxiliary k,
      coefficientDensity F w k z • coordinatePower p (cubeProduct F k z) =
        (w z.1 * ∏ j, (F z.1 j : ℝ) ^ p j) * auxiliaryPower k p z.2 := by
    intro z
    change (coefficientDensity F w k z : ℝ) * coordinatePower p (cubeProduct F k z) = _
    rw [coefficientDensity, Real.coe_toNNReal _ (mul_nonneg (hw0 z.1)
      (Finset.prod_nonneg fun j _ => (F z.1 j).2.1)), mul_assoc,
      coordinatePower_cubeProduct F k p hp z, mul_assoc]
  have hin := (integrable_unit_weight F hF w hw hwg hdecay p hp).mul_prod
    (auxiliary_integrable k p hp)
  have hcomp := cubeProduct_measurable F hF k
  have hpow := coordinatePower_measurable p
  constructor
  · rw [pushMoments, integrable_map_measure hpow.aestronglyMeasurable hcomp.aemeasurable,
      integrable_withDensity_iff_integrable_smul (coefficientDensity_measurable F hF w hw k)]
    simpa only [Function.comp_def, hFub] using hin
  · rw [pushMoments, integral_map hcomp.aemeasurable hpow.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul (coefficientDensity_measurable F hF w hw k)]
    simp_rw [hFub]
    rw [integral_prod_mul (μ := (volume : Measure (Vec d))) (ν := auxiliaryMeasure k)
      (fun x : Vec d => w x * ∏ j, (F x j : ℝ) ^ p j) (auxiliaryPower k p),
      auxiliary_integral k p hp]

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.extrapolate_normalized {d n : ℕ} {ι : Type} [Fintype ι]
    (α : ι → Fin n → ℕ) (w : ι → Vec d → ℝ)
    (hw : ∀ i, Measurable (w i) ∧ PolynomialGrowth (w i))
    (F : Vec d → Cube n) (hF : Measurable F)
    (hdecay : RapidDecrease (fun x => ∏ j, (F x j : ℝ)))
    (hzero : ∀ k : Fin n → ℕ, (∀ j, 0 < k j) →
      (∑ i, (∏ j, (k j : ℝ) ^ α i j) *
        ∫ x, w i x * ∏ j, (F x j : ℝ) ^ (k j : ℝ)) = 0)
    (p : Vec n) (hp : ∀ j, 0 < p j) :
    (∑ i, (∏ j, p j ^ α i j) * ∫ x, w i x * ∏ j, (F x j : ℝ) ^ p j) = 0 := by
  classical
  let M := Finset.univ.sup fun i : ι => Finset.univ.sup (α i)
  have hM (i : ι) (j : Fin n) : α i j ≤ M :=
    (Finset.le_sup (f := α i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i : ι => Finset.univ.sup (α i)) (Finset.mem_univ i))
  let k (i : ι) (j : Fin n) := M - α i j
  let wpos (i : ι) (x : Vec d) := max (w i x) 0
  let wneg (i : ι) (x : Vec d) := max (-w i x) 0
  have hwp (i : ι) : Measurable (wpos i) ∧ (∀ x, 0 ≤ wpos i x) ∧ PolynomialGrowth (wpos i) := by
    obtain ⟨C, hC, N, hN⟩ := (hw i).2
    refine ⟨(hw i).1.max measurable_const, fun _ => le_max_right _ _, ⟨C, hC, N, ?_⟩⟩
    intro x
    rw [abs_of_nonneg (le_max_right _ _)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hN x)
  have hwn (i : ι) : Measurable (wneg i) ∧ (∀ x, 0 ≤ wneg i x) ∧ PolynomialGrowth (wneg i) := by
    obtain ⟨C, hC, N, hN⟩ := (hw i).2
    refine ⟨(hw i).1.neg.max measurable_const, fun _ => le_max_right _ _, ⟨C, hC, N, ?_⟩⟩
    intro x
    rw [abs_of_nonneg (le_max_right _ _)]
    exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hN x)
  let μ : Measure (Cube n) := ∑ i, pushMoments F (wpos i) (k i)
  let ν : Measure (Cube n) := ∑ i, pushMoments F (wneg i) (k i)
  have hfinite (u : ι → Vec d → ℝ)
      (hu : ∀ i, Measurable (u i) ∧ (∀ x, 0 ≤ u i x) ∧ PolynomialGrowth (u i)) :
      IsFiniteMeasure (∑ i, pushMoments F (u i) (k i)) := by
    refine ⟨?_⟩
    rw [sum_apply]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    have hfin := density_integrable F hF (u i) (hu i).1 (hu i).2.1 (hu i).2.2 hdecay (k i)
    unfold pushMoments
    exact measure_lt_top _ _
  have hμ : IsFiniteMeasure μ := hfinite wpos hwp
  have hν : IsFiniteMeasure ν := hfinite wneg hwn
  have hscale (q : Vec n) (hq : ∀ j, 0 < q j) (i : ι) :
      (∏ j, (q j)⁻¹ ^ k i j) = (∏ j, (q j)⁻¹ ^ M) * (∏ j, q j ^ α i j) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have hi : (q j)⁻¹ ^ α i j * q j ^ α i j = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (hq j).ne', one_pow]
    calc
      _ = (q j)⁻¹ ^ k i j * ((q j)⁻¹ ^ α i j * q j ^ α i j) := by rw [hi, mul_one]
      _ = _ := by rw [← mul_assoc, ← pow_add, show k i j + α i j = M from Nat.sub_add_cancel (hM i j)]
  have hm (q : Vec n) (hq : ∀ j, 0 < q j) (i : ι) :
      (∫ x, wpos i x * ∏ j, (F x j : ℝ) ^ q j) -
        (∫ x, wneg i x * ∏ j, (F x j : ℝ) ^ q j) =
      ∫ x, w i x * ∏ j, (F x j : ℝ) ^ q j := by
    rw [← integral_sub (integrable_unit_weight F hF _ (hwp i).1 (hwp i).2.2 hdecay q hq)
      (integrable_unit_weight F hF _ (hwn i).1 (hwn i).2.2 hdecay q hq)]
    congr 1
    funext x
    rw [← sub_mul]
    unfold wpos wneg
    congr 1
    by_cases hx : 0 ≤ w i x
    · rw [max_eq_left hx, max_eq_right (by linarith : - w i x ≤ 0), sub_zero]
    · rw [max_eq_right (le_of_not_ge hx), max_eq_left (by linarith : 0 ≤ -w i x),
        zero_sub, neg_neg]
  have hmoment (q : Vec n) (hq : ∀ j, 0 < q j) :
      (∫ y, coordinatePower q y ∂μ) - (∫ y, coordinatePower q y ∂ν) =
      (∏ j, (q j)⁻¹ ^ M) *
        (∑ i, (∏ j, q j ^ α i j) * ∫ x, w i x * ∏ j, (F x j : ℝ) ^ q j) := by
    let mp i := moment_formula F hF hdecay (wpos i) (hwp i).1 (hwp i).2.1 (hwp i).2.2 (k i) q hq
    let mn i := moment_formula F hF hdecay (wneg i) (hwn i).1 (hwn i).2.1 (hwn i).2.2 (k i) q hq
    dsimp [μ, ν]
    rw [integral_finsetSum_measure (fun i _ => (mp i).1),
      integral_finsetSum_measure (fun i _ => (mn i).1), ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(mp i).2, (mn i).2, ← sub_mul, hm q hq i, hscale q hq i]
    ring
  have heq : μ = ν := by
    apply measure_eq_of_monomial_moments
    intro l
    let q : Vec n := fun j => ((l j + 1 : ℕ) : ℝ)
    have hq (j : Fin n) : 0 < q j := by dsimp [q]; positivity
    have hpw : coordinatePower q = fun y : Cube n => ∏ j, (y j : ℝ) ^ l j := by
      funext y
      unfold coordinatePower
      apply Finset.prod_congr rfl
      intro j _
      have hs : q j - 1 = (l j : ℝ) := by simp [q]
      rw [hs, Real.rpow_natCast]
    apply sub_eq_zero.mp
    rw [← hpw, hmoment q hq, hzero (fun j => l j + 1) (fun j => Nat.zero_lt_succ _), mul_zero]
  have hh := hmoment p hp
  rw [heq, sub_self] at hh
  have hfac : 0 < ∏ j, (p j)⁻¹ ^ M :=
    Finset.prod_pos fun j _ => pow_pos (inv_pos.mpr (hp j)) _
  exact (mul_eq_zero.mp hh.symm).resolve_left hfac.ne'

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.expand_integral {d n : ℕ} (F : Vec d → Cube n) (hF : Measurable F)
    (hdecay : RapidDecrease (fun x => ∏ j, (F x j : ℝ)))
    (G : Vec n → Vec d → ℝ) (S : Finset (Fin n → ℕ))
    (w : (Fin n → ℕ) → Vec d → ℝ)
    (hw : ∀ α ∈ S, Measurable (w α) ∧ PolynomialGrowth (w α))
    (hG : ∀ p x, G p x = ∑ α ∈ S, w α x * ∏ j, p j ^ α j) (p : Vec n)
    (hp : ∀ j, 0 < p j) :
    weightedIntegral (fun j x => (F x j : ℝ)) G p =
      ∑ α ∈ S, (∏ j, p j ^ α j) * ∫ x, w α x * ∏ j, (F x j : ℝ) ^ p j := by
  calc
    _ = ∫ x, ∑ α ∈ S, (∏ j, p j ^ α j) * (w α x * ∏ j, (F x j : ℝ) ^ p j) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      change G p x * (∏ j, (F x j : ℝ) ^ p j) = _
      rw [hG, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [integral_finsetSum S (fun α hα =>
        (integrable_unit_weight F hF (w α) (hw α hα).1 (hw α hα).2 hdecay p hp).const_mul _)]
      simp_rw [integral_const_mul]

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
theorem KakeyaPolynomialReadback.proveLemma82 : lemma82 := by
  classical
  intro d n F G₁ G₂ hF hdecay hG₁ hG₂ hnat p hp
  choose B hB using fun j => (hF j).2.2
  let b j := max 1 (B j)
  have hb (j : Fin n) : 0 < b j := zero_lt_one.trans_le (le_max_left _ _)
  let F₀ (x : Vec d) (j : Fin n) : unitInterval :=
    ⟨F j x / b j, div_nonneg ((hF j).2.1 x) (hb j).le,
      (div_le_one (hb j)).2 ((hB j x).trans (le_max_right _ _))⟩
  have hF₀ : Measurable F₀ := measurable_pi_iff.2 fun j =>
    ((hF j).1.div_const _).subtype_mk
  have hrep (j : Fin n) (x : Vec d) : b j * (F₀ x j : ℝ) = F j x := by
    change b j * (F j x / b j) = F j x
    rw [mul_comm, div_mul_cancel₀ _ (hb j).ne']
  have hnorm (x : Vec d) :
      (∏ j, (F₀ x j : ℝ)) = (∏ j, 1 / b j) * ∏ j, F j x := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by
      change F j x / b j = _
      ring
  have hd₀ : RapidDecrease (fun x => ∏ j, (F₀ x j : ℝ)) := by
    intro N
    obtain ⟨C, hC, hcn⟩ := hdecay N
    have hbprod : 0 ≤ ∏ j, 1 / b j := Finset.prod_nonneg fun j _ => one_div_nonneg.mpr (hb j).le
    refine ⟨(∏ j, 1 / b j) * C, mul_nonneg hbprod hC, fun x => ?_⟩
    change |∏ j, (F₀ x j : ℝ)| ≤ _
    rw [hnorm x, abs_mul, abs_of_nonneg hbprod, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcn x) hbprod
  have hscale (G : Vec n → Vec d → ℝ) (q : Vec n) :
      weightedIntegral F G q = (∏ j, b j ^ q j) *
        weightedIntegral (fun j x => (F₀ x j : ℝ)) G q := by
    rw [weightedIntegral, weightedIntegral, ← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change G q x * (∏ j, F j x ^ q j) =
      (∏ j, b j ^ q j) * (G q x * ∏ j, (F₀ x j : ℝ) ^ q j)
    rw [mul_left_comm (∏ j, b j ^ q j), ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [← Real.mul_rpow (hb j).le (F₀ x j).2.1, hrep j x]
  have hbp (q : Vec n) : 0 < ∏ j, b j ^ q j :=
    Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hb j) _
  have hzero (k : Fin n → ℕ) :
      weightedIntegral (fun j x => (F₀ x j : ℝ)) G₁ (fun j => k j) =
      weightedIntegral (fun j x => (F₀ x j : ℝ)) G₂ (fun j => k j) := by
    have h := hnat k
    rw [hscale G₁, hscale G₂] at h
    exact mul_left_cancel₀ (hbp _).ne' h
  obtain ⟨S₁,w₁,hw₁,he₁⟩ := hG₁
  obtain ⟨S₂,w₂,hw₂,he₂⟩ := hG₂
  let α : S₁ ⊕ S₂ → Fin n → ℕ := Sum.elim Subtype.val Subtype.val
  let w : S₁ ⊕ S₂ → Vec d → ℝ := Sum.elim (fun t => w₁ t) (fun t x => -w₂ t x)
  have hw (i : S₁ ⊕ S₂) : Measurable (w i) ∧ PolynomialGrowth (w i) := by
    cases i with
    | inl t => exact hw₁ t t.2
    | inr t =>
      obtain ⟨hm, C, hC, N, hN⟩ := hw₂ t t.2
      exact ⟨hm.neg, C, hC, N, fun x => by simpa [w] using hN x⟩
  have hdifference (q : Vec n) (hq : ∀ j, 0 < q j) :
      (∑ i, (∏ j, q j ^ α i j) * ∫ x, w i x * ∏ j, (F₀ x j : ℝ) ^ q j) =
        weightedIntegral (fun j x => (F₀ x j : ℝ)) G₁ q -
          weightedIntegral (fun j x => (F₀ x j : ℝ)) G₂ q := by
    rw [expand_integral F₀ hF₀ hd₀ G₁ S₁ w₁ hw₁ he₁ q hq,
      expand_integral F₀ hF₀ hd₀ G₂ S₂ w₂ hw₂ he₂ q hq, Fintype.sum_sum_type]
    simp only [α, w, Sum.elim_inl, Sum.elim_inr, neg_mul, integral_neg, mul_neg, Finset.sum_neg_distrib,
      sub_eq_add_neg]
    rw [Finset.sum_coe_sort S₁ (fun a => (∏ j, q j ^ a j) *
        ∫ x, w₁ a x * ∏ j, (F₀ x j : ℝ) ^ q j),
      Finset.sum_coe_sort S₂ (fun a => (∏ j, q j ^ a j) *
        ∫ x, w₂ a x * ∏ j, (F₀ x j : ℝ) ^ q j)]
  have hz (k : Fin n → ℕ) (hk : ∀ j, 0 < k j) :
      (∑ i, (∏ j, (k j : ℝ) ^ α i j) * ∫ x, w i x * ∏ j, (F₀ x j : ℝ) ^ (k j : ℝ)) = 0 := by
    rw [hdifference (fun j => k j) (fun j => by exact_mod_cast hk j), hzero k, sub_self]
  have hfinal := extrapolate_normalized α w hw F₀ hF₀ hd₀ hz p hp
  rw [hdifference p hp] at hfinal
  rw [hscale G₁, hscale G₂, sub_eq_zero.mp hfinal]




open KakeyaGaussianReadback in
open scoped Matrix BigOperators in
def KakeyaGaussianReadback.bilin {d : ℕ} (A : SqMat d) (x y : Vec d) : ℝ := x ⬝ᵥ (A *ᵥ y)

open KakeyaGaussianReadback in
open scoped Matrix BigOperators in
theorem KakeyaGaussianReadback.bilin_comm {d : ℕ} {A : SqMat d} (hA : A.IsHermitian) (x y : Vec d) :
    bilin A x y = bilin A y x := by
  simpa [bilin] using hA.star_dotProduct_mulVec_comm x y

open KakeyaGaussianReadback in
open scoped Matrix BigOperators in
theorem KakeyaGaussianReadback.quad_sub_smul {d : ℕ} {A : SqMat d} (hA : A.IsHermitian)
    (x y : Vec d) (t : ℝ) :
    quad A (x - t • y) = quad A x - 2 * t * bilin A x y + t^2 * quad A y := by
  simp only [quad, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hc := bilin_comm hA x y
  unfold bilin at hc
  rw [← hc]
  unfold bilin
  ring

open KakeyaGaussianReadback in
open scoped Matrix BigOperators in
theorem KakeyaGaussianReadback.sum_bilin {d : ℕ} {ι : Type*} [Fintype ι] (A : ι → SqMat d) (x y : Vec d) :
    (∑ j, bilin (A j) x y) = bilin (∑ j, A j) x y := by
  rw [bilin, Matrix.sum_mulVec, dotProduct_sum]
  rfl

open KakeyaGaussianReadback in
open scoped Matrix BigOperators in
theorem KakeyaGaussianReadback.sum_quad {d : ℕ} {ι : Type*} [Fintype ι] (A : ι → SqMat d) (x : Vec d) :
    (∑ j, quad (A j) x) = quad (∑ j, A j) x :=
  sum_bilin A x x

open KakeyaGaussianReadback in
open scoped Matrix BigOperators in
noncomputable def KakeyaGaussianReadback.meanVelocity {d : ℕ} {ι : Type*} [Fintype ι] (A : ι → SqMat d)
    (v : ι → Vec d) : Vec d :=
  (∑ j, A j)⁻¹ *ᵥ (∑ j, A j *ᵥ v j)

open KakeyaGaussianReadback in
open scoped Matrix BigOperators in
noncomputable def KakeyaGaussianReadback.velocityVariance {d : ℕ} {ι : Type*} [Fintype ι] (A : ι → SqMat d)
    (v : ι → Vec d) : ℝ :=
  (∑ j, quad (A j) (v j)) - quad (∑ j, A j) (meanVelocity A v)

open KakeyaGaussianReadback in
open scoped Matrix BigOperators in
theorem KakeyaGaussianReadback.sum_mulVec_mean {d : ℕ} {ι : Type*} [Fintype ι] (A : ι → SqMat d)
    (v : ι → Vec d) (hdet : (∑ j, A j).det ≠ 0) :
    (∑ j, A j) *ᵥ meanVelocity A v = ∑ j, A j *ᵥ v j := by
  rw [meanVelocity, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
    Matrix.one_mulVec]

open KakeyaGaussianReadback in
open scoped Matrix BigOperators in
theorem KakeyaGaussianReadback.gaussian_completion_of_square {d : ℕ} {ι : Type*} [Fintype ι]
    (A : ι → SqMat d) (v : ι → Vec d) (hA : ∀ j, (A j).PosSemidef)
    (hdet : (∑ j, A j).det ≠ 0) (x : Vec d) (t : ℝ) :
    (∑ j, quad (A j) (x - t • v j)) =
      quad (∑ j, A j) (x - t • meanVelocity A v) + velocityVariance A v * t^2 := by
  have hs : (∑ j, A j).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ (fun j _ => hA j)
  have hcross : (∑ j, bilin (A j) x (v j)) = bilin (∑ j, A j) x (meanVelocity A v) := by
    unfold bilin
    rw [sum_mulVec_mean A v hdet, dotProduct_sum]
  simp_rw [quad_sub_smul (hA _).isHermitian]
  rw [quad_sub_smul hs.isHermitian, velocityVariance, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_quad, hcross]
  ring

open KakeyaGaussianReadback in
open scoped Matrix BigOperators in
theorem KakeyaGaussianReadback.gaussian_variance_nonnegative {d : ℕ} {ι : Type*} [Fintype ι]
    (A : ι → SqMat d) (v : ι → Vec d) (hA : ∀ j, (A j).PosSemidef)
    (hdet : (∑ j, A j).det ≠ 0) : 0 ≤ velocityVariance A v := by
  have he := gaussian_completion_of_square A v hA hdet (meanVelocity A v) 1
  have hn : 0 ≤ ∑ j, quad (A j) (meanVelocity A v - (1 : ℝ) • v j) := by
    apply Finset.sum_nonneg
    intro j _
    simpa [quad] using (hA j).dotProduct_mulVec_nonneg (meanVelocity A v - (1 : ℝ) • v j)
  rw [he, one_smul, sub_self] at hn
  simpa [quad] using hn

open KakeyaGaussianReadback in
open scoped Matrix BigOperators in
theorem KakeyaGaussianReadback.gaussian_matrix_gap_posSemidef {d : ℕ} {A B : SqMat d}
    (hA : A.PosSemidef) (hB : B.PosDef) (hGap : (B - A).PosSemidef) :
    (A - A * B⁻¹ * A).PosSemidef := by
  have hherm : (A * B⁻¹ * A).IsHermitian := by
    have h := Matrix.isHermitian_conjTranspose_mul_mul A hB.isHermitian.inv
    rwa [hA.isHermitian.eq] at h
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA.isHermitian.sub hherm)
  intro x
  let z := B⁻¹ *ᵥ (A *ᵥ x)
  have hz : B *ᵥ z = A *ᵥ x := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB.det_pos.ne'),
      Matrix.one_mulVec]
  have he : star x ⬝ᵥ ((A - A * B⁻¹ * A) *ᵥ x) = quad A (x-z) + quad (B-A) z := by
    have hc : bilin A x z = quad B z := by
      rw [bilin_comm hA.isHermitian x z, bilin, ← hz]
      rfl
    have hsub : quad (B-A) z = quad B z - quad A z := by
      simp [quad, Matrix.sub_mulVec, dotProduct_sub]
    rw [hsub, show x-z = x - (1:ℝ) • z by simp, quad_sub_smul hA.isHermitian, hc]
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec]
    change quad A x - bilin A x z = _
    rw [hc]
    ring
  rw [he]
  exact add_nonneg (by simpa [quad] using hA.dotProduct_mulVec_nonneg (x-z))
    (by simpa [quad] using hGap.dotProduct_mulVec_nonneg z)




open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal Matrix BigOperators in
abbrev KakeyaGaussianReadback.SampleIndices {n : ℕ} (m : Fin n → ℕ) := Σ i : Fin n, Fin (m i)
open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal Matrix BigOperators in
abbrev KakeyaGaussianReadback.SampleValues (d : ℕ) {n : ℕ} (m : Fin n → ℕ) :=
  (j : Fin n) → Fin (m j) → Vec d

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal Matrix BigOperators in
noncomputable def KakeyaGaussianReadback.samplesMeasure {d n : ℕ} (μ : Fin n → Measure (Vec d))
    (m : Fin n → ℕ) : Measure (SampleValues d m) :=
  Measure.pi fun j => Measure.pi (fun _ : Fin (m j) => μ j)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal Matrix BigOperators in
noncomputable def KakeyaGaussianReadback.sampleProduct {d n : ℕ} (A : Fin n → SqMat d)
    (m : Fin n → ℕ) (t : ℝ) (x : Vec d) (v : SampleValues d m) : ℝ :=
  ∏ j : Fin n, ∏ k : Fin (m j), gaussian (A j) t x (v j k)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal Matrix BigOperators in
theorem KakeyaGaussianReadback.gaussian_continuous {d : ℕ} (A : SqMat d) (t : ℝ) :
    Continuous (fun xv : Vec d × Vec d => gaussian A t xv.1 xv.2) := by
  unfold gaussian quad Matrix.mulVec dotProduct
  fun_prop

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal Matrix BigOperators in
theorem KakeyaGaussianReadback.gaussian_integrable {d : ℕ} (A : SqMat d) (hA : A.PosSemidef)
    (t : ℝ) (x : Vec d) (μ : Measure (Vec d)) [IsFiniteMeasure μ] :
    Integrable (gaussian A t x) μ := by
  have hpair : Continuous (fun v : Vec d => (x, v)) :=
    (continuous_const : Continuous (fun _ : Vec d => x)).prodMk continuous_id
  have hc' : Continuous ((fun z : Vec d × Vec d => gaussian A t z.1 z.2) ∘
      (fun v : Vec d => (x, v))) := (gaussian_continuous A t).comp hpair
  have hc : Continuous (gaussian A t x) := hc'
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  change ‖Real.exp (-Real.pi * quad A (x - t • v))‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
    (by simpa [quad] using hA.dotProduct_mulVec_nonneg (x - t • v))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal Matrix BigOperators in
set_option maxHeartbeats 1000000 in
theorem KakeyaGaussianReadback.sample_integrable {d n : ℕ} (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) (m : Fin n → ℕ)
    (hA : ∀ j, (A j).PosSemidef) [∀ j, IsFiniteMeasure (μ j)] (t : ℝ) (x : Vec d) :
    Integrable (sampleProduct A m t x) (samplesMeasure μ m) := by
  let f (j : Fin n) (v : Fin (m j) → Vec d) := ∏ i, gaussian (A j) t x (v i)
  have hi (j : Fin n) : Integrable (f j) (Measure.pi (fun _ : Fin (m j) => μ j)) :=
    Integrable.fintype_prod (f := fun _ : Fin (m j) => gaussian (A j) t x)
      (μ := fun _ : Fin (m j) => μ j)
      (fun _ => gaussian_integrable (A j) (hA j) t x (μ j))
  exact Integrable.fintype_prod_dep (f := f) hi

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal Matrix BigOperators in
theorem KakeyaGaussianReadback.sample_product_expansion {d n : ℕ} (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) (m : Fin n → ℕ)
    [∀ j, IsFiniteMeasure (μ j)] (t : ℝ) (x : Vec d) :
    (∫ v, sampleProduct A m t x v ∂samplesMeasure μ m) =
      ∏ j, fixedGaussian (A j) (μ j) t x ^ m j := by
  unfold samplesMeasure sampleProduct
  rw [integral_fintype_prod_eq_prod
    (fun j (v : Fin (m j) → Vec d) => ∏ i, gaussian (A j) t x (v i))]
  apply Finset.prod_congr rfl
  intro j _
  rw [integral_fintype_prod_eq_pow (gaussian (A j) t x), Fintype.card_fin, fixedGaussian]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal Matrix BigOperators in
theorem KakeyaGaussianReadback.weighted_sample_matrix {d n : ℕ} (A : Fin n → SqMat d) (m : Fin n → ℕ) :
    (∑ j : SampleIndices m, A j.1) = weighted A (fun j => (m j : ℝ)) := by
  simp [SampleIndices, Fintype.sum_sigma, weighted, Finset.sum_const, Nat.cast_smul_eq_nsmul]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal Matrix BigOperators in
theorem KakeyaGaussianReadback.sample_kernel_form {d n : ℕ} (A : Fin n → SqMat d) (m : Fin n → ℕ)
    (hA : ∀ j, (A j).PosSemidef) (hdet : (weighted A (fun j => (m j : ℝ))).det ≠ 0)
    (t : ℝ) (x : Vec d) (v : SampleValues d m) :
    sampleProduct A m t x v =
      Real.exp (-Real.pi * quad (weighted A (fun j => (m j : ℝ)))
        (x - t • meanVelocity (fun j : SampleIndices m => A j.1) (fun j => v j.1 j.2))) *
      Real.exp (-Real.pi * velocityVariance (fun j : SampleIndices m => A j.1)
        (fun j => v j.1 j.2) * t^2) := by
  have h := gaussian_completion_of_square (fun j : SampleIndices m => A j.1)
    (fun j => v j.1 j.2) (fun j => hA j.1) (by rwa [weighted_sample_matrix]) x t
  rw [weighted_sample_matrix] at h
  unfold sampleProduct
  simp_rw [gaussian]
  rw [← Fintype.prod_sigma
    (fun j : SampleIndices m => Real.exp (-Real.pi * quad (A j.1) (x - t • v j.1 j.2)))]
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, h]
  congr 1
  ring

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal Matrix BigOperators in
set_option maxHeartbeats 1500000 in
theorem KakeyaGaussianReadback.fixed_integer_exponents {d n : ℕ} (A : Fin n → SqMat d) (μ : Fin n → Measure (Vec d))
    (m : Fin n → ℕ) (hA : ∀ j, (A j).PosSemidef) [∀ j, IsFiniteMeasure (μ j)]
    (hdet : (weighted A (fun j => (m j : ℝ))).det ≠ 0) :
    AntitoneOn (QFixed A μ (fun j => (m j : ℝ))) (Set.Ici 0) := by
  let W := weighted A (fun j => (m j : ℝ))
  let C := ENNReal.ofReal (Real.sqrt (1 / W.det))
  have hFin : IsFiniteMeasure (samplesMeasure μ m) := by
    unfold samplesMeasure
    infer_instance
  have hpos : W.PosDef := by
    apply (Matrix.posSemidef_sum Finset.univ (fun j _ => (hA j).smul (Nat.cast_nonneg _))).posDef_iff_det_ne_zero.mpr
    exact hdet
  have hm (t : ℝ) : Measurable
      (fun xv : Vec d × SampleValues d m => ENNReal.ofReal (sampleProduct A m t xv.1 xv.2)) := by
    apply Measurable.ennreal_ofReal
    refine Finset.measurable_prod _ fun j _ => Finset.measurable_prod _ fun k _ => ?_
    have heval : Measurable (fun v : SampleValues d m => v j k) :=
      (measurable_pi_apply k).comp (measurable_pi_apply j)
    have hpair : Measurable (fun z : Vec d × SampleValues d m => (z.1, z.2 j k)) :=
      measurable_fst.prodMk (heval.comp measurable_snd)
    have hc : Measurable ((fun z : Vec d × Vec d => gaussian (A j) t z.1 z.2) ∘
        fun z : Vec d × SampleValues d m => (z.1, z.2 j k)) :=
      (gaussian_continuous (A j) t).measurable.comp hpair
    exact hc
  have hGaussianMeas : Measurable (fun x : Vec d => ENNReal.ofReal (Real.exp (-Real.pi * quad W x))) := by
    unfold quad dotProduct Matrix.mulVec
    fun_prop
  have he (t : ℝ) : QFixed A μ (fun j => (m j : ℝ)) t =
      ∫⁻ v : SampleValues d m, C *
        ENNReal.ofReal (Real.exp (-Real.pi * velocityVariance (fun j : SampleIndices m => A j.1)
          (fun j => v j.1 j.2) * t^2)) ∂samplesMeasure μ m := by
    have hEx (x : Vec d) : ENNReal.ofReal (∏ j, fixedGaussian (A j) (μ j) t x ^ (m j : ℝ)) =
        ∫⁻ v, ENNReal.ofReal (sampleProduct A m t x v) ∂samplesMeasure μ m := by
      simp_rw [Real.rpow_natCast]
      rw [← sample_product_expansion, ofReal_integral_eq_lintegral_ofReal (sample_integrable A μ m hA t x)]
      exact Filter.Eventually.of_forall fun v => Finset.prod_nonneg fun j _ =>
        Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
    unfold QFixed
    simp_rw [hEx]
    have hSwap := lintegral_lintegral_swap
      (μ := (volume : Measure (Vec d))) (ν := samplesMeasure μ m)
      (f := fun x v => ENNReal.ofReal (sampleProduct A m t x v)) (hm t).aemeasurable
    rw [hSwap]
    apply lintegral_congr
    intro v
    simp_rw [sample_kernel_form A m hA hdet t, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have hh : Measurable (fun x : Vec d => ENNReal.ofReal (Real.exp (-Real.pi * quad W
        (x - t • meanVelocity (fun j : SampleIndices m => A j.1) (fun j => v j.1 j.2))))) :=
      hGaussianMeas.comp (by fun_prop)
    rw [lintegral_mul_const _ hh,
      lintegral_sub_right_eq_self (μ := (volume : Measure (Vec d)))
        (fun x => ENNReal.ofReal (Real.exp (-Real.pi * quad W x))),
      gaussian_determinant W hpos]
  intro s hs t _ hst
  rw [he s, he t]
  apply lintegral_mono
  intro v
  have hvar := gaussian_variance_nonnegative (fun j : SampleIndices m => A j.1)
    (fun j => v j.1 j.2) (fun j => hA j.1) (by rwa [weighted_sample_matrix])
  have hsq := pow_le_pow_left₀ hs hst 2
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hsq (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hvar)))) C




open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
noncomputable def KakeyaGaussianReadback.gaussianTimeDerivative {d : ℕ} (A : SqMat d) (x : Vec d) (t : ℝ)
    (v : Vec d) : ℝ :=
  2 * Real.pi * (bilin A x v - t * quad A v) * gaussian A t x v

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
theorem KakeyaGaussianReadback.gaussian_time_derivative {d : ℕ} (A : SqMat d) (hA : A.IsHermitian)
    (x v : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => gaussian A s x v) (gaussianTimeDerivative A x t v) t := by
  have hx : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have hpoly : HasDerivAt
      (fun s : ℝ => quad A x - (2 * bilin A x v) * s + quad A v * s ^ 2)
      (-(2 * bilin A x v) + quad A v * (2 * t)) t := by
    convert (((hasDerivAt_const t (quad A x)).sub (hx.const_mul (2 * bilin A x v))).add
      ((hx.pow 2).const_mul (quad A v))) using 1; ring
  have hg : (fun s : ℝ => gaussian A s x v) =
      fun s : ℝ => Real.exp (-Real.pi * (quad A x - (2 * bilin A x v) * s + quad A v * s ^ 2)) := by
    funext s
    rw [gaussian, quad_sub_smul hA]
    congr 1
    ring
  rw [hg]
  convert (hpoly.const_mul (-Real.pi)).exp using 1
  rw [gaussianTimeDerivative, show gaussian A t x v =
    Real.exp (-Real.pi * (quad A x - (2 * bilin A x v) * t + quad A v * t ^ 2)) from congrFun hg t]
  ring

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
theorem KakeyaGaussianReadback.fixedGaussian_time_derivative {d : ℕ} (A : SqMat d) (hA : A.PosSemidef)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hμ : CompactlyCarried μ)
    (x : Vec d) (t : ℝ) :
    Integrable (gaussianTimeDerivative A x t) μ ∧
      HasDerivAt (fun s : ℝ => fixedGaussian A μ s x)
        (∫ v, gaussianTimeDerivative A x t v ∂μ) t := by
  obtain ⟨K, hK, hμK⟩ := hμ
  have ha : ∀ᵐ v ∂μ, v ∈ K := by
    rw [ae_iff]
    exact hμK
  have hc : Continuous (fun z : ℝ × Vec d => gaussianTimeDerivative A x z.1 z.2) := by
    unfold gaussianTimeDerivative gaussian bilin quad Matrix.mulVec dotProduct
    fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t (1 : ℝ)).prod hK).exists_bound_of_continuousOn
    hc.continuousOn
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (gaussian A s x) μ :=
    Filter.Eventually.of_forall fun s =>
      (gaussian_integrable A hA s x μ).aestronglyMeasurable
  have hd_meas : AEStronglyMeasurable (gaussianTimeDerivative A x t) μ :=
    (hc.comp ((continuous_const : Continuous (fun _ : Vec d => t)).prodMk continuous_id)).aestronglyMeasurable
  have hb : ∀ᵐ v ∂μ, ∀ s ∈ Metric.closedBall t 1,
      ‖gaussianTimeDerivative A x s v‖ ≤ C :=
    ha.mono fun v hv s hs => hC (s, v) ⟨hs, hv⟩
  have hdiff : ∀ᵐ v ∂μ, ∀ s ∈ Metric.closedBall t 1,
      HasDerivAt (fun u => gaussian A u x v) (gaussianTimeDerivative A x s v) s :=
    Filter.Eventually.of_forall fun v s _ => gaussian_time_derivative A hA.isHermitian x v s
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds t (by norm_num)) hF_meas (gaussian_integrable A hA t x μ)
    hd_meas hb (integrable_const C) hdiff

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
theorem KakeyaGaussianReadback.fixedGaussian_pos {d : ℕ} (A : SqMat d) (hA : A.PosSemidef)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (x : Vec d) (t : ℝ) : 0 < fixedGaussian A μ t x := by
  unfold fixedGaussian
  apply (integral_pos_iff_support_of_nonneg (f := gaussian A t x) (fun _ => Real.exp_nonneg _)
    (gaussian_integrable A hA t x μ)).2
  have hs : Function.support (gaussian A t x) = Set.univ := by
    ext v
    simp [gaussian, Function.mem_support]
  rw [hs]
  exact pos_iff_ne_zero.2 (fun h => hμ (Measure.measure_univ_eq_zero.mp h))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
theorem KakeyaGaussianReadback.fixed_product_time_derivative {d n : ℕ} (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) [∀ j, IsFiniteMeasure (μ j)] (p : Fin n → ℝ)
    (hA : ∀ j, (A j).PosSemidef) (hμK : ∀ j, CompactlyCarried (μ j))
    (hμ : ∀ j, μ j ≠ 0) (x : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∏ j, fixedGaussian (A j) (μ j) s x ^ p j)
      (∑ j, (p j * (fixedGaussian (A j) (μ j) t x) ^ (p j - 1) *
        (∫ v, gaussianTimeDerivative (A j) x t v ∂μ j)) *
        ∏ k ∈ Finset.univ.erase j, fixedGaussian (A k) (μ k) t x ^ p k) t := by
  have hj (j : Fin n) : HasDerivAt (fun s => fixedGaussian (A j) (μ j) s x ^ p j)
      (p j * (fixedGaussian (A j) (μ j) t x) ^ (p j - 1) *
        (∫ v, gaussianTimeDerivative (A j) x t v ∂μ j)) t := by
    have h := (fixedGaussian_time_derivative (A j) (hA j) (μ j) (hμK j) x t).2.rpow_const
      (p := p j) (Or.inl (fixedGaussian_pos (A j) (hA j) (μ j) (hμ j) x t).ne')
    convert h using 1; ring
  simpa only [smul_eq_mul, mul_comm] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) fun j _ => hj j)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
set_option maxHeartbeats 800000 in
theorem KakeyaGaussianReadback.integral_directional_derivative_zero {d : ℕ} (f D bound : Vec d → ℝ) (v : Vec d)
    (hf : Measurable f) (hD : Measurable D) (hfint : Integrable f) (hbint : Integrable bound)
    (hbound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.closedBall (0 : ℝ) 1, ‖D (x + s • v)‖ ≤ bound x)
    (hderiv : ∀ (x : Vec d) (s : ℝ),
      HasDerivAt (fun (u : ℝ) => f (x + u • v)) (D (x + s • v)) s) :
    ∫ x, D x = 0 := by
  have hmeas :
      ∀ᶠ s : ℝ in 𝓝 0, AEStronglyMeasurable (fun x : Vec d => f (x + s • v)) volume :=
    Filter.Eventually.of_forall fun s => by
      have htrans : Measurable (fun x : Vec d => x + s • v) := measurable_id.add measurable_const
      exact (hf.comp htrans).aestronglyMeasurable
  have hint : Integrable (fun x : Vec d => f (x + (0 : ℝ) • v)) := by simpa using hfint
  have hdm : AEStronglyMeasurable (fun x : Vec d => D (x + (0 : ℝ) • v)) volume := by
    simpa using hD.aestronglyMeasurable
  have h :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)) hmeas hint hdm
      hbound hbint (Filter.Eventually.of_forall fun x s _ => hderiv x s)).2
  have hconstant :
      (fun s : ℝ => ∫ x : Vec d, f (x + s • v)) = fun _ => ∫ x, f x := by
    funext s
    exact integral_add_right_eq_self (μ := (volume : Measure (Vec d))) f (s • v)
  rw [hconstant] at h
  simpa using h.unique (hasDerivAt_const (0 : ℝ) (∫ x, f x))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
noncomputable def KakeyaGaussianReadback.gaussianTilt {d : ℕ} (A : SqMat d) (μ : Measure (Vec d)) (t : ℝ)
    (x : Vec d) : Measure (Vec d) :=
  μ.withDensity (fun v => ENNReal.ofReal (gaussian A t x v / fixedGaussian A μ t x))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
noncomputable def KakeyaGaussianReadback.tiltedMean {d : ℕ} (A : SqMat d) (μ : Measure (Vec d)) (t : ℝ)
    (x : Vec d) : Vec d :=
  ∫ v, v ∂gaussianTilt A μ t x

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
noncomputable def KakeyaGaussianReadback.gaussianDissipation {d n : ℕ} (A : Fin n → SqMat d) (μ : Fin n → Measure (Vec d))
    (p : Fin n → ℝ) (t : ℝ) (x : Vec d) : ℝ :=
  let W := weighted A p
  let m (j : Fin n) := tiltedMean (A j) (μ j) t x
  (∑ j, p j * ∫ v, quad (A j - A j * W⁻¹ * A j) (v - m j) ∂gaussianTilt (A j) (μ j) t x) +
    velocityVariance (fun j => p j • A j) m

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
theorem KakeyaGaussianReadback.gaussian_dissipation_nonnegative {d n : ℕ} (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) (p : Fin n → ℝ) (h : FixedAssumptions A μ p)
    (t : ℝ) (x : Vec d) : 0 ≤ gaussianDissipation A μ p t x := by
  have hj (j : Fin n) : (p j • A j).PosSemidef := (h.1 j).1.smul (h.1 j).2.2.2.le
  have hW : (weighted A p).PosDef :=
    (Matrix.posSemidef_sum Finset.univ fun j _ => hj j).posDef_iff_det_ne_zero.mpr h.2.1
  unfold gaussianDissipation
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (h.1 j).2.2.2.le
    apply integral_nonneg
    intro v
    change (0 : ℝ) ≤ quad (A j - A j * (weighted A p)⁻¹ * A j)
      (v - tiltedMean (A j) (μ j) t x)
    simpa only [quad, star_trivial] using
      (gaussian_matrix_gap_posSemidef (h.1 j).1 hW (h.2.2 j)).dotProduct_mulVec_nonneg
        (v - tiltedMean (A j) (μ j) t x)
  · exact gaussian_variance_nonnegative _ _ hj h.2.1

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
noncomputable def KakeyaGaussianReadback.fixedMoment {d : ℕ} (A : SqMat d) (μ : Measure (Vec d))
    (g : Vec d → ℝ) (t : ℝ) (x : Vec d) : ℝ :=
  ∫ v, g v * gaussian A t x v ∂μ

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
theorem KakeyaGaussianReadback.spatial_gaussian_fderiv {d : ℕ} (A : SqMat d) (hA : A.IsHermitian)
    (x e v : Vec d) (t s : ℝ) :
    HasDerivAt (fun r : ℝ => gaussian A t (x + r • e) v)
      (-2 * Real.pi * bilin A (x + s • e - t • v) e * gaussian A t (x + s • e) v) s := by
  let a := x - t • v
  have hp (r : ℝ) : quad A (x + r • e - t • v) =
      quad A a + (2 * bilin A a e) * r + quad A e * r^2 := by
    have he : x + r • e - t • v = a - (-r) • e := by
      dsimp [a]
      simp only [neg_smul, sub_neg_eq_add]
      abel
    rw [he, quad_sub_smul hA]
    ring
  have h : HasDerivAt
      (fun r : ℝ => quad A a + (2 * bilin A a e) * r + quad A e * r^2)
      (2 * bilin A a e + quad A e * (2 * s)) s := by
    have hi : HasDerivAt (fun r : ℝ => r) 1 s := hasDerivAt_id s
    convert ((hasDerivAt_const s (quad A a)).add (hi.const_mul (2 * bilin A a e))).add
      ((hi.pow 2).const_mul (quad A e)) using 1; ring
  have hb : bilin A (x + s • e - t • v) e = bilin A a e + s * quad A e := by
    have he : x + s • e - t • v = a + s • e := by dsimp [a]; abel
    rw [he]
    simp [bilin, quad, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hg : (fun r : ℝ => gaussian A t (x + r • e) v) =
      fun r : ℝ => Real.exp (-Real.pi * (quad A a + (2 * bilin A a e) * r + quad A e * r^2)) := by
    funext r
    rw [gaussian, hp]
  rw [hg, hb, congrFun hg s]
  convert (h.const_mul (-Real.pi)).exp using 1; ring

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
set_option maxHeartbeats 800000 in
theorem KakeyaGaussianReadback.fixedMoment_directional_derivative {d : ℕ} (A : SqMat d) (hA : A.IsHermitian)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hμ : CompactlyCarried μ)
    (g : Vec d → ℝ) (hg : Continuous g) (x e : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fixedMoment A μ g t (x + s • e))
      (∫ v, g v * (-2 * Real.pi * bilin A (x - t • v) e * gaussian A t x v) ∂μ) (0 : ℝ) := by
  obtain ⟨K,hK,hμK⟩ := hμ
  have hae : ∀ᵐ v ∂μ, v ∈ K := by rwa [ae_iff]
  let F (s : ℝ) (v : Vec d) := g v * gaussian A t (x + s • e) v
  let D (s : ℝ) (v : Vec d) :=
    g v * (-2 * Real.pi * bilin A (x + s • e - t • v) e * gaussian A t (x + s • e) v)
  have hF (s : ℝ) : Continuous (F s) := by
    have hpair : Continuous (fun v : Vec d => (x + s • e, v)) :=
      (continuous_const : Continuous (fun _ : Vec d => x + s • e)).prodMk continuous_id
    have hcomp : Continuous ((fun z : Vec d × Vec d => gaussian A t z.1 z.2) ∘
        (fun v : Vec d => (x + s • e, v))) :=
      (gaussian_continuous A t).comp hpair
    exact hg.mul hcomp
  have hd : Continuous (fun z : ℝ × Vec d => D z.1 z.2) := by
    unfold D gaussian bilin quad Matrix.mulVec dotProduct
    fun_prop
  obtain ⟨CF, hCF⟩ := hK.exists_bound_of_continuousOn (hF 0).continuousOn
  obtain ⟨CD, hCD⟩ := ((isCompact_closedBall (0 : ℝ) (1 : ℝ)).prod hK).exists_bound_of_continuousOn
    hd.continuousOn
  have hIF : Integrable (F 0) μ :=
    (integrable_const CF).mono' (hF 0).aestronglyMeasurable (hae.mono hCF)
  have hID : ∀ᵐ v ∂μ, ∀ s ∈ Metric.closedBall (0 : ℝ) 1, ‖D s v‖ ≤ CD :=
    hae.mono fun v hv s hs => hCD (s,v) ⟨hs,hv⟩
  have hDD : ∀ᵐ v ∂μ, ∀ s ∈ Metric.closedBall (0 : ℝ) 1, HasDerivAt (F · v) (D s v) s :=
    Filter.Eventually.of_forall fun v s _ => (spatial_gaussian_fderiv A hA x e v t s).const_mul _
  have hDM : AEStronglyMeasurable (D 0) μ := by
    have hpair : Continuous (fun v : Vec d => ((0 : ℝ), v)) := continuous_const.prodMk continuous_id
    have hh := hd.comp hpair
    exact hh.aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num)) (Filter.Eventually.of_forall fun s =>
      (hF s).aestronglyMeasurable) hIF hDM hID (integrable_const CD) hDD).2
  simpa [F, D, fixedMoment] using h

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
noncomputable def KakeyaGaussianReadback.normalizedMoment {d : ℕ} (A : SqMat d) (μ : Measure (Vec d))
    (g : Vec d → ℝ) (t : ℝ) (x : Vec d) : ℝ :=
  fixedMoment A μ g t x / fixedGaussian A μ t x

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
theorem KakeyaGaussianReadback.continuous_bilin_right {d : ℕ} (A : SqMat d) (e : Vec d) :
    Continuous (fun v : Vec d => bilin A v e) := by
  unfold bilin dotProduct
  fun_prop

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
theorem KakeyaGaussianReadback.fixedMoment_integrable {d : ℕ} (A : SqMat d) (μ : Measure (Vec d))
    [IsFiniteMeasure μ] (hK : CompactlyCarried μ)
    (g : Vec d → ℝ) (hg : Continuous g) (t : ℝ) (x : Vec d) :
    Integrable (fun v => g v * gaussian A t x v) μ := by
  obtain ⟨K, hKc, hKm⟩ := hK
  have ha : ∀ᵐ v ∂μ, v ∈ K := by rwa [ae_iff]
  have hpair : Continuous (fun v : Vec d => (x,v)) :=
    (continuous_const : Continuous (fun _ : Vec d => x)).prodMk continuous_id
  have hga : Continuous ((fun z : Vec d × Vec d => gaussian A t z.1 z.2) ∘
      (fun v : Vec d => (x,v))) := (gaussian_continuous A t).comp hpair
  have hc : Continuous (fun v => g v * gaussian A t x v) := hg.mul hga
  obtain ⟨C,hC⟩ := hKc.exists_bound_of_continuousOn hc.continuousOn
  exact (integrable_const C).mono' hc.aestronglyMeasurable (ha.mono hC)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
theorem KakeyaGaussianReadback.bilin_sub_smul_left {d : ℕ} (A : SqMat d) (x v e : Vec d) (t : ℝ) :
    bilin A (x - t • v) e = bilin A x e - t * bilin A v e := by
  simp [bilin, sub_dotProduct, smul_dotProduct, smul_eq_mul]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
theorem KakeyaGaussianReadback.fixedMoment_deriv_formula {d : ℕ} (A : SqMat d) (hA : A.IsHermitian)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hK : CompactlyCarried μ)
    (g : Vec d → ℝ) (hg : Continuous g) (x e : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fixedMoment A μ g t (x + s • e))
      (-2 * Real.pi * (bilin A x e * fixedMoment A μ g t x -
        t * fixedMoment A μ (fun v => g v * bilin A v e) t x)) (0 : ℝ) := by
  have h := fixedMoment_directional_derivative A hA μ hK g hg x e t
  have hi := fixedMoment_integrable A μ hK g hg t x
  have hi' := fixedMoment_integrable A μ hK (fun v => g v * bilin A v e)
    (hg.mul (continuous_bilin_right A e)) t x
  convert h using 1
  unfold fixedMoment
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hi.const_mul _) (hi'.const_mul _),
    ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  change -2 * Real.pi * (bilin A x e * (g v * gaussian A t x v) -
    t * (g v * bilin A v e * gaussian A t x v)) =
      g v * (-2 * Real.pi * bilin A (x - t • v) e * gaussian A t x v)
  rw [bilin_sub_smul_left]
  ring

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal Topology in
theorem KakeyaGaussianReadback.normalizedMoment_directional_derivative {d : ℕ} (A : SqMat d) (hA : A.PosSemidef)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hK : CompactlyCarried μ) (hμ : μ ≠ 0)
    (g : Vec d → ℝ) (hg : Continuous g) (x e : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => normalizedMoment A μ g t (x + s • e))
      (2 * Real.pi * t *
        (normalizedMoment A μ (fun v => g v * bilin A v e) t x -
          normalizedMoment A μ g t x * normalizedMoment A μ (fun v => bilin A v e) t x)) (0 : ℝ) := by
  have hf (y : Vec d) : fixedMoment A μ (fun _ => 1) t y = fixedGaussian A μ t y := by
    simp [fixedMoment, fixedGaussian]
  have hd := fixedMoment_deriv_formula A hA.isHermitian μ hK g hg x e t
  have hd₀ := fixedMoment_deriv_formula A hA.isHermitian μ hK (fun _ => 1) continuous_const x e t
  have hpos := fixedGaussian_pos A hA μ hμ x t
  simp only [hf, one_mul] at hd₀
  have hn : fixedGaussian A μ t (x + (0 : ℝ) • e) ≠ 0 := by simpa using hpos.ne'
  have hqu := hd.div hd₀ hn
  change HasDerivAt (fun s : ℝ => normalizedMoment A μ g t (x + s • e)) _ (0 : ℝ) at hqu
  convert hqu using 1
  simp only [normalizedMoment, zero_smul, add_zero]
  field_simp [hpos.ne']
  ring




open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.quad_smul {d : ℕ} (A : SqMat d) (r : ℝ) (x : Vec d) :
    quad A (r • x) = r^2 * quad A x := by
  simp only [quad, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.quad_continuous {d : ℕ} (A : SqMat d) : Continuous (quad A) := by
  unfold quad Matrix.mulVec dotProduct
  fun_prop

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.gaussian_quad_coercive {d : ℕ} (hd : 1 ≤ d) (A : SqMat d) (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Vec d, c * ‖x‖^2 ≤ quad A x := by
  classical
  let i : Fin d := ⟨0, hd⟩
  have hunit : (Metric.sphere (0 : Vec d) 1).Nonempty := by
    refine ⟨Pi.single i 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Vec d) 1).exists_isMinOn hunit
    (quad_continuous A).continuousOn
  have hu' : u ≠ 0 := by
    intro he
    simp [he] at hu
  refine ⟨quad A u, by simpa only [quad, star_trivial] using hA.dotProduct_mulVec_pos hu', ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx, quad]
  · have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let y : Vec d := ‖x‖⁻¹ • x
    have hy : y ∈ Metric.sphere (0 : Vec d) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx'), inv_mul_cancel₀ hx'.ne']
    have heq : ‖x‖ • y = x := by
      dsimp [y]
      rw [smul_smul, mul_inv_cancel₀ hx'.ne', one_smul]
    calc
      _ ≤ ‖x‖ ^ 2 * quad A y := by
        rw [mul_comm (quad A u)]
        exact mul_le_mul_of_nonneg_left (hmin hy) (sq_nonneg _)
      _ = quad A x := by rw [← quad_smul, heq]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.gaussian_single_half_bound {d : ℕ} (A : SqMat d) (hA : A.PosSemidef)
    (t : ℝ) (x v : Vec d) :
    (1/2 : ℝ) * quad A x - t^2 * quad A v ≤ quad A (x - t • v) := by
  have h := hA.dotProduct_mulVec_nonneg (x - (2*t) • v)
  change 0 ≤ quad A (x - (2*t) • v) at h
  rw [quad_sub_smul hA.isHermitian] at h ⊢
  nlinarith

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.fixedGaussian_gaussian_decay {d : ℕ} (A : SqMat d) (hA : A.PosSemidef)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hμ : CompactlyCarried μ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Metric.closedBall (0 : ℝ) T, ∀ x,
      fixedGaussian A μ t x ≤ C * Real.exp (-(Real.pi/2) * quad A x) := by
  obtain ⟨K,hK,hμK⟩ := hμ
  have hae : ∀ᵐ v ∂μ, v ∈ K := by rwa [ae_iff]
  have hcont : Continuous (fun z : ℝ × Vec d => z.1^2 * quad A z.2) :=
    (continuous_fst.pow 2).mul ((quad_continuous A).comp continuous_snd)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0 : ℝ) T).prod hK).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨(μ Set.univ).toReal * Real.exp (Real.pi * B), by positivity, ?_⟩
  intro t ht x
  unfold fixedGaussian
  have hpt : ∀ᵐ v ∂μ, gaussian A t x v ≤
      Real.exp (Real.pi * B) * Real.exp (-(Real.pi/2) * quad A x) := by
    apply hae.mono
    intro v hv
    rw [gaussian, ← Real.exp_add, Real.exp_le_exp]
    have htv : t^2 * quad A v ≤ B := (Real.le_norm_self _).trans (hB (t,v) ⟨ht,hv⟩)
    have hbound := gaussian_single_half_bound A hA t x v
    have haux := mul_le_mul_of_nonneg_right htv Real.pi_pos.le
    have haux' := mul_le_mul_of_nonneg_right hbound Real.pi_pos.le
    linarith
  calc
    _ ≤ ∫ _ : Vec d, (Real.exp (Real.pi * B) * Real.exp (-(Real.pi/2) * quad A x)) ∂μ :=
      integral_mono_ae (gaussian_integrable A hA t x μ) (integrable_const _) hpt
    _ = _ := by rw [integral_const, smul_eq_mul, Measure.real, mul_assoc]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.fixedProduct_gaussian_decay {d n : ℕ} (A : Fin n → SqMat d) (μ : Fin n → Measure (Vec d))
    [∀ j, IsFiniteMeasure (μ j)] (p : Fin n → ℝ)
    (hA : ∀ j, (A j).PosSemidef) (hK : ∀ j, CompactlyCarried (μ j)) (hp : ∀ j, 0 ≤ p j) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Metric.closedBall (0 : ℝ) T, ∀ x,
      (∏ j, fixedGaussian (A j) (μ j) t x ^ p j) ≤
        C * Real.exp (-(Real.pi/2) * quad (weighted A p) x) := by
  classical
  choose C hC hbound using fun j => fixedGaussian_gaussian_decay (A j) (hA j) (μ j) (hK j) T
  refine ⟨∏ j, C j ^ p j, Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (hC j) _), ?_⟩
  intro t ht x
  have hf (j : Fin n) : 0 ≤ fixedGaussian (A j) (μ j) t x :=
    integral_nonneg (fun _ => Real.exp_nonneg _)
  calc
    _ ≤ ∏ j, (C j * Real.exp (-(Real.pi/2) * quad (A j) x)) ^ p j :=
      Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg (hf j) _)
        (fun j _ => Real.rpow_le_rpow (hf j) (hbound j t ht x) (hp j))
    _ = _ := by
      simp_rw [Real.mul_rpow (hC _) (Real.exp_nonneg _), ← Real.exp_mul,
        Finset.prod_mul_distrib, ← Real.exp_sum]
      rw [weighted_quad, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun _ _ => by ring

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.exponential_quadratic_rapid (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r : ℝ, 0 ≤ r →
      Real.exp (-c * r^2) ≤ L * (1 + r) ^ (-(N : ℝ)) := by
  let a := 1 + c⁻¹
  refine ⟨Real.exp a * (N.factorial : ℝ), by positivity, ?_⟩
  intro r hr
  have hsq : c * (r - c⁻¹)^2 = c*r^2 - 2*r + c⁻¹ := by
    field_simp
    ring
  have hle : 1 + r ≤ c*r^2 + a := by
    have hh := mul_nonneg hc.le (sq_nonneg (r - c⁻¹))
    rw [hsq] at hh
    dsimp [a]
    linarith
  have hy : 0 < 1+r := by positivity
  have hfac : 0 < (N.factorial : ℝ) := by positivity
  have h₁ : (1+r)^N / (N.factorial : ℝ) ≤ Real.exp (c*r^2+a) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hy.le hle N) hfac.le).trans
      (Real.pow_div_factorial_le_exp (c*r^2+a) (hy.le.trans hle) N)
  have h₂ : (1+r)^N ≤ (N.factorial : ℝ) * Real.exp (c*r^2+a) := by
    simpa only [mul_comm] using (div_le_iff₀ hfac).mp h₁
  rw [Real.rpow_neg hy.le, Real.rpow_natCast, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hy N)).2
  calc
    _ ≤ Real.exp (-c*r^2) * ((N.factorial : ℝ) * Real.exp (c*r^2+a)) :=
      mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_left_comm (Real.exp _), ← Real.exp_add, show -c*r^2 + (c*r^2+a) = a by ring, mul_comm]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.fixedProduct_rapid_bound {d n : ℕ} (hd : 1 ≤ d) (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) [∀ j, IsFiniteMeasure (μ j)] (p : Fin n → ℝ)
    (hA : ∀ j, (A j).PosSemidef) (hK : ∀ j, CompactlyCarried (μ j)) (hp : ∀ j, 0 ≤ p j)
    (hdet : (weighted A p).det ≠ 0) (T : ℝ) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Metric.closedBall (0 : ℝ) T, ∀ x,
      (∏ j, fixedGaussian (A j) (μ j) t x ^ p j) ≤ D * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := fixedProduct_gaussian_decay A μ p hA hK hp T
  have hW : (weighted A p).PosDef :=
    (Matrix.posSemidef_sum Finset.univ (fun j _ => (hA j).smul (hp j))).posDef_iff_det_ne_zero.mpr hdet
  obtain ⟨c, hc, hco⟩ := gaussian_quad_coercive hd (weighted A p) hW
  obtain ⟨L, hL, hLbound⟩ := exponential_quadratic_rapid (Real.pi / 2 * c) (by positivity) N
  refine ⟨C * L, mul_nonneg hC hL, fun t ht x => ?_⟩
  rw [mul_assoc]
  refine (hbound t ht x).trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine (Real.exp_le_exp.mpr ?_).trans (hLbound ‖x‖ (norm_nonneg _))
  have := mul_le_mul_of_nonpos_left (hco x) (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ Real.pi/2))
  linarith

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.fixedProduct_rapid_decrease {d n : ℕ} (hd : 1 ≤ d) (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) [∀ j, IsFiniteMeasure (μ j)] (p : Fin n → ℝ)
    (hA : ∀ j, (A j).PosSemidef) (hK : ∀ j, CompactlyCarried (μ j)) (hp : ∀ j, 0 ≤ p j)
    (hdet : (weighted A p).det ≠ 0) (t : ℝ) :
    KakeyaPolynomialReadback.RapidDecrease
      (fun x => ∏ j, fixedGaussian (A j) (μ j) t x ^ p j) := by
  intro N
  obtain ⟨C, hC, htd⟩ := fixedProduct_rapid_bound hd A μ p hA hK hp hdet |t| N
  have ht : t ∈ Metric.closedBall (0 : ℝ) |t| := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  refine ⟨C, hC, fun x => ?_⟩
  have hf (j : Fin n) : 0 ≤ fixedGaussian (A j) (μ j) t x :=
    integral_nonneg (fun _ => Real.exp_nonneg _)
  change |∏ j, fixedGaussian (A j) (μ j) t x ^ p j| ≤ _
  rw [abs_of_nonneg (Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (hf j) _))]
  exact htd t ht x

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.coefficientSum {d : ℕ} (A : SqMat d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, |A i j|

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.coefficientSum_nonneg {d : ℕ} (A : SqMat d) : 0 ≤ coefficientSum A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.abs_bilin_le {d : ℕ} (A : SqMat d) (x y : Vec d) :
    |bilin A x y| ≤ coefficientSum A * ‖x‖ * ‖y‖ := by
  have hcoord (z : Vec d) (i : Fin d) : |z i| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
  change |∑ i : Fin d, x i * ∑ j : Fin d, A i j * y j| ≤ coefficientSum A * ‖x‖ * ‖y‖
  calc
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |x i * (A i j * y j)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j| * ‖x‖ * ‖y‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul, ← mul_assoc, mul_comm |x i| |A i j|]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hcoord x i) (abs_nonneg _))
        (hcoord y j) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    _ = _ := by simp [coefficientSum, Finset.sum_mul]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.fixedGaussian_time_derivative_uniform_bound {d : ℕ} (A : SqMat d) (hA : A.PosSemidef)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hK : CompactlyCarried μ) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Metric.closedBall (0 : ℝ) T, ∀ x,
      ‖∫ v, gaussianTimeDerivative A x t v ∂μ‖ ≤
        C * (1 + ‖x‖) * fixedGaussian A μ t x := by
  obtain ⟨K,hKc,hKm⟩ := hK
  have hae : ∀ᵐ v ∂μ, v ∈ K := by rwa [ae_iff]
  obtain ⟨R,hR⟩ := hKc.exists_bound_of_continuousOn (continuous_id.continuousOn :
    ContinuousOn (fun v : Vec d => v) K)
  let R' := max 0 R
  have hR' : 0 ≤ R' := le_max_left _ _
  let S := coefficientSum A
  have hS : 0 ≤ S := coefficientSum_nonneg A
  let C := 2 * Real.pi * (S*R' + T*S*R'^2)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro t ht x
  have ht' : |t| ≤ T := by simpa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ht
  have h_int := (fixedGaussian_time_derivative A hA μ ⟨K,hKc,hKm⟩ x t).1
  have h_fu : Integrable (fun v => C * (1 + ‖x‖) * gaussian A t x v) μ :=
    (gaussian_integrable A hA t x μ).const_mul _
  have hb : ∀ᵐ v ∂μ, ‖gaussianTimeDerivative A x t v‖ ≤ C * (1 + ‖x‖) * gaussian A t x v := by
    apply hae.mono
    intro v hv
    have hv' : ‖v‖ ≤ R' := (hR v hv).trans (le_max_right _ _)
    have hu : |bilin A x v| ≤ S * ‖x‖ * R' :=
      (abs_bilin_le A x v).trans (mul_le_mul_of_nonneg_left hv' (mul_nonneg hS (norm_nonneg _)))
    have hq : |quad A v| ≤ S*R'^2 := by
      change |bilin A v v| ≤ _
      refine (abs_bilin_le A v v).trans ?_
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hv' hS) hv' (norm_nonneg _) (mul_nonneg hS hR')
    have htv : |t * quad A v| ≤ T * (S * R'^2) := by
      rw [abs_mul]
      exact mul_le_mul ht' hq (abs_nonneg _) hT
    have hsum : |bilin A x v - t * quad A v| ≤ (S*R' + T*S*R'^2) * (1 + ‖x‖) := by
      refine (abs_sub _ _).trans ?_
      have hSp : 0 ≤ T*S*R'^2*‖x‖ := by positivity
      nlinarith
    rw [Real.norm_eq_abs, gaussianTimeDerivative, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hg : 0 ≤ gaussian A t x v := Real.exp_nonneg _
    rw [abs_of_nonneg hg]
    apply mul_le_mul_of_nonneg_right _ hg
    dsimp [C]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum
      (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
  calc
    _ ≤ ∫ v, ‖gaussianTimeDerivative A x t v‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, C * (1 + ‖x‖) * gaussian A t x v ∂μ := integral_mono_ae h_int.norm h_fu hb
    _ = _ := by rw [integral_const_mul, fixedGaussian]




open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Topology in
noncomputable def KakeyaGaussianReadback.fixedProduct {d n : ℕ} (A : Fin n → SqMat d) (μ : Fin n → Measure (Vec d))
    (p : Fin n → ℝ) (t : ℝ) (x : Vec d) : ℝ :=
  ∏ j, fixedGaussian (A j) (μ j) t x ^ p j

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Topology in
noncomputable def KakeyaGaussianReadback.fixedProductTimeDerivative {d n : ℕ} (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) (p : Fin n → ℝ) (t : ℝ) (x : Vec d) : ℝ :=
  ∑ j, (p j * (fixedGaussian (A j) (μ j) t x) ^ (p j - 1) *
    (∫ v, gaussianTimeDerivative (A j) x t v ∂μ j)) *
    ∏ k ∈ Finset.univ.erase j, fixedGaussian (A k) (μ k) t x ^ p k

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Topology in
theorem KakeyaGaussianReadback.fixedGaussian_measurable {d : ℕ} (A : SqMat d) (μ : Measure (Vec d))
    [IsFiniteMeasure μ] (t : ℝ) : Measurable (fixedGaussian A μ t) :=
  ((gaussian_continuous A t).measurable.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Topology in
theorem KakeyaGaussianReadback.gaussianTimeDerivative_measurable_integral {d : ℕ} (A : SqMat d)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (t : ℝ) :
    Measurable (fun x : Vec d => ∫ v, gaussianTimeDerivative A x t v ∂μ) := by
  have hc : Continuous (fun z : Vec d × Vec d => gaussianTimeDerivative A z.1 t z.2) := by
    unfold gaussianTimeDerivative gaussian bilin quad Matrix.mulVec dotProduct
    fun_prop
  exact (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Topology in
theorem KakeyaGaussianReadback.fixedProduct_measurable {d n : ℕ} (A : Fin n → SqMat d) (μ : Fin n → Measure (Vec d))
    [∀ j, IsFiniteMeasure (μ j)] (p : Fin n → ℝ) (t : ℝ) : Measurable (fixedProduct A μ p t) :=
  Finset.measurable_prod _ fun j _ => (fixedGaussian_measurable (A j) (μ j) t).pow_const (p j)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Topology in
theorem KakeyaGaussianReadback.fixedProductTimeDerivative_measurable {d n : ℕ} (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) [∀ j, IsFiniteMeasure (μ j)] (p : Fin n → ℝ) (t : ℝ) :
    Measurable (fixedProductTimeDerivative A μ p t) := by
  have hf (j : Fin n) := fixedGaussian_measurable (A j) (μ j) t
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_const.mul ((hf j).pow_const _)).mul
      (gaussianTimeDerivative_measurable_integral (A j) (μ j) t)).mul
      (Finset.measurable_prod _ fun k _ => (hf k).pow_const _)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Topology in
theorem KakeyaGaussianReadback.fixedProduct_nonneg {d n : ℕ} (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) (p : Fin n → ℝ) (t : ℝ) (x : Vec d) :
    0 ≤ fixedProduct A μ p t x :=
  Finset.prod_nonneg fun j _ =>
    Real.rpow_nonneg (show 0 ≤ fixedGaussian (A j) (μ j) t x from
      integral_nonneg fun _ => Real.exp_nonneg _) (p j)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Topology in
theorem KakeyaGaussianReadback.fixedProductTimeDerivative_bound {d n : ℕ} (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) [∀ j, IsFiniteMeasure (μ j)] (p : Fin n → ℝ)
    (hA : ∀ j, (A j).PosSemidef) (hK : ∀ j, CompactlyCarried (μ j)) (hp : ∀ j, 0 ≤ p j)
    (hμ : ∀ j, μ j ≠ 0) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Metric.closedBall 0 T, ∀ x,
      ‖fixedProductTimeDerivative A μ p t x‖ ≤ C * (1 + ‖x‖) * fixedProduct A μ p t x := by
  classical
  choose C hC hCb using fun j =>
    fixedGaussian_time_derivative_uniform_bound (A j) (hA j) (μ j) (hK j) T hT
  refine ⟨∑ j, p j * C j, Finset.sum_nonneg (fun j _ => mul_nonneg (hp j) (hC j)), ?_⟩
  intro t ht x
  let f j := fixedGaussian (A j) (μ j) t x
  let d j := ∫ v, gaussianTimeDerivative (A j) x t v ∂μ j
  have hf (j : Fin n) : 0 < f j := fixedGaussian_pos (A j) (hA j) (μ j) (hμ j) x t
  change ‖∑ j, (p j * f j ^ (p j - 1) * d j) *
    ∏ k ∈ Finset.univ.erase j, f k ^ p k‖ ≤ (∑ j, p j * C j) * (1 + ‖x‖) * ∏ j, f j ^ p j
  rw [Real.norm_eq_abs, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  let b := ∏ k ∈ Finset.univ.erase j, f k ^ p k
  have hb : 0 ≤ b := Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hf k).le _
  have hf' : 0 ≤ p j * f j ^ (p j - 1) := mul_nonneg (hp j) (Real.rpow_nonneg (hf j).le _)
  have hprod : f j ^ p j * b = ∏ k, f k ^ p k :=
    Finset.mul_prod_erase Finset.univ (fun k => f k ^ p k) (Finset.mem_univ j)
  change |p j * f j ^ (p j - 1) * d j * b| ≤ _
  rw [abs_mul, abs_of_nonneg hb, abs_mul, abs_of_nonneg hf', ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCb j t ht x) hf') hb).trans ?_
  change p j * f j ^ (p j - 1) * (C j * (1 + ‖x‖) * f j) * b ≤ _
  rw [← hprod, Real.rpow_sub (hf j) _ _, Real.rpow_one]
  field_simp [(hf j).ne']
  ring_nf
  exact le_rfl

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Topology in
noncomputable def KakeyaGaussianReadback.qFixedReal {d n : ℕ} (A : Fin n → SqMat d) (μ : Fin n → Measure (Vec d))
    (p : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∫ x, fixedProduct A μ p t x

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Topology in
theorem KakeyaGaussianReadback.fixedProduct_integrable {d n : ℕ} (hd : 1 ≤ d) (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) [∀ j, IsFiniteMeasure (μ j)] (p : Fin n → ℝ)
    (hA : ∀ j, (A j).PosSemidef) (hK : ∀ j, CompactlyCarried (μ j)) (hp : ∀ j, 0 ≤ p j)
    (hdet : (weighted A p).det ≠ 0) (t : ℝ) : Integrable (fixedProduct A μ p t) := by
  let N : ℕ := Module.finrank ℝ (Vec d) + 1
  have hN : (Module.finrank ℝ (Vec d) : ℝ) < (N : ℝ) := by dsimp [N]; norm_num
  obtain ⟨C,hC,hb⟩ := fixedProduct_rapid_bound hd A μ p hA hK hp hdet |t| N
  have ht : t ∈ Metric.closedBall (0 : ℝ) |t| := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  refine ((integrable_one_add_norm hN).const_mul C).mono'
    (fixedProduct_measurable A μ p t).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (fixedProduct_nonneg A μ p t x)]
    exact hb t ht x

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Topology in
theorem KakeyaGaussianReadback.QFixed_eq_ofReal {d n : ℕ} (hd : 1 ≤ d) (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) [∀ j, IsFiniteMeasure (μ j)]
    (p : Fin n → ℝ) (hA : ∀ j, (A j).PosSemidef) (hK : ∀ j, CompactlyCarried (μ j))
    (hp : ∀ j, 0 ≤ p j) (hdet : (weighted A p).det ≠ 0) (t : ℝ) :
    QFixed A μ p t = ENNReal.ofReal (qFixedReal A μ p t) := by
  exact (ofReal_integral_eq_lintegral_ofReal (fixedProduct_integrable hd A μ p hA hK hp hdet t)
    (Filter.Eventually.of_forall (fixedProduct_nonneg A μ p t))).symm

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Topology in
theorem KakeyaGaussianReadback.qFixedReal_time_derivative_data {d n : ℕ} (hd : 1 ≤ d) (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) [∀ j, IsFiniteMeasure (μ j)]
    (p : Fin n → ℝ) (hA : ∀ j, (A j).PosSemidef) (hK : ∀ j, CompactlyCarried (μ j))
    (hp : ∀ j, 0 ≤ p j) (hdet : (weighted A p).det ≠ 0) (hμ : ∀ j, μ j ≠ 0) (t : ℝ) :
    Integrable (fixedProductTimeDerivative A μ p t) ∧
      HasDerivAt (qFixedReal A μ p) (∫ x, fixedProductTimeDerivative A μ p t x) t := by
  let T := |t| + 1
  let N : ℕ := Module.finrank ℝ (Vec d) + 2
  have hN : (Module.finrank ℝ (Vec d) : ℝ) < (N : ℝ) - 1 := by
    dsimp [N]
    norm_num
    linarith
  obtain ⟨C,hC,hCb⟩ := fixedProductTimeDerivative_bound A μ p hA hK hp hμ T (by dsimp [T]; positivity)
  obtain ⟨D,hD,hDb⟩ := fixedProduct_rapid_bound hd A μ p hA hK hp hdet T N
  have hsub : Metric.closedBall t 1 ⊆ Metric.closedBall (0 : ℝ) T := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    change |s| ≤ |t| + 1
    have hs' : |s-t| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hs
    exact (by simpa only [sub_add_cancel] using abs_add_le (s-t) t : |s| ≤ |s-t| + |t|).trans
      (by linarith)
  have hb : ∀ᵐ x ∂volume, ∀ s ∈ Metric.closedBall t 1, ‖fixedProductTimeDerivative A μ p s x‖ ≤
      C * D * (1 + ‖x‖) ^ (-((N : ℝ) - 1)) := by
    apply Filter.Eventually.of_forall
    intro x s hs
    have hr : 0 < 1 + ‖x‖ := by positivity
    refine (hCb s (hsub hs) x).trans ?_
    calc
      _ ≤ C * (1 + ‖x‖) * (D * (1 + ‖x‖) ^ (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left (hDb s (hsub hs) x) (by positivity)
      _ = C * D * (1 + ‖x‖) ^ (-((N : ℝ) - 1)) := by
        rw [show -((N : ℝ) - 1) = 1 + -(N : ℝ) by ring, Real.rpow_add hr, Real.rpow_one]
        ring
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds t (by norm_num))
    (Filter.Eventually.of_forall fun s => (fixedProduct_measurable A μ p s).aestronglyMeasurable)
    (fixedProduct_integrable hd A μ p hA hK hp hdet t)
    (fixedProductTimeDerivative_measurable A μ p t).aestronglyMeasurable hb
    ((integrable_one_add_norm hN).const_mul (C*D))
    (Filter.Eventually.of_forall fun x s _ =>
      fixed_product_time_derivative A μ p hA hK hμ x s)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Topology in
theorem KakeyaGaussianReadback.qFixedReal_time_derivative {d n : ℕ} (hd : 1 ≤ d) (A : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) [∀ j, IsFiniteMeasure (μ j)]
    (p : Fin n → ℝ) (hA : ∀ j, (A j).PosSemidef) (hK : ∀ j, CompactlyCarried (μ j))
    (hp : ∀ j, 0 ≤ p j) (hdet : (weighted A p).det ≠ 0) (hμ : ∀ j, μ j ≠ 0) (t : ℝ) :
    HasDerivAt (qFixedReal A μ p) (∫ x, fixedProductTimeDerivative A μ p t x) t :=
  (qFixedReal_time_derivative_data hd A μ p hA hK hp hdet hμ t).2




open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.coordMap {d : ℕ} (i : Fin d) : C(Vec d, ℝ) :=
  ⟨fun x => x i, continuous_apply i⟩

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.bilinMap {d : ℕ} (A : SqMat d) (e : Vec d) : C(Vec d, ℝ) :=
  ⟨fun v => bilin A v e, continuous_bilin_right A e⟩

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.quadMap {d : ℕ} (A : SqMat d) : C(Vec d, ℝ) :=
  ⟨quad A, quad_continuous A⟩

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.centeredQuadMap {d : ℕ} (A : SqMat d) (m : Vec d) : C(Vec d, ℝ) :=
  ⟨fun v => quad A (v-m), (quad_continuous A).comp (continuous_id.sub continuous_const)⟩

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.fixedFunctional {d : ℕ} (A : SqMat d) (μ : Measure (Vec d))
    [IsFiniteMeasure μ] (hK : CompactlyCarried μ) (t : ℝ) (x : Vec d) :
    C(Vec d, ℝ) →ₗ[ℝ] ℝ where
  toFun g := normalizedMoment A μ g t x
  map_add' f g := by
    have hiF := fixedMoment_integrable A μ hK f f.continuous t x
    have hiG := fixedMoment_integrable A μ hK g g.continuous t x
    unfold normalizedMoment fixedMoment
    simp only [ContinuousMap.add_apply, add_mul]
    rw [integral_add hiF hiG, add_div]
  map_smul' r f := by
    unfold normalizedMoment fixedMoment
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, integral_const_mul,
      mul_div_assoc]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.fixedFunctional_apply {d : ℕ} (A : SqMat d) (μ : Measure (Vec d))
    [IsFiniteMeasure μ] (hK : CompactlyCarried μ) (t : ℝ) (x : Vec d) (g : C(Vec d,ℝ)) :
    fixedFunctional A μ hK t x g = normalizedMoment A μ g t x := rfl

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.fixedFunctional_const {d : ℕ} (A : SqMat d) (hA : A.PosSemidef)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hK : CompactlyCarried μ) (hμ : μ ≠ 0)
    (t : ℝ) (x : Vec d) (r : ℝ) :
    fixedFunctional A μ hK t x (ContinuousMap.const _ r) = r := by
  rw [fixedFunctional_apply, normalizedMoment, fixedMoment]
  simp only [ContinuousMap.const_apply, integral_const_mul, mul_div_assoc]
  change r * (fixedGaussian A μ t x / fixedGaussian A μ t x) = r
  rw [div_self (fixedGaussian_pos A hA μ hμ x t).ne', mul_one]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.fixedFunctional_nonneg {d : ℕ} (A : SqMat d) (hA : A.PosSemidef)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hK : CompactlyCarried μ) (hμ : μ ≠ 0)
    (t : ℝ) (x : Vec d) (g : C(Vec d,ℝ)) (hg : ∀ v, 0 ≤ g v) :
    0 ≤ fixedFunctional A μ hK t x g := by
  rw [fixedFunctional_apply, normalizedMoment, fixedMoment]
  exact div_nonneg (integral_nonneg fun v => mul_nonneg (hg v) (Real.exp_nonneg _))
    (fixedGaussian_pos A hA μ hμ x t).le

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.functional_bilin_eq_mean {d : ℕ} (E : C(Vec d,ℝ) →ₗ[ℝ] ℝ)
    (A : SqMat d) (e : Vec d) : E (bilinMap A e) = bilin A (fun i => E (coordMap i)) e := by
  have h : bilinMap A e = ∑ i, (A *ᵥ e) i • coordMap i := by
    ext v
    simp [bilinMap, coordMap, bilin, dotProduct, mul_comm]
  rw [h, map_sum]
  simp [bilin, dotProduct, mul_comm]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.functional_centered_quad {d : ℕ} (E : C(Vec d,ℝ) →ₗ[ℝ] ℝ)
    (hE : ∀ r, E (ContinuousMap.const _ r) = r) (B : SqMat d) (hB : B.IsHermitian) :
    let m : Vec d := fun i => E (coordMap i)
    E (centeredQuadMap B m) = E (quadMap B) - quad B m := by
  dsimp only
  let m : Vec d := fun i => E (coordMap i)
  have h : centeredQuadMap B m =
      quadMap B - (2 : ℝ) • bilinMap B m + ContinuousMap.const _ (quad B m) := by
    ext v
    change quad B (v-m) = quad B v - 2 * bilin B v m + quad B m
    simpa using quad_sub_smul hB v m 1
  change E (centeredQuadMap B m) = _
  rw [h, map_add, map_sub, map_smul, functional_bilin_eq_mean, hE]
  change E (quadMap B) - 2 * quad B m + quad B m = _
  ring

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.quad_trace_calc {d : ℕ} (A D : SqMat d) (hA : A.IsHermitian) (v : Vec d) :
    quad (A*D*A) v = ∑ i, ((D*A) *ᵥ v) i * (A *ᵥ v) i := by
  have he : Aᵀ = A := (Matrix.conjTranspose_eq_transpose_of_trivial A).symm.trans hA.eq
  calc
    _ = v ⬝ᵥ A *ᵥ ((D*A) *ᵥ v) := by rw [quad, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = v ⬝ᵥ Aᵀ *ᵥ ((D*A) *ᵥ v) := by rw [he]
    _ = _ := Matrix.dotProduct_transpose_mulVec A v ((D*A) *ᵥ v)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.trace_mixed_moments {d : ℕ} (E : C(Vec d,ℝ) →ₗ[ℝ] ℝ)
    (A D : SqMat d) (hA : A.IsHermitian) :
    (∑ i, ∑ l, (D * A) i l * E (coordMap l * bilinMap A (Pi.single i 1))) =
      E (quadMap (A * D * A)) := by
  have h : quadMap (A*D*A) =
      ∑ i, ∑ l, (D * A) i l • (coordMap l * bilinMap A (Pi.single i 1)) := by
    ext v
    let ev : C(Vec d, ℝ) →+ ℝ :=
      {toFun f := f v, map_zero' := rfl, map_add' _ _ := rfl}
    have hform (i : Fin d) : bilin A v (Pi.single i 1) = (A *ᵥ v) i := by
      rw [bilin_comm hA]
      simp [bilin, single_dotProduct]
    change quad (A * D * A) v =
      ev (∑ i, ∑ l, (D * A) i l • (coordMap l * bilinMap A (Pi.single i 1)))
    simp_rw [map_sum]
    change quad (A * D * A) v =
      ∑ i, ∑ l, (D * A) i l * (v l * bilin A v (Pi.single i 1))
    simp_rw [quad_trace_calc A D hA v, hform]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [h, map_sum]
  simp [map_sum]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.posteriorMean {d : ℕ} (E : C(Vec d, ℝ) →ₗ[ℝ] ℝ) : Vec d :=
  fun i => E (coordMap i)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.functional_bound_on_support {d : ℕ} (A : SqMat d) (hA : A.PosSemidef)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hK : CompactlyCarried μ) (hμ : μ ≠ 0)
    (t : ℝ) (x : Vec d) (g : C(Vec d,ℝ)) (K : Set (Vec d)) (hKμ : μ Kᶜ = 0) (B : ℝ)
    (hB : ∀ v ∈ K, |g v| ≤ B) :
    |fixedFunctional A μ hK t x g| ≤ B := by
  rw [fixedFunctional_apply, normalizedMoment, abs_div,
    abs_of_pos (fixedGaussian_pos A hA μ hμ x t)]
  apply (div_le_iff₀ (fixedGaussian_pos A hA μ hμ x t)).2
  have hae : ∀ᵐ v ∂μ, v ∈ K := by rwa [ae_iff]
  have hg := fixedMoment_integrable A μ hK g g.continuous t x
  have hd := (gaussian_integrable A hA t x μ).const_mul B
  unfold fixedMoment fixedGaussian
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hg.norm hd ?_)
  apply hae.mono
  intro v hv
  change ‖g v * gaussian A t x v‖ ≤ B * gaussian A t x v
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ gaussian A t x v from Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hB v hv) (Real.exp_nonneg _)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.functional_dissipation_nonneg {d n : ℕ} (A : Fin n → SqMat d)
    (p : Fin n → ℝ) (E : Fin n → C(Vec d, ℝ) →ₗ[ℝ] ℝ)
    (hA : ∀ j, (A j).PosSemidef) (hp : ∀ j, 0 ≤ p j)
    (hdet : (weighted A p).det ≠ 0) (hgap : ∀ j, (weighted A p - A j).PosSemidef)
    (hEconst : ∀ j r, E j (ContinuousMap.const _ r) = r)
    (hEpos : ∀ j (g : C(Vec d,ℝ)), (∀ v, 0 ≤ g v) → 0 ≤ E j g) :
    let W := weighted A p
    let m (j : Fin n) := posteriorMean (E j)
    let B (j : Fin n) := A j * W⁻¹ * A j
    0 ≤ (∑ j, p j * (E j (quadMap (A j)) - E j (quadMap (B j)) + quad (B j) (m j))) -
      quad W (meanVelocity (fun j => p j • A j) m) := by
  dsimp only
  let W := weighted A p
  let m (j : Fin n) := posteriorMean (E j)
  let B (j : Fin n) := A j * W⁻¹ * A j
  have hpA (j : Fin n) : (p j • A j).PosSemidef := (hA j).smul (hp j)
  have hW : W.PosDef := (Matrix.posSemidef_sum Finset.univ fun j _ => hpA j).posDef_iff_det_ne_zero.mpr hdet
  have hGap (j : Fin n) : (A j - B j).PosSemidef :=
    gaussian_matrix_gap_posSemidef (hA j) hW (hgap j)
  have hpos (j : Fin n) : 0 ≤ E j (centeredQuadMap (A j - B j) (m j)) := by
    apply hEpos
    intro v
    change 0 ≤ quad (A j - B j) (v - m j)
    simpa only [quad, star_trivial] using (hGap j).dotProduct_mulVec_nonneg (v - m j)
  have hsub (j : Fin n) : quadMap (A j - B j) = quadMap (A j) - quadMap (B j) := by
    ext v
    change quad (A j - B j) v = quad (A j) v - quad (B j) v
    simp only [quad, Matrix.sub_mulVec, dotProduct_sub]
  have hpos' (j : Fin n) : 0 ≤
      E j (quadMap (A j)) - E j (quadMap (B j)) - (quad (A j) (m j) - quad (B j) (m j)) := by
    have he := functional_centered_quad (E j) (hEconst j) (A j - B j) (hGap j).isHermitian
    change E j (centeredQuadMap (A j - B j) (m j)) =
      E j (quadMap (A j - B j)) - quad (A j - B j) (m j) at he
    rw [hsub j, map_sub] at he
    have hq : quad (A j - B j) (m j) = quad (A j) (m j) - quad (B j) (m j) := by
      simp only [quad, Matrix.sub_mulVec, dotProduct_sub]
    rw [hq] at he
    exact he ▸ hpos j
  have hvar := gaussian_variance_nonnegative (fun j => p j • A j) m hpA hdet
  have hvar' : 0 ≤ (∑ j, p j * quad (A j) (m j)) -
      quad W (meanVelocity (fun j => p j • A j) m) := by
    simp only [velocityVariance] at hvar
    simp only [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hvar ⊢
    exact hvar
  have hh : (∑ j, p j * quad (A j) (m j)) ≤
      ∑ j, p j * (E j (quadMap (A j)) - E j (quadMap (B j)) + quad (B j) (m j)) := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (by linarith [hpos' j]) (hp j)
  exact hvar'.trans (sub_le_sub_right hh _)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.product_derivative_scores {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (p r : ι → ℝ) (t : ℝ) (hpos : ∀ j, 0 < f j t)
    (hd : ∀ j, HasDerivAt (f j) (f j t * r j) t) :
    HasDerivAt (fun s => ∏ j, f j s ^ p j)
      ((∏ j, f j t ^ p j) * ∑ j, p j * r j) t := by
  classical
  have hi (j : ι) : HasDerivAt (fun s => f j s ^ p j) (f j t ^ p j * (p j * r j)) t := by
    convert (hd j).rpow_const (p := p j) (Or.inl (hpos j).ne') using 1
    rw [Real.rpow_sub_one (hpos j).ne']
    field_simp [(hpos j).ne']
  convert HasDerivAt.fun_finsetProd (u := Finset.univ) (fun j _ => hi j) using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_eq_mul, ← mul_assoc (∏ k ∈ Finset.univ.erase j, f k t ^ p k),
    Finset.prod_erase_mul _ (fun k => f k t ^ p k) (Finset.mem_univ j)]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.time_derivative_score {d : ℕ} (A : SqMat d) (hA : A.PosSemidef)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hK : CompactlyCarried μ) (hμ : μ ≠ 0)
    (x : Vec d) (t : ℝ) :
    let E := fixedFunctional A μ hK t x
    let m := posteriorMean E
    HasDerivAt (fun s => fixedGaussian A μ s x)
      (fixedGaussian A μ t x * (2 * Real.pi * (bilin A x m - t * E (quadMap A)))) t := by
  dsimp only
  let E := fixedFunctional A μ hK t x
  let m := posteriorMean E
  have hf : 0 < fixedGaussian A μ t x := fixedGaussian_pos A hA μ hμ x t
  have h := (fixedGaussian_time_derivative A hA μ hK x t).2
  convert h using 1
  have hi := fixedMoment_integrable A μ hK (fun v => bilin A v x)
    (continuous_bilin_right A x) t x
  have hq := fixedMoment_integrable A μ hK (quad A) (quad_continuous A) t x
  have hbil := functional_bilin_eq_mean E A x
  change E (bilinMap A x) = bilin A m x at hbil
  rw [bilin_comm hA.isHermitian x m, ← hbil]
  simp only [E, fixedFunctional_apply, normalizedMoment, bilinMap, quadMap, ContinuousMap.coe_mk]
  unfold fixedMoment
  have he (v : Vec d) : gaussianTimeDerivative A x t v =
      (2 * Real.pi) * ((bilin A v x) * gaussian A t x v - t * (quad A v * gaussian A t x v)) := by
    rw [gaussianTimeDerivative, bilin_comm hA.isHermitian x v]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub hi (hq.const_mul _), integral_const_mul]
  field_simp [hf.ne']

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.spatial_derivative_score {d : ℕ} (A : SqMat d) (hA : A.PosSemidef)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hK : CompactlyCarried μ) (hμ : μ ≠ 0)
    (x e : Vec d) (t : ℝ) :
    let E := fixedFunctional A μ hK t x
    let m := posteriorMean E
    HasDerivAt (fun s : ℝ => fixedGaussian A μ t (x + s • e))
      (fixedGaussian A μ t x * (-2 * Real.pi * (bilin A x e - t * bilin A m e))) 0 := by
  dsimp only
  let E := fixedFunctional A μ hK t x
  let m := posteriorMean E
  have hf : 0 < fixedGaussian A μ t x := fixedGaussian_pos A hA μ hμ x t
  have h := fixedMoment_deriv_formula A hA.isHermitian μ hK (fun _ => 1) continuous_const x e t
  have he (y : Vec d) : fixedMoment A μ (fun _ => 1) t y = fixedGaussian A μ t y := by
    simp [fixedMoment, fixedGaussian]
  simp_rw [he, one_mul] at h
  convert h using 1
  have hbil := functional_bilin_eq_mean E A e
  change E (bilinMap A e) = bilin A m e at hbil
  rw [← hbil, fixedFunctional_apply]
  change fixedGaussian A μ t x * (-2 * Real.pi *
    (bilin A x e - t * (fixedMoment A μ (fun v => bilin A v e) t x / fixedGaussian A μ t x))) = _
  field_simp [hf.ne']




open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
structure KakeyaGaussianReadback.Flow (d n : ℕ) where
  A : Fin n → SqMat d
  μ : Fin n → Measure (Vec d)
  p : Fin n → ℝ
  h : FixedAssumptions A μ p
  hμ : ∀ j, μ j ≠ 0

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
instance KakeyaGaussianReadback.Flow.finite {d n : ℕ} (P : Flow d n) (j : Fin n) :
    IsFiniteMeasure (P.μ j) := (P.h.1 j).2.1

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.Flow.expectation {d n : ℕ} (P : Flow d n)
    (t : ℝ) (x : Vec d) (j : Fin n) : C(Vec d, ℝ) →ₗ[ℝ] ℝ :=
  fixedFunctional (P.A j) (P.μ j) (P.h.1 j).2.2.1 t x

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.Flow.mean {d n : ℕ} (P : Flow d n)
    (t : ℝ) (x : Vec d) (j : Fin n) : Vec d :=
  posteriorMean (P.expectation t x j)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.Flow.product {d n : ℕ} (P : Flow d n) (t : ℝ) (x : Vec d) : ℝ :=
  fixedProduct P.A P.μ P.p t x

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.Flow.matrix {d n : ℕ} (P : Flow d n) : SqMat d :=
  weighted P.A P.p

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.Flow.centre {d n : ℕ} (P : Flow d n) (t : ℝ) (x : Vec d) : Vec d :=
  meanVelocity (fun j => P.p j • P.A j) (P.mean t x)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.Flow.axial {d n : ℕ} (P : Flow d n) (j : Fin n) (i : Fin d) :
    C(Vec d,ℝ) :=
  bilinMap (P.A j) (Pi.single i 1)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.Flow.covariance {d n : ℕ} (P : Flow d n) (t : ℝ) (x : Vec d)
    (j : Fin n) (i l : Fin d) : ℝ :=
  P.expectation t x j (coordMap l * P.axial j i) -
    P.mean t x j l * P.expectation t x j (P.axial j i)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.Flow.centreDerivative {d n : ℕ} (P : Flow d n)
    (t : ℝ) (x : Vec d) (i : Fin d) : ℝ :=
  2 * Real.pi * t *
    ∑ j, P.p j * ∑ l, (P.matrix⁻¹ * P.A j) i l * P.covariance t x j i l

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.Flow.axisScore {d n : ℕ} (P : Flow d n) (t : ℝ) (x : Vec d)
    (i : Fin d) : ℝ :=
  ∑ j, P.p j * bilin (P.A j) (x - t • P.mean t x j) (Pi.single i 1)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.Flow.flux {d n : ℕ} (P : Flow d n) (t : ℝ) (x : Vec d) (i : Fin d) : ℝ :=
  P.product t x * P.centre t x i

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
noncomputable def KakeyaGaussianReadback.Flow.fluxDerivative {d n : ℕ} (P : Flow d n)
    (t : ℝ) (x : Vec d) (i : Fin d) : ℝ :=
  (-2 * Real.pi * P.product t x * P.axisScore t x i) * P.centre t x i +
    P.product t x * P.centreDerivative t x i

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.centre_formula {d n : ℕ} (P : Flow d n) (t : ℝ) (x : Vec d) (i : Fin d) :
    P.centre t x i = ∑ j, P.p j * ∑ l, (P.matrix⁻¹ * P.A j) i l * P.mean t x j l := by
  unfold Flow.centre meanVelocity
  change (P.matrix⁻¹ *ᵥ ∑ j, (P.p j • P.A j) *ᵥ P.mean t x j) i = _
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rfl

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.centre_directional_derivative {d n : ℕ} (P : Flow d n)
    (t : ℝ) (x : Vec d) (i : Fin d) :
    HasDerivAt (fun s : ℝ => P.centre t (x + s • Pi.single i 1) i)
      (P.centreDerivative t x i) 0 := by
  have hm (j : Fin n) (l : Fin d) :
      HasDerivAt (fun s : ℝ => P.mean t (x + s • Pi.single i 1) j l)
        (2 * Real.pi * t * P.covariance t x j i l) 0 := by
    exact normalizedMoment_directional_derivative (P.A j) (P.h.1 j).1 _ (P.h.1 j).2.2.1
      (P.hμ j) (coordMap l) (coordMap l).continuous x (Pi.single i 1) t
  simp_rw [P.centre_formula]
  have hs (j : Fin n) := HasDerivAt.fun_sum (u := Finset.univ)
    (fun l _ => (hm j l).const_mul ((P.matrix⁻¹ * P.A j) i l))
  have H := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hs j).const_mul (P.p j))
  convert H using 1
  unfold Flow.centreDerivative
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.product_directional_derivative {d n : ℕ} (P : Flow d n)
    (t : ℝ) (x : Vec d) (i : Fin d) :
    HasDerivAt (fun s : ℝ => P.product t (x + s • Pi.single i 1))
      (-2 * Real.pi * P.product t x * P.axisScore t x i) 0 := by
  let e : Vec d := Pi.single i 1
  let r (j : Fin n) := -2 * Real.pi *
    (bilin (P.A j) x e - t * bilin (P.A j) (P.mean t x j) e)
  have h (j : Fin n) :
      HasDerivAt (fun s : ℝ => fixedGaussian (P.A j) (P.μ j) t (x + s • e))
        (fixedGaussian (P.A j) (P.μ j) t (x + (0 : ℝ) • e) * r j) 0 := by
    have h₀ := spatial_derivative_score (P.A j) (P.h.1 j).1 (P.μ j)
      (P.h.1 j).2.2.1 (P.hμ j) x e t
    simpa only [r, Flow.mean, Flow.expectation, zero_smul, add_zero] using h₀
  have hp (j : Fin n) : 0 < fixedGaussian (P.A j) (P.μ j) t (x + (0 : ℝ) • e) :=
    fixedGaussian_pos _ (P.h.1 j).1 _ (P.hμ j) _ _
  have raw := product_derivative_scores
    (fun j s => fixedGaussian (P.A j) (P.μ j) t (x + s • e)) P.p r 0 hp h
  have hr : (∑ j, P.p j * r j) = -2 * Real.pi * P.axisScore t x i := by
    simp only [r, Flow.axisScore, bilin_sub_smul_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hr] at raw
  simpa [Flow.product, fixedProduct, e, mul_comm, mul_left_comm, mul_assoc] using raw

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.flux_directional_derivative {d n : ℕ} (P : Flow d n)
    (t : ℝ) (x : Vec d) (i : Fin d) :
    HasDerivAt (fun s : ℝ => P.flux t (x + s • Pi.single i 1) i)
      (P.fluxDerivative t x i) 0 := by
  have h := (P.product_directional_derivative t x i).mul (P.centre_directional_derivative t x i)
  change HasDerivAt (fun s : ℝ => P.flux t (x + s • Pi.single i 1) i) _ 0 at h
  simpa only [Flow.fluxDerivative, zero_smul, add_zero] using h

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.timeDerivative_formula {d n : ℕ} (P : Flow d n) (t : ℝ) (x : Vec d) :
    fixedProductTimeDerivative P.A P.μ P.p t x =
      (2 * Real.pi * P.product t x) *
        ((∑ j, P.p j * bilin (P.A j) x (P.mean t x j)) -
          t * ∑ j, P.p j * P.expectation t x j (quadMap (P.A j))) := by
  let r (j : Fin n) := 2 * Real.pi *
    (bilin (P.A j) x (P.mean t x j) - t * P.expectation t x j (quadMap (P.A j)))
  have hp (j : Fin n) : 0 < fixedGaussian (P.A j) (P.μ j) t x :=
    fixedGaussian_pos _ (P.h.1 j).1 _ (P.hμ j) _ _
  have hr (j : Fin n) :
      HasDerivAt (fun s => fixedGaussian (P.A j) (P.μ j) s x)
        (fixedGaussian (P.A j) (P.μ j) t x * r j) t :=
    time_derivative_score (P.A j) (P.h.1 j).1 _ (P.h.1 j).2.2.1 (P.hμ j) x t
  have h := (fixed_product_time_derivative P.A P.μ P.p (fun j => (P.h.1 j).1)
    (fun j => (P.h.1 j).2.2.1) P.hμ x t).unique (product_derivative_scores
      (fun j s => fixedGaussian (P.A j) (P.μ j) s x) P.p r t hp hr)
  change fixedProductTimeDerivative P.A P.μ P.p t x = _ at h
  rw [h]
  change P.product t x * ∑ j, P.p j * r j = _
  have he : (∑ j, P.p j * r j) = 2 * Real.pi *
      ((∑ j, P.p j * bilin (P.A j) x (P.mean t x j)) -
        t * ∑ j, P.p j * P.expectation t x j (quadMap (P.A j))) := by
    simp only [r, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  ring

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.axisScore_formula {d n : ℕ} (P : Flow d n) (t : ℝ)
    (x : Vec d) (i : Fin d) :
    P.axisScore t x i = (P.matrix *ᵥ (x - t • P.centre t x)) i := by
  have hcoord (j : Fin n) : bilin (P.A j) (x - t • P.mean t x j) (Pi.single i 1) =
      (P.A j *ᵥ (x - t • P.mean t x j)) i := by
    rw [bilin_comm (P.h.1 j).1.isHermitian]
    simp [bilin, single_dotProduct]
  simp only [Flow.axisScore, hcoord]
  have hvec : (∑ j, (P.p j • P.A j) *ᵥ (x - t • P.mean t x j)) =
      P.matrix *ᵥ (x - t • P.centre t x) := by
    have he : P.matrix *ᵥ P.centre t x = ∑ j, (P.p j • P.A j) *ᵥ P.mean t x j :=
      sum_mulVec_mean _ _ P.h.2.1
    simp_rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    rw [Finset.sum_sub_distrib, ← Matrix.sum_mulVec, ← Finset.smul_sum,
      he]
    rfl
  have he := congrFun hvec i
  simpa only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] using he

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.centreDerivative_sum {d n : ℕ} (P : Flow d n) (t : ℝ) (x : Vec d) :
    (∑ i, P.centreDerivative t x i) =
      2 * Real.pi * t * ∑ j, P.p j *
        (P.expectation t x j (quadMap (P.A j * P.matrix⁻¹ * P.A j)) -
          quad (P.A j * P.matrix⁻¹ * P.A j) (P.mean t x j)) := by
  simp only [Flow.centreDerivative, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  congr 1
  simp only [Flow.covariance, mul_sub, Finset.sum_sub_distrib]
  unfold Flow.axial
  rw [trace_mixed_moments _ _ _ (P.h.1 j).1.isHermitian, quad_trace_calc _ _ (P.h.1 j).1.isHermitian]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  have he := functional_bilin_eq_mean (P.expectation t x j) (P.A j) (Pi.single i 1)
  change P.expectation t x j (bilinMap (P.A j) (Pi.single i 1)) =
    bilin (P.A j) (P.mean t x j) (Pi.single i 1) at he
  rw [he, bilin_comm (P.h.1 j).1.isHermitian]
  simp [bilin, single_dotProduct, mul_assoc]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.transport_balance {d n : ℕ} (P : Flow d n) (t : ℝ) (x : Vec d) :
    fixedProductTimeDerivative P.A P.μ P.p t x + ∑ i, P.fluxDerivative t x i =
      -2 * Real.pi * t * P.product t x *
        ((∑ j, P.p j * (P.expectation t x j (quadMap (P.A j)) -
          P.expectation t x j (quadMap (P.A j * P.matrix⁻¹ * P.A j)) +
          quad (P.A j * P.matrix⁻¹ * P.A j) (P.mean t x j))) -
          quad P.matrix (P.centre t x)) := by
  have htime :
      (∑ j, P.p j * bilin (P.A j) x (P.mean t x j)) = bilin P.matrix x (P.centre t x) := by
    unfold bilin
    change _ = x ⬝ᵥ (∑ j, P.p j • P.A j) *ᵥ meanVelocity _ _
    rw [sum_mulVec_mean _ _ P.h.2.1, dotProduct_sum]
    simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have haxis :
      ∑ i, P.axisScore t x i * P.centre t x i =
        bilin P.matrix x (P.centre t x) - t * quad P.matrix (P.centre t x) := by
    have hs : P.matrix.IsHermitian :=
      (Matrix.posSemidef_sum Finset.univ fun j _ => (P.h.1 j).1.smul (P.h.1 j).2.2.2.le).isHermitian
    calc
      _ = bilin P.matrix (x - t • P.centre t x) (P.centre t x) := by
        rw [bilin_comm hs]
        simp [Flow.axisScore_formula, bilin, dotProduct, mul_comm]
      _ = _ := bilin_sub_smul_left _ _ _ _ _
  rw [P.timeDerivative_formula, htime]
  simp only [Flow.fluxDerivative, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [haxis, P.centreDerivative_sum]
  simp_rw [Matrix.mul_assoc, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring


open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Growth.bounded {d : ℕ} {f : Vec d → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, |f x| ≤ B) :
    KakeyaPolynomialReadback.PolynomialGrowth f :=
  ⟨B, hB, 0, fun x => by simpa using h x⟩

open KakeyaGaussianReadback KakeyaGaussianReadback.Growth in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Growth.const {d : ℕ} (C : ℝ) :
    KakeyaPolynomialReadback.PolynomialGrowth (fun _ : Vec d => C) :=
  bounded (abs_nonneg C) fun _ => le_rfl

open KakeyaGaussianReadback KakeyaGaussianReadback.Growth in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Growth.coord {d : ℕ} (i : Fin d) :
    KakeyaPolynomialReadback.PolynomialGrowth (fun x : Vec d => x i) := by
  refine ⟨1, zero_le_one, 1, fun x => ?_⟩
  have h := norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at h
  simpa using h.trans (le_add_of_nonneg_left zero_le_one)

open KakeyaGaussianReadback KakeyaGaussianReadback.Growth in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Growth.add {d : ℕ} {f g : Vec d → ℝ}
    (hf : KakeyaPolynomialReadback.PolynomialGrowth f)
    (hg : KakeyaPolynomialReadback.PolynomialGrowth g) :
    KakeyaPolynomialReadback.PolynomialGrowth (fun x => f x + g x) := by
  obtain ⟨B, hB, N, hf⟩ := hf
  obtain ⟨C, hC, M, hg⟩ := hg
  refine ⟨B+C, add_nonneg hB hC, max N M, fun x => ?_⟩
  have hx : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hN : (N : ℝ) ≤ ((max N M : ℕ) : ℝ) := by exact_mod_cast le_max_left N M
  have hM : (M : ℝ) ≤ ((max N M : ℕ) : ℝ) := by exact_mod_cast le_max_right N M
  calc
    _ ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ B * (1 + ‖x‖) ^ ((max N M : ℕ) : ℝ) + C * (1 + ‖x‖) ^ ((max N M : ℕ) : ℝ) :=
      add_le_add ((hf x).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hN) hB))
        ((hg x).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hM) hC))
    _ = _ := by ring

open KakeyaGaussianReadback KakeyaGaussianReadback.Growth in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Growth.mul {d : ℕ} {f g : Vec d → ℝ}
    (hf : KakeyaPolynomialReadback.PolynomialGrowth f)
    (hg : KakeyaPolynomialReadback.PolynomialGrowth g) :
    KakeyaPolynomialReadback.PolynomialGrowth (fun x => f x * g x) := by
  obtain ⟨B, hB, N, hf⟩ := hf
  obtain ⟨C, hC, M, hg⟩ := hg
  refine ⟨B*C, mul_nonneg hB hC, N+M, fun x => ?_⟩
  have hx : 0 < 1 + ‖x‖ := by positivity
  rw [abs_mul, Nat.cast_add, Real.rpow_add hx]
  exact (mul_le_mul (hf x) (hg x) (abs_nonneg _)
    (mul_nonneg hB (Real.rpow_nonneg hx.le _))).trans_eq (by ring)

open KakeyaGaussianReadback KakeyaGaussianReadback.Growth in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Growth.sub {d : ℕ} {f g : Vec d → ℝ}
    (hf : KakeyaPolynomialReadback.PolynomialGrowth f)
    (hg : KakeyaPolynomialReadback.PolynomialGrowth g) :
    KakeyaPolynomialReadback.PolynomialGrowth (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using add hf (mul (const (-1)) hg)

open KakeyaGaussianReadback KakeyaGaussianReadback.Growth in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Growth.sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Vec d → ℝ)
    (h : ∀ j ∈ s, KakeyaPolynomialReadback.PolynomialGrowth (f j)) :
    KakeyaPolynomialReadback.PolynomialGrowth (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (d := d) 0)
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))


open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.expectation_bounded {d n : ℕ} (P : Flow d n) (t : ℝ) (j : Fin n)
    (g : C(Vec d, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |P.expectation t x j g| ≤ C := by
  obtain ⟨K,hK,hμ⟩ := (P.h.1 j).2.2.1
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn g.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  exact functional_bound_on_support (P.A j) (P.h.1 j).1 (P.μ j) (P.h.1 j).2.2.1
    (P.hμ j) t x g K hμ (max C 0) (fun y hy =>
      (by simpa [Real.norm_eq_abs] using hC y hy : |g y| ≤ C).trans (le_max_left _ _))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.expectation_growth {d n : ℕ} (P : Flow d n) (t : ℝ) (j : Fin n)
    (g : C(Vec d, ℝ)) :
    KakeyaPolynomialReadback.PolynomialGrowth (fun x => P.expectation t x j g) := by
  obtain ⟨C,hC,h⟩ := P.expectation_bounded t j g
  exact Growth.bounded hC h

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.centre_growth {d n : ℕ} (P : Flow d n) (t : ℝ) (i : Fin d) :
    KakeyaPolynomialReadback.PolynomialGrowth (fun x => P.centre t x i) := by
  simp_rw [P.centre_formula]
  exact Growth.sum _ _ fun j _ => Growth.mul (Growth.const _) (Growth.sum _ _ fun l _ =>
    Growth.mul (Growth.const _) (P.expectation_growth t j (coordMap l)))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.centreDerivative_growth {d n : ℕ} (P : Flow d n) (t : ℝ) (i : Fin d) :
    KakeyaPolynomialReadback.PolynomialGrowth (fun x => P.centreDerivative t x i) :=
  Growth.mul (Growth.const _) (Growth.sum _ _ fun j _ => Growth.mul (Growth.const _)
    (Growth.sum _ _ fun l _ => Growth.mul (Growth.const _) (Growth.sub
      (P.expectation_growth t j (coordMap l * P.axial j i))
      (Growth.mul (P.expectation_growth t j (coordMap l)) (P.expectation_growth t j (P.axial j i))))))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.axisScore_growth {d n : ℕ} (P : Flow d n) (t : ℝ) (i : Fin d) :
    KakeyaPolynomialReadback.PolynomialGrowth (fun x => P.axisScore t x i) := by
  simp_rw [Flow.axisScore, bilin_sub_smul_left, bilin, dotProduct]
  exact Growth.sum _ _ fun j _ => Growth.mul (Growth.const _)
    (Growth.sub (Growth.sum _ _ fun k _ => Growth.mul (Growth.coord k) (Growth.const _))
      (Growth.mul (Growth.const _) (Growth.sum _ _ fun k _ =>
        Growth.mul (P.expectation_growth t j (coordMap k)) (Growth.const _))))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.product_times_growth {d n : ℕ} (hd : 1 ≤ d) (P : Flow d n) (t : ℝ)
    (g : Vec d → ℝ) (hg : KakeyaPolynomialReadback.PolynomialGrowth g) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |P.product t x * g x| ≤ C * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  obtain ⟨B,hB,M,hMg⟩ := hg
  obtain ⟨D,hD,hR⟩ := fixedProduct_rapid_decrease hd P.A P.μ P.p (fun j => (P.h.1 j).1)
    (fun j => (P.h.1 j).2.2.1) (fun j => (P.h.1 j).2.2.2.le) P.h.2.1 t (N+M)
  refine ⟨D*B, mul_nonneg hD hB, fun x => ?_⟩
  have hRx := hR x
  change |P.product t x| ≤ D * (1 + ‖x‖) ^ (-((N+M : ℕ) : ℝ)) at hRx
  have hx : 0 < 1 + ‖x‖ := by positivity
  rw [abs_mul]
  refine (mul_le_mul hRx (hMg x) (abs_nonneg _) (mul_nonneg hD (Real.rpow_nonneg hx.le _))).trans_eq ?_
  rw [Nat.cast_add]
  calc
    _ = D * B * ((1 + ‖x‖) ^ (-((N : ℝ) + M)) * (1 + ‖x‖) ^ (M : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hx, show -((N : ℝ) + M) + M = -(N : ℝ) by ring]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.expectation_measurable {d n : ℕ} (P : Flow d n) (t : ℝ) (j : Fin n)
    (g : C(Vec d, ℝ)) : Measurable (fun x => P.expectation t x j g) := by
  have hc : Continuous (fun z : Vec d × Vec d => g z.2 * gaussian (P.A j) t z.1 z.2) :=
    (g.continuous.comp continuous_snd).mul (gaussian_continuous (P.A j) t)
  have hi := (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := P.μ j)).measurable
  exact hi.div (fixedGaussian_measurable (P.A j) (P.μ j) t)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.centre_measurable {d n : ℕ} (P : Flow d n) (t : ℝ) (i : Fin d) :
    Measurable (fun x => P.centre t x i) := by
  simp_rw [P.centre_formula, Flow.mean, posteriorMean]
  apply Finset.measurable_sum
  intro j _
  have hm : Measurable (fun x => ∑ l, (P.matrix⁻¹ * P.A j) i l *
      P.expectation t x j (coordMap l)) :=
    Finset.measurable_sum _ fun l _ => measurable_const.mul (P.expectation_measurable t j (coordMap l))
  exact measurable_const.mul hm

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.fluxDerivative_measurable {d n : ℕ} (P : Flow d n) (t : ℝ) (i : Fin d) :
    Measurable (fun x => P.fluxDerivative t x i) := by
  have hu : Measurable (P.product t) := fixedProduct_measurable P.A P.μ P.p t
  have hcenD : Measurable (fun x => P.centreDerivative t x i) := by
    have hm (j : Fin n) : Measurable (fun x : Vec d =>
        ∑ l, (P.matrix⁻¹ * P.A j) i l * P.covariance t x j i l) := by
      refine Finset.measurable_sum (f := fun l x =>
        (P.matrix⁻¹ * P.A j) i l * P.covariance t x j i l) Finset.univ ?_
      intro l _
      have hh : Measurable (fun x => P.covariance t x j i l) :=
        (P.expectation_measurable t j (coordMap l * P.axial j i)).sub
          ((P.expectation_measurable t j (coordMap l)).mul (P.expectation_measurable t j (P.axial j i)))
      exact measurable_const.mul hh
    have hsum : Measurable (fun x : Vec d => ∑ j, P.p j *
        ∑ l, (P.matrix⁻¹ * P.A j) i l * P.covariance t x j i l) :=
      Finset.measurable_sum (f := fun j x => P.p j *
        ∑ l, (P.matrix⁻¹ * P.A j) i l * P.covariance t x j i l) Finset.univ
        fun j _ => measurable_const.mul (hm j)
    exact measurable_const.mul hsum
  have haxis : Measurable (fun x => P.axisScore t x i) := by
    simp_rw [Flow.axisScore, bilin_sub_smul_left]
    exact Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (((continuous_bilin_right (P.A j) (Pi.single i 1)).measurable).sub
        (measurable_const.mul (by
          have h := P.expectation_measurable t j (P.axial j i)
          have he (x) : P.expectation t x j (P.axial j i) =
              bilin (P.A j) (P.mean t x j) (Pi.single i 1) :=
            functional_bilin_eq_mean _ _ _
          change Measurable (fun x => bilin (P.A j) (P.mean t x j) (Pi.single i 1))
          simpa only [he] using h)))
  exact (((measurable_const.mul hu).mul haxis).mul (P.centre_measurable t i)).add (hu.mul hcenD)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.fluxDerivative_growth_factor {d n : ℕ} (P : Flow d n) (t : ℝ) (i : Fin d) :
    KakeyaPolynomialReadback.PolynomialGrowth
      (fun x => (-2 * Real.pi * P.axisScore t x i) * P.centre t x i + P.centreDerivative t x i) :=
  Growth.add (Growth.mul (Growth.mul (Growth.const _) (P.axisScore_growth t i)) (P.centre_growth t i))
    (P.centreDerivative_growth t i)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.fluxDerivative_rapid {d n : ℕ} (hd : 1 ≤ d) (P : Flow d n)
    (t : ℝ) (i : Fin d) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖P.fluxDerivative t x i‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, h⟩ := P.product_times_growth hd t _ (P.fluxDerivative_growth_factor t i) N
  refine ⟨C,hC,fun x => ?_⟩
  rw [Real.norm_eq_abs]
  have he : P.fluxDerivative t x i = P.product t x *
      ((-2 * Real.pi * P.axisScore t x i) * P.centre t x i + P.centreDerivative t x i) := by
    unfold Flow.fluxDerivative
    ring
  rw [he]
  exact h x

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.fluxDerivative_integrable {d n : ℕ} (hd : 1 ≤ d) (P : Flow d n)
    (t : ℝ) (i : Fin d) : Integrable (fun x => P.fluxDerivative t x i) := by
  let N := Module.finrank ℝ (Vec d) + 1
  have hN : (Module.finrank ℝ (Vec d) : ℝ) < (N : ℝ) := by
    dsimp [N]
    norm_num
  obtain ⟨C, _, h⟩ := P.fluxDerivative_rapid hd t i N
  exact ((integrable_one_add_norm hN).const_mul C).mono'
    (P.fluxDerivative_measurable t i).aestronglyMeasurable (Filter.Eventually.of_forall h)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.flux_integral_zero {d n : ℕ} (hd : 1 ≤ d) (P : Flow d n)
    (t : ℝ) (i : Fin d) : ∫ x, P.fluxDerivative t x i = 0 := by
  let e : Vec d := Pi.single i 1
  let N := Module.finrank ℝ (Vec d) + 1
  have hN : (Module.finrank ℝ (Vec d) : ℝ) < (N : ℝ) := by dsimp [N]; norm_num
  have hmeas : Measurable (fun x => P.flux t x i) :=
    (fixedProduct_measurable P.A P.μ P.p t).mul (P.centre_measurable t i)
  obtain ⟨C, _, hC⟩ := P.product_times_growth hd t _ (P.centre_growth t i) N
  have hi : Integrable (fun x => P.flux t x i) :=
    ((integrable_one_add_norm hN).const_mul C).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Flow.flux, Real.norm_eq_abs] using hC x)
  obtain ⟨D, hD, hD'⟩ := P.fluxDerivative_rapid hd t i N
  let bound (x : Vec d) := (D / (2 : ℝ) ^ (-(N : ℝ))) * (1 + ‖x‖) ^ (-(N : ℝ))
  have hb : Integrable bound := (integrable_one_add_norm hN).const_mul _
  have hbShift : ∀ᵐ x ∂volume, ∀ s ∈ Metric.closedBall (0 : ℝ) 1,
      ‖P.fluxDerivative t (x + s • e) i‖ ≤ bound x := by
    apply Filter.Eventually.of_forall
    intro x s hs
    have hs' : |s| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hs
    have hen : ‖e‖ = 1 := by dsimp [e]; rw [Pi.norm_single]; norm_num
    have hw := norm_sub_le (x + s • e) (s • e)
    rw [add_sub_cancel_right, norm_smul, hen, mul_one, Real.norm_eq_abs] at hw
    have hrel : (1 + ‖x‖) / 2 ≤ 1 + ‖x + s • e‖ := by
      linarith [norm_nonneg (x + s • e)]
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + ‖x‖) / 2) hrel
      (neg_nonpos.mpr (Nat.cast_nonneg N))
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2)] at hpow
    refine (hD' _).trans (mul_le_mul_of_nonneg_left hpow hD |>.trans_eq ?_)
    dsimp [bound]
    ring
  have hder (x : Vec d) (s : ℝ) :
      HasDerivAt (fun u : ℝ => P.flux t (x + u • e) i)
        (P.fluxDerivative t (x + s • e) i) s := by
    have hu : HasDerivAt (fun u : ℝ => u - s) 1 s := by
      simpa using (hasDerivAt_id s).sub_const s
    have h := P.flux_directional_derivative t (x + s • e) i
    have hz : (fun u : ℝ => u - s) s = 0 := sub_self s
    have h' : HasDerivAt
      (fun u : ℝ => P.flux t (x + s • e + u • e) i)
      (P.fluxDerivative t (x + s • e) i) ((fun u : ℝ => u-s) s) := by rw [hz]; exact h
    have H := h'.comp (h := fun u : ℝ => u - s) s hu
    have he : (fun u : ℝ => x + s • e + (u-s) • e) = fun u => x + u • e := by
      funext u
      rw [sub_smul]
      abel
    have he' : (fun u : ℝ => P.flux t (x + s • e + (u - s) • e) i) =
        fun u => P.flux t (x + u • e) i := congrArg (fun f : ℝ → Vec d => fun u => P.flux t (f u) i) he
    simpa only [Function.comp_def, mul_one, he'] using H
  exact integral_directional_derivative_zero _ _ bound e hmeas
    (P.fluxDerivative_measurable t i) hi hb hbShift hder

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.Flow.qDerivative_nonpositive {d n : ℕ} (hd : 1 ≤ d) (P : Flow d n)
    (t : ℝ) (ht : 0 ≤ t) : ∫ x, fixedProductTimeDerivative P.A P.μ P.p t x ≤ 0 := by
  have hdint := (qFixedReal_time_derivative_data hd P.A P.μ P.p (fun j => (P.h.1 j).1)
    (fun j => (P.h.1 j).2.2.1) (fun j => (P.h.1 j).2.2.2.le) P.h.2.1 P.hμ t).1
  have hi (i : Fin d) := P.fluxDerivative_integrable hd t i
  have hf (x : Vec d) : fixedProductTimeDerivative P.A P.μ P.p t x +
      ∑ i, P.fluxDerivative t x i ≤ 0 := by
    rw [P.transport_balance]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (functional_dissipation_nonneg P.A P.p
      (P.expectation t x) (fun j => (P.h.1 j).1) (fun j => (P.h.1 j).2.2.2.le)
      P.h.2.1 P.h.2.2 (fun j r => fixedFunctional_const (P.A j) (P.h.1 j).1 _ _ (P.hμ j) t x r)
      (fun j g hg => fixedFunctional_nonneg (P.A j) (P.h.1 j).1 _ _ (P.hμ j) t x g hg))
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos])
      (fixedProduct_nonneg P.A P.μ P.p t x)
  have H := integral_nonpos (μ := (volume : Measure (Vec d))) hf
  rw [integral_add hdint (integrable_finsetSum _ fun i _ => hi i),
    integral_finsetSum _ (fun i _ => hi i)] at H
  simp only [P.flux_integral_zero hd t, Finset.sum_const_zero, add_zero] at H
  exact H

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.proveProposition31 : proposition31 := by
  intro d n hd _ A μ p h
  have hμfin (j : Fin n) : IsFiniteMeasure (μ j) := (h.1 j).2.1
  by_cases hzero : ∃ j, μ j = 0
  · obtain ⟨j,hj⟩ := hzero
    have he (t : ℝ) : QFixed A μ p t = 0 := by
      unfold QFixed
      have hz (x : Vec d) : (∏ i, fixedGaussian (A i) (μ i) t x ^ p i) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        rw [hj, fixedGaussian, integral_zero_measure, Real.zero_rpow (h.1 j).2.2.2.ne']
      simp [hz]
    intro s _ t _ _
    rw [he, he]
  · push Not at hzero
    let P : Flow d n := ⟨A, μ, p, h, hzero⟩
    have hdiff (t : ℝ) := qFixedReal_time_derivative hd A μ p (fun j => (h.1 j).1)
      (fun j => (h.1 j).2.2.1) (fun j => (h.1 j).2.2.2.le) h.2.1 hzero t
    have hmono : AntitoneOn (qFixedReal A μ p) (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun t _ => (hdiff t).continuousAt.continuousWithinAt)
        (fun t _ => (hdiff t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [(hdiff t).deriv]
      exact P.qDerivative_nonpositive hd t (interior_subset ht)
    intro s hs t ht hst
    rw [QFixed_eq_ofReal hd A μ p (fun j => (h.1 j).1) (fun j => (h.1 j).2.2.1)
        (fun j => (h.1 j).2.2.2.le) h.2.1 s,
      QFixed_eq_ofReal hd A μ p (fun j => (h.1 j).1) (fun j => (h.1 j).2.2.1)
        (fun j => (h.1 j).2.2.2.le) h.2.1 t]
    exact ENNReal.ofReal_le_ofReal (hmono hs ht hst)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped Matrix BigOperators ENNReal in
theorem KakeyaGaussianReadback.proveCorollary32 : corollary32 :=
  corollary32_of_proposition31 proveProposition31



open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
def KakeyaGaussianReadback.loomisWhitneyMatrix {d : ℕ} (j : Fin d) : SqMat d :=
  Matrix.diagonal fun i => if j = i then 0 else 1

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
noncomputable def KakeyaGaussianReadback.loomisWhitneyExponent (d : ℕ) : ℝ := 1 / ((d : ℝ) - 1)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
noncomputable def KakeyaGaussianReadback.loomisWhitneyGaussianProduct {d : ℕ} (S : Fin d → Finset (Vec d))
    (x : Vec d) : ℝ :=
  ∏ j, ∑ v ∈ S j, gaussian (loomisWhitneyMatrix j) 1 x v

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
def KakeyaGaussianReadback.gaussianLoomisWhitney17 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ S : Fin d → Finset (Vec d),
    eLpNorm (loomisWhitneyGaussianProduct S) (ENNReal.ofReal (loomisWhitneyExponent d)) volume ≤
      ENNReal.ofReal (C * ∏ j, ((S j).card : ℝ))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
noncomputable def KakeyaGaussianReadback.countingAtoms {d : ℕ} (S : Finset (Vec d)) : Measure (Vec d) :=
  ∑ v ∈ S, Measure.dirac v

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.countingAtoms_apply {d : ℕ} (S : Finset (Vec d)) {U : Set (Vec d)} :
    countingAtoms S U = ∑ v ∈ S, Measure.dirac v U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [countingAtoms]
  | @insert v S hv ih =>
    simp only [countingAtoms, Finset.sum_insert hv, add_apply] at ih ⊢
    rw [ih]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.countingAtoms_mass {d : ℕ} (S : Finset (Vec d)) :
    countingAtoms S Set.univ = (S.card : ℝ≥0∞) := by
  rw [countingAtoms_apply S]
  simp

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.countingAtoms_finite {d : ℕ} (S : Finset (Vec d)) :
    IsFiniteMeasure (countingAtoms S) :=
  ⟨by rw [countingAtoms_mass]; exact ENNReal.natCast_lt_top _⟩

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.countingAtoms_compact {d : ℕ} (S : Finset (Vec d)) :
    CompactlyCarried (countingAtoms S) := by
  refine ⟨(S : Set (Vec d)), S.finite_toSet.isCompact, ?_⟩
  rw [countingAtoms_apply S]
  apply Finset.sum_eq_zero
  intro v hv
  have hvc : v ∉ (S : Set (Vec d))ᶜ := by simpa using hv
  rw [Measure.dirac_apply, Set.indicator_of_notMem hvc]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.fixedGaussian_countingAtoms {d : ℕ} (A : SqMat d) (S : Finset (Vec d))
    (t : ℝ) (x : Vec d) :
    fixedGaussian A (countingAtoms S) t x = ∑ v ∈ S, gaussian A t x v := by
  unfold fixedGaussian countingAtoms
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.loomisWhitneyMatrix_nonnegative {d : ℕ} (j : Fin d) :
    (loomisWhitneyMatrix j).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℝ) ≤ if j = i then 0 else 1
  split <;> norm_num

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.loomisWhitneyMatrix_le_one {d : ℕ} (j : Fin d) :
    ((1 : SqMat d) - loomisWhitneyMatrix j).PosSemidef := by
  have he : (1 : SqMat d) - loomisWhitneyMatrix j =
      Matrix.diagonal (fun i => if j = i then 1 else 0) := by
    ext i k
    by_cases hik : i = k
    · subst k
      by_cases hji : j = i <;> simp [loomisWhitneyMatrix, hji]
    · simp [loomisWhitneyMatrix, Matrix.diagonal_apply_ne _ hik, Matrix.one_apply_ne hik]
  rw [he]
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℝ) ≤ if j = i then 1 else 0
  split <;> norm_num

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.loomisWhitneyExponent_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < loomisWhitneyExponent d := by
  have h : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  unfold loomisWhitneyExponent
  positivity

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.loomisWhitney_weighted {d : ℕ} (hd : 2 ≤ d) :
    weighted (loomisWhitneyMatrix (d := d)) (fun _ => loomisWhitneyExponent d) = 1 := by
  classical
  let q := loomisWhitneyExponent d
  ext i k
  simp only [weighted, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hik : i = k
  · subst k
    have he (j : Fin d) :
        q * loomisWhitneyMatrix j i i = q - if j = i then q else 0 := by
      by_cases hji : j = i <;> simp [loomisWhitneyMatrix, hji]
    change (∑ j : Fin d, q * loomisWhitneyMatrix j i i) = (1 : SqMat d) i i
    simp_rw [he]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply_eq]
    have h : ((d : ℝ) - 1) ≠ 0 := by
      have h' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
      linarith
    unfold q loomisWhitneyExponent
    field_simp
  · simp [loomisWhitneyMatrix, Matrix.diagonal_apply_ne _ hik, Matrix.one_apply_ne hik]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.loomisWhitneyAssumptions {d : ℕ} (hd : 2 ≤ d) (S : Fin d → Finset (Vec d)) :
    FixedAssumptions loomisWhitneyMatrix (fun j => countingAtoms (S j))
      (fun _ => loomisWhitneyExponent d) := by
  refine ⟨fun j => ⟨loomisWhitneyMatrix_nonnegative j, countingAtoms_finite (S j),
    countingAtoms_compact (S j), loomisWhitneyExponent_pos hd⟩, ?_, ?_⟩
  · rw [loomisWhitney_weighted hd, Matrix.det_one]
    norm_num
  · rw [loomisWhitney_weighted hd]
    exact loomisWhitneyMatrix_le_one

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.loomisWhitneyGaussianProduct_nonnegative {d : ℕ} (S : Fin d → Finset (Vec d))
    (x : Vec d) : 0 ≤ loomisWhitneyGaussianProduct S x :=
  Finset.prod_nonneg fun _ _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.realProdPow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (q : ℝ) : (∏ i ∈ s, f i) ^ q = ∏ i ∈ s, f i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i) (Finset.prod_nonneg fun j _ => hf j), ih]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.loomisWhitneyGaussianProduct_measurable {d : ℕ} (S : Fin d → Finset (Vec d)) :
    Measurable (loomisWhitneyGaussianProduct S) := by
  unfold loomisWhitneyGaussianProduct
  refine Finset.measurable_prod (f := fun j x => ∑ v ∈ S j, gaussian (loomisWhitneyMatrix j) 1 x v)
    Finset.univ ?_
  intro j _
  refine Finset.measurable_sum (f := fun v x => gaussian (loomisWhitneyMatrix j) 1 x v) (S j) ?_
  intro v _
  exact ((gaussian_continuous (loomisWhitneyMatrix j) 1).comp
    (continuous_id.prodMk continuous_const)).measurable

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.loomisWhitney_norm_eq_Q {d : ℕ} (hd : 2 ≤ d) (S : Fin d → Finset (Vec d)) :
    eLpNorm (loomisWhitneyGaussianProduct S) (ENNReal.ofReal (loomisWhitneyExponent d)) volume =
      QFixed loomisWhitneyMatrix (fun j => countingAtoms (S j))
        (fun _ => loomisWhitneyExponent d) 1 ^ (loomisWhitneyExponent d)⁻¹ := by
  let q := loomisWhitneyExponent d
  have hq : 0 < q := loomisWhitneyExponent_pos hd
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
    (loomisWhitneyGaussianProduct_measurable S).aestronglyMeasurable]
  rw [ENNReal.toReal_ofReal hq.le, one_div]
  congr 1
  unfold QFixed
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, Real.norm_of_nonneg (loomisWhitneyGaussianProduct_nonnegative S x)]
  rw [ENNReal.ofReal_rpow_of_nonneg (loomisWhitneyGaussianProduct_nonnegative S x) hq.le]
  congr 1
  simp_rw [fixedGaussian_countingAtoms]
  unfold loomisWhitneyGaussianProduct
  exact realProdPow Finset.univ _ (fun _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)) q

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.gaussianLoomisWhitney_constant_one (d : ℕ) (hd : 2 ≤ d)
    (S : Fin d → Finset (Vec d)) :
    eLpNorm (loomisWhitneyGaussianProduct S) (ENNReal.ofReal (loomisWhitneyExponent d)) volume ≤
      ENNReal.ofReal (∏ j, ((S j).card : ℝ)) := by
  let q := loomisWhitneyExponent d
  let R : ℝ := ∏ j, ((S j).card : ℝ)
  have hq : 0 < q := loomisWhitneyExponent_pos hd
  have hR : 0 ≤ R := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  obtain ⟨h1, h0⟩ := proveCorollary32 d d (by omega) (by omega)
    loomisWhitneyMatrix (fun j => countingAtoms (S j)) (fun _ => q) (loomisWhitneyAssumptions hd S)
  have h0' : QFixed loomisWhitneyMatrix (fun j => countingAtoms (S j)) (fun _ => q) 0 =
      ENNReal.ofReal R ^ q := by
    rw [h0, loomisWhitney_weighted hd, Matrix.det_one, div_one, Real.sqrt_one, one_mul,
      ENNReal.ofReal_rpow_of_nonneg hR hq.le]
    congr 1
    simp_rw [countingAtoms_mass, ENNReal.toReal_natCast]
    symm
    exact realProdPow Finset.univ _ (fun j => Nat.cast_nonneg (S j).card) q
  rw [loomisWhitney_norm_eq_Q hd]
  change _ ≤ ENNReal.ofReal R
  calc
    _ ≤ (ENNReal.ofReal R ^ q) ^ q⁻¹ :=
      ENNReal.rpow_le_rpow (h0' ▸ h1) (inv_nonneg.mpr hq.le)
    _ = ENNReal.ofReal R := ENNReal.rpow_rpow_inv hq.ne' _

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.proveGaussianLoomisWhitney17 : gaussianLoomisWhitney17 := by
  intro d hd
  refine ⟨1, zero_lt_one, fun S => ?_⟩
  simpa only [one_mul] using gaussianLoomisWhitney_constant_one d hd S



open KakeyaGaussianReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators ENNReal Matrix in
noncomputable def KakeyaGaussianReadback.vectorMean {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (V : Ω → Vec d) : Vec d :=
  fun i => ∫ w, V w i ∂μ

open KakeyaGaussianReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.quad_coordinates {d : ℕ} (D : SqMat d) (v : Vec d) :
    quad D v = ∑ i, ∑ j, D i j * (v i * v j) := by
  unfold quad dotProduct Matrix.mulVec
  simp_rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

open KakeyaGaussianReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators ENNReal Matrix in
noncomputable def KakeyaGaussianReadback.covQuad {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (D : SqMat d) (V : Ω → Vec d) : ℝ :=
  ∑ i, ∑ j, D i j * covariance (fun w => V w i) (fun w => V w j) μ

open KakeyaGaussianReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.quad_integrable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} (D : SqMat d) (V : Ω → Vec d)
    (hV : ∀ i, MemLp (fun w => V w i) 2 μ) :
    Integrable (fun w => quad D (V w)) μ := by
  simp_rw [quad_coordinates]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  exact ((hV i).integrable_mul (hV j)).const_mul _

open KakeyaGaussianReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.integral_quad_eq_mean_cov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : SqMat d) (V : Ω → Vec d)
    (hV : ∀ i, MemLp (fun w => V w i) 2 μ) :
    (∫ w, quad D (V w) ∂μ) = quad D (vectorMean μ V) + covQuad μ D V := by
  simp_rw [quad_coordinates, covQuad]
  rw [integral_finsetSum]
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, covariance_eq_sub (hV i) (hV j)]
      simp only [vectorMean, Pi.mul_apply]
      ring
    · intro j _
      exact ((hV i).integrable_mul (hV j)).const_mul _
  · intro i _
    exact integrable_finsetSum _ fun j _ => ((hV i).integrable_mul (hV j)).const_mul _

open KakeyaGaussianReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.integral_quad_centered_eq_cov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : SqMat d) (V : Ω → Vec d)
    (hV : ∀ i, MemLp (fun w => V w i) 2 μ) :
    (∫ w, quad D (V w - vectorMean μ V) ∂μ) = covQuad μ D V := by
  simp_rw [quad_coordinates, covQuad, covariance, Pi.sub_apply, vectorMean]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl (fun _ _ => integral_const_mul ..)
    · intro j _
      exact (((hV i).sub (memLp_const _)).integrable_mul
        ((hV j).sub (memLp_const _))).const_mul _
  · exact fun i _ => integrable_finsetSum _ fun j _ =>
      (((hV i).sub (memLp_const _)).integrable_mul
        ((hV j).sub (memLp_const _))).const_mul _

open KakeyaGaussianReadback in
open MeasureTheory ProbabilityTheory in
open scoped BigOperators ENNReal Matrix in
theorem KakeyaGaussianReadback.quad_sum_samples {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {d : ℕ} (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (D : SqMat d) (V : ∀ i, Ω i → Vec d)
    (hV : ∀ i j, MemLp (fun w => V i w j) 2 (μ i)) :
    (∫ w, quad D (∑ i, V i (w i)) ∂Measure.pi μ) =
      quad D (∑ i, vectorMean (μ i) (V i)) + ∑ i, covQuad (μ i) D (V i) := by
  classical
  have hLp (i : ι) (a : Fin d) : MemLp (fun w : ∀ j, Ω j => V i (w i) a) 2
      (Measure.pi μ) := (hV i a).comp_measurePreserving (measurePreserving_eval μ i)
  let W : (∀ i, Ω i) → Vec d := fun w => ∑ i, V i (w i)
  have hW (a : Fin d) : MemLp (fun w => W w a) 2 (Measure.pi μ) := by
    have he : (fun w => W w a) = ∑ i, fun w => V i (w i) a := by
      funext w
      simp only [W, Finset.sum_apply]
    rw [he]
    exact memLp_finsetSum' (μ := Measure.pi μ) (p := 2) Finset.univ (fun i _ => hLp i a)
  have hc (a b : Fin d) :
      covariance (fun w => W w a) (fun w => W w b) (Measure.pi μ) =
        ∑ i, covariance (fun w => V i w a) (fun w => V i w b) (μ i) := by
    simp only [W, Finset.sum_apply]
    rw [covariance_fun_sum_fun_sum (fun i => hLp i a) (fun i => hLp i b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · let pr (w : ∀ j, Ω j) : Ω i := w i
      have hMap : (Measure.pi μ).map pr = μ i := (measurePreserving_eval μ i).map_eq
      have ha : AEStronglyMeasurable (fun w => V i w a) ((Measure.pi μ).map pr) := by
        rw [hMap]
        exact (hV i a).aestronglyMeasurable
      have hb : AEStronglyMeasurable (fun w => V i w b) ((Measure.pi μ).map pr) := by
        rw [hMap]
        exact (hV i b).aestronglyMeasurable
      have h := covariance_map_fun ha hb (measurePreserving_eval μ i).measurable.aemeasurable
      rw [hMap] at h
      exact h.symm
    · intro j _ hji
      have h := iIndepFun_pi (μ := μ) (X := fun i (w : Ω i) => w)
        (fun _ => aemeasurable_id)
      have hInd := (h.indepFun hji.symm).comp₀
        (measurePreserving_eval μ i).measurable.aemeasurable
        (measurePreserving_eval μ j).measurable.aemeasurable
        (by rw [(measurePreserving_eval μ i).map_eq]; exact (hV i a).aemeasurable)
        (by rw [(measurePreserving_eval μ j).map_eq]; exact (hV j b).aemeasurable)
      exact hInd.covariance_eq_zero (hLp i a) (hLp j b)
    · simp
  change (∫ w, quad D (W w) ∂Measure.pi μ) = _
  rw [integral_quad_eq_mean_cov (Measure.pi μ) D W hW]
  have hm : vectorMean (Measure.pi μ) W = ∑ i, vectorMean (μ i) (V i) := by
    ext a
    simp only [vectorMean, W, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hLp i a).integrable (by norm_num)]
    exact Finset.sum_congr rfl fun i _ => integral_comp_eval (hV i a).aestronglyMeasurable
  rw [hm]
  congr 1
  simp_rw [covQuad, hc, Finset.mul_sum]
  let term (a b : Fin d) (i : ι) := D a b * covariance (fun w => V i w a) (fun w => V i w b) (μ i)
  calc
    (∑ a, ∑ b, ∑ i, term a b i) = ∑ a, ∑ i, ∑ b, term a b i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, term a b i := Finset.sum_comm



open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
abbrev KakeyaGaussianReadback.SampleIndex44 {n : ℕ} (m : Fin n → ℕ) := Σ j : Fin n, Fin (m j)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
theorem KakeyaGaussianReadback.sum_replicates44 {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (m : Fin n → ℕ) (x : Fin n → E) :
    (∑ i : SampleIndex44 m, x i.1) = ∑ j, (m j : ℝ) • x j := by
  simp [SampleIndex44, Fintype.sum_sigma, Nat.cast_smul_eq_nsmul]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
noncomputable def KakeyaGaussianReadback.matrixWeightedPolynomial44 {d n : ℕ} (M : Fin n → SqMat d) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin n) ℝ) :=
  fun a b => ∑ j, MvPolynomial.X j * MvPolynomial.C (M j a b)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
noncomputable def KakeyaGaussianReadback.meanWeightedPolynomial44 {d n : ℕ}
    (B : Fin n → SqMat d) (μ : Fin n → Measure (Vec d)) :
    Fin d → MvPolynomial (Fin n) ℝ :=
  fun a => ∑ j, MvPolynomial.X j * MvPolynomial.C ((vectorMean (μ j) (fun w => B j *ᵥ w)) a)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
noncomputable def KakeyaGaussianReadback.momentPolynomial44 {d n : ℕ} (M B : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) : MvPolynomial (Fin n) ℝ :=
  let W := matrixWeightedPolynomial44 M
  let v := meanWeightedPolynomial44 B μ
  W.det * (∑ j, MvPolynomial.X j * MvPolynomial.C (∫ w, quad (1 : SqMat d) w ∂μ j)) -
    (v ⬝ᵥ (W.adjugate *ᵥ v) +
      ∑ j, MvPolynomial.X j * ∑ a, ∑ b, W.adjugate a b * MvPolynomial.C
        (ProbabilityTheory.covariance (fun w => (B j *ᵥ w) a) (fun w => (B j *ᵥ w) b) (μ j)))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
noncomputable def KakeyaGaussianReadback.weightedSampleMean44 {d n : ℕ} (B : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) (p : Fin n → ℝ) : Vec d :=
  ∑ j, p j • vectorMean (μ j) (fun w => B j *ᵥ w)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
theorem KakeyaGaussianReadback.evalMomentPolynomial44 {d n : ℕ} (M B : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) (p : Fin n → ℝ) :
    MvPolynomial.eval p (momentPolynomial44 M B μ) =
      (weighted M p).det * (∑ j, p j * (∫ w, quad (1 : SqMat d) w ∂μ j)) -
      (quad (weighted M p).adjugate (weightedSampleMean44 B μ p) +
        ∑ j, p j * covQuad (μ j) (weighted M p).adjugate (fun w => B j *ᵥ w)) := by
  let φ : MvPolynomial (Fin n) ℝ →+* ℝ := MvPolynomial.eval p
  have hW : (matrixWeightedPolynomial44 M).map φ = weighted M p := by
    ext a b
    simp [φ, matrixWeightedPolynomial44, weighted, Matrix.sum_apply, Matrix.smul_apply]
  have hv : φ ∘ meanWeightedPolynomial44 B μ = weightedSampleMean44 B μ p := by
    funext a
    simp [φ, meanWeightedPolynomial44, weightedSampleMean44, Finset.sum_apply, Pi.smul_apply]
  have hW' : φ.mapMatrix (matrixWeightedPolynomial44 M) = weighted M p := hW
  have hAdj : ((matrixWeightedPolynomial44 M).adjugate).map φ = (weighted M p).adjugate :=
    (φ.map_adjugate _).trans (congrArg Matrix.adjugate hW')
  have hVec : φ ∘ ((matrixWeightedPolynomial44 M).adjugate *ᵥ meanWeightedPolynomial44 B μ) =
      (weighted M p).adjugate *ᵥ weightedSampleMean44 B μ p := by
    funext a
    change φ (((matrixWeightedPolynomial44 M).adjugate *ᵥ meanWeightedPolynomial44 B μ) a) = _
    rw [φ.map_mulVec, hAdj, hv]
  change φ (momentPolynomial44 M B μ) = _
  unfold momentPolynomial44
  simp only [map_sub, map_add, map_mul, map_sum, φ.map_det, RingHom.map_dotProduct, hW', hv, hVec,
    ← Matrix.map_apply, hAdj]
  simp only [φ, MvPolynomial.eval_X, MvPolynomial.eval_C, covQuad, quad]


open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
noncomputable def KakeyaGaussianReadback.momentInteger44 {d n : ℕ} (M B : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) (m : Fin n → ℕ) : ℝ :=
  let W := weighted M (fun j => (m j : ℝ))
  ∫ w : SampleIndex44 m → Vec d,
    W.det * (∑ i : SampleIndex44 m, quad (1 : SqMat d) (w i)) -
      quad W.adjugate (∑ i : SampleIndex44 m, B i.1 *ᵥ w i)
    ∂Measure.pi (fun i : SampleIndex44 m => μ i.1)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
theorem KakeyaGaussianReadback.compactMomentLp44 {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : CompactlyCarried μ)
    (f : Ω → ℝ) (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨K, hK, hKc⟩ := hμ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.norm.continuousOn
  refine MemLp.of_bound hf.measurable.aestronglyMeasurable C ?_
  filter_upwards [ae_iff.mpr hKc] with w hw
  simpa only [Real.norm_eq_abs, abs_abs] using hC w hw

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
theorem KakeyaGaussianReadback.matrix_vectorMean44 {d : ℕ} (D : SqMat d) (μ : Measure (Vec d))
    (h : ∀ a, Integrable (fun w : Vec d => w a) μ) :
    vectorMean μ (fun w => D *ᵥ w) = D *ᵥ vectorMean μ id := by
  ext a
  simp only [vectorMean, Matrix.mulVec, dotProduct, id]
  rw [integral_finsetSum Finset.univ (fun b _ => (h b).const_mul _)]
  exact Finset.sum_congr rfl (fun _ _ => integral_const_mul ..)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
theorem KakeyaGaussianReadback.integerMomentPolynomial44 {d n : ℕ} (M B : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) [∀ j, IsProbabilityMeasure (μ j)]
    (hμ : ∀ j, CompactlyCarried (μ j)) (m : Fin n → ℕ) :
    momentInteger44 M B μ m = MvPolynomial.eval (fun j => (m j : ℝ)) (momentPolynomial44 M B μ) := by
  let ν (i : SampleIndex44 m) := μ i.1
  let p (j : Fin n) : ℝ := m j
  let W := weighted M p
  have hId (i : SampleIndex44 m) (a : Fin d) :
      MemLp (fun w : Vec d => w a) 2 (ν i) :=
    compactMomentLp44 (ν i) (hμ i.1) _ (continuous_apply a)
  have hB (i : SampleIndex44 m) (a : Fin d) :
      MemLp (fun w : Vec d => (B i.1 *ᵥ w) a) 2 (ν i) := by
    apply compactMomentLp44 (ν i) (hμ i.1)
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hSample (i : SampleIndex44 m) :
      Integrable (fun w : SampleIndex44 m → Vec d => quad (1 : SqMat d) (w i)) (Measure.pi ν) :=
    integrable_comp_eval (μ := ν) (i := i) (f := quad 1) (quad_integrable 1 id (hId i))
  have hSum (a : Fin d) : MemLp (fun w : SampleIndex44 m → Vec d => (∑ i, B i.1 *ᵥ w i) a)
      2 (Measure.pi ν) := by
    have h := memLp_finsetSum' (μ := Measure.pi ν) (p := 2) Finset.univ
      (f := fun (i : SampleIndex44 m) w => (B i.1 *ᵥ w i) a)
      (fun i _ => (hB i a).comp_measurePreserving (measurePreserving_eval ν i))
    have he : (∑ i : SampleIndex44 m, fun w : SampleIndex44 m → Vec d => (B i.1 *ᵥ w i) a) =
        fun w => (∑ i, B i.1 *ᵥ w i) a := by funext w; simp only [Finset.sum_apply]
    rwa [he] at h
  change (∫ w : SampleIndex44 m → Vec d,
    W.det * (∑ i : SampleIndex44 m, quad (1 : SqMat d) (w i)) -
      quad W.adjugate (∑ i : SampleIndex44 m, B i.1 *ᵥ w i)
    ∂Measure.pi ν) = _
  rw [integral_sub, integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hSample i),
    quad_sum_samples ν W.adjugate (fun i w => B i.1 *ᵥ w) hB, evalMomentPolynomial44]
  · have he (i : SampleIndex44 m) : (∫ w : SampleIndex44 m → Vec d, quad 1 (w i) ∂Measure.pi ν) =
        ∫ w : Vec d, quad 1 w ∂μ i.1 :=
      integral_comp_eval (μ := ν) (i := i) (f := quad 1)
        (quad_integrable 1 id (hId i)).aestronglyMeasurable
    simp_rw [he]
    simp only [ν]
    rw [sum_replicates44 m (fun j => ∫ w, quad (1 : SqMat d) w ∂μ j),
      sum_replicates44 m (fun j => vectorMean (μ j) (fun w => B j *ᵥ w)),
      sum_replicates44 m (fun j => covQuad (μ j) W.adjugate (fun w => B j *ᵥ w))]
    rfl
  · exact (integrable_finsetSum _ fun i _ => hSample i).const_mul _
  · exact quad_integrable W.adjugate _ hSum

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
theorem KakeyaGaussianReadback.positiveInteger_ext44 {n : ℕ} {P Q : MvPolynomial (Fin n) ℝ}
    (h : ∀ m : Fin n → ℕ, (∀ j, 0 < m j) →
      MvPolynomial.eval (fun j => (m j : ℝ)) P = MvPolynomial.eval (fun j => (m j : ℝ)) Q) : P = Q := by
  let g : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)
  apply MvPolynomial.funext_set (fun _ => Set.range g)
    (fun _ => Set.infinite_range_of_injective (fun a b hab => by
      simp only [g, Nat.cast_inj] at hab
      omega))
  intro x hx
  choose m hm using fun j => hx j (Set.mem_univ j)
  have he : (fun j => (((m j + 1 : ℕ) : ℝ))) = x := funext hm
  rw [← he]
  exact h (fun j => m j + 1) (fun _ => Nat.succ_pos _)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
theorem KakeyaGaussianReadback.quad_contraction44 {d : ℕ} (A B : SqMat d) (hB : B.IsHermitian) (v : Vec d) :
    quad A (B *ᵥ v) = quad (B * A * B) v := by
  have ht : Bᵀ = B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.eq
  have hv : (B *ᵥ v) ᵥ* A = v ᵥ* (B * A) := by
    rw [← Matrix.vecMul_transpose B v, ht, Matrix.vecMul_vecMul]
  calc
    quad A (B *ᵥ v) = ((B *ᵥ v) ᵥ* A) ⬝ᵥ (B *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
    _ = quad (B * A * B) v := by
      rw [hv, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rfl

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
theorem KakeyaGaussianReadback.quad_adding44 {d : ℕ} (A B : SqMat d) (v : Vec d) :
    quad (A - B) v = quad A v - quad B v := by
  rw [quad, Matrix.sub_mulVec, dotProduct_sub]
  rfl

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
theorem KakeyaGaussianReadback.quad_scaling44 {d : ℕ} (x : ℝ) (A : SqMat d) (v : Vec d) :
    quad (x • A) v = x * quad A v := by
  simp [quad, Matrix.smul_mulVec, dotProduct_smul]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
theorem KakeyaGaussianReadback.adjugate_scaling44 {d : ℕ} {A : SqMat d} (h : A.det ≠ 0) :
    A.adjugate = A.det • A⁻¹ := by
  rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ h, one_smul]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
theorem KakeyaGaussianReadback.sqrt_norm44 {d : ℕ} (A : SqMat d) (hA : A.PosSemidef) (v : Vec d) :
    quad 1 (CFC.sqrt A *ᵥ v) = quad A v := by
  rw [quad_contraction44 _ _ (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian,
    Matrix.mul_one, CFC.sqrt_mul_sqrt_self A hA.nonneg]

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
noncomputable def KakeyaGaussianReadback.roots44 {d n : ℕ} (M : Fin n → SqMat d) : Fin n → SqMat d :=
  fun j => CFC.sqrt (M j)

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
theorem KakeyaGaussianReadback.momentPolynomial_exists44 {d n : ℕ} (M : Fin n → SqMat d)
    (μ : Fin n → Measure (Vec d)) [∀ j, IsProbabilityMeasure (μ j)]
    (hμ : ∀ j, CompactlyCarried (μ j)) :
    ∃ S : MvPolynomial (Fin n) ℝ, ∀ m : Fin n → ℕ,
      MvPolynomial.eval (fun j => (m j : ℝ)) S = momentInteger44 M (roots44 M) μ m :=
  ⟨momentPolynomial44 M (roots44 M) μ, fun m => (integerMomentPolynomial44 M (roots44 M) μ hμ m).symm⟩


open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
def KakeyaGaussianReadback.lemma44 : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ M : Fin n → SqMat d, (∀ j, (M j).PosSemidef) →
    ∀ μ : Fin n → Measure (Vec d), (∀ j, IsProbabilityMeasure (μ j)) →
    (∀ j, CompactlyCarried (μ j)) →
    ∀ S : MvPolynomial (Fin n) ℝ,
    (∀ m : Fin n → ℕ, (∀ j, 0 < m j) →
      MvPolynomial.eval (fun j => (m j : ℝ)) S = momentInteger44 M (roots44 M) μ m) →
    ∀ p : Fin n → ℝ, (∀ j, 0 < p j) → (weighted M p).det ≠ 0 →
    let W := weighted M p
    let B := roots44 M
    let avg (j : Fin n) := vectorMean (μ j) id
    MvPolynomial.eval p S = W.det *
      ((∑ j, p j * quad (1 : SqMat d) (avg j)) +
       (∑ j, p j * ∫ w, quad (1 - B j * W⁻¹ * B j) (w - avg j) ∂μ j) -
       quad (1 : SqMat d) (CFC.sqrt W⁻¹ *ᵥ (∑ j, p j • (B j *ᵥ avg j))))

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
theorem KakeyaGaussianReadback.proveLemma44 : lemma44 := by
  intro d n _ _ M hM μ hProb hμ S hS p hp hdet
  let B := roots44 M
  let W := weighted M p
  let avg (j : Fin n) := vectorMean (μ j) id
  have hB (j : Fin n) : (B j).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M j))
  have hW : W.PosSemidef :=
    Matrix.posSemidef_sum Finset.univ (fun j _ => (hM j).smul (hp j).le)
  have hLp (j : Fin n) (a : Fin d) :
      MemLp (fun w : Vec d => w a) 2 (μ j) :=
    compactMomentLp44 (μ j) (hμ j) _ (continuous_apply a)
  have hBLp (j : Fin n) (a : Fin d) :
      MemLp (fun w : Vec d => (B j *ᵥ w) a) 2 (μ j) := by
    apply compactMomentLp44 (μ j) (hμ j)
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hm (j : Fin n) : vectorMean (μ j) (fun w => B j *ᵥ w) = B j *ᵥ avg j :=
    matrix_vectorMean44 _ _ (fun a => (hLp j a).integrable (by norm_num))
  have hpoly : S = momentPolynomial44 M B μ := positiveInteger_ext44 (fun m hm =>
    (hS m hm).trans (integerMomentPolynomial44 M B μ hμ m))
  change MvPolynomial.eval p S = _
  rw [hpoly, evalMomentPolynomial44]
  change W.det * (∑ j, p j * ∫ w, quad (1 : SqMat d) w ∂μ j) -
    (quad W.adjugate (weightedSampleMean44 B μ p) +
      ∑ j, p j * covQuad (μ j) W.adjugate (fun w => B j *ᵥ w)) = W.det *
      ((∑ j, p j * quad (1 : SqMat d) (avg j)) +
       (∑ j, p j * ∫ w, quad (1 - B j * W⁻¹ * B j) (w - avg j) ∂μ j) -
       quad (1 : SqMat d) (CFC.sqrt W⁻¹ *ᵥ (∑ j, p j • (B j *ᵥ avg j))))
  have hadj : W.adjugate = W.det • W⁻¹ := adjugate_scaling44 hdet
  have hcv (j : Fin n) : covQuad (μ j) W.adjugate (fun w => B j *ᵥ w) =
      W.det * ∫ w, quad (B j * W⁻¹ * B j) (w - avg j) ∂μ j := by
    rw [← integral_quad_centered_eq_cov (μ j) W.adjugate _ (hBLp j)]
    simp_rw [hm, ← Matrix.mulVec_sub, hadj, quad_scaling44, integral_const_mul,
      quad_contraction44 _ _ (hB j).isHermitian]
  have hnorm (j : Fin n) : (∫ w, quad (1 : SqMat d) w ∂μ j) =
      quad (1 : SqMat d) (avg j) + ∫ w, quad (1 : SqMat d) (w - avg j) ∂μ j := by
    have h := integral_quad_centered_eq_cov (μ j) 1 id (hLp j)
    change (∫ w, quad (1 : SqMat d) (w - avg j) ∂μ j) = _ at h
    rw [h]
    exact integral_quad_eq_mean_cov (μ j) 1 id (hLp j)
  have hdiff (j : Fin n) :
      (∫ w, quad (1 - B j * W⁻¹ * B j) (w - avg j) ∂μ j) =
      (∫ w, quad (1 : SqMat d) (w - avg j) ∂μ j) -
        (∫ w, quad (B j * W⁻¹ * B j) (w - avg j) ∂μ j) := by
    simp_rw [quad_adding44]
    exact integral_sub (quad_integrable 1 _ (fun a => (hLp j a).sub (memLp_const _)))
      (quad_integrable _ _ (fun a => (hLp j a).sub (memLp_const _)))
  simp_rw [hcv]
  simp only [hnorm, hdiff, hadj, quad_scaling44, weightedSampleMean44, hm, sqrt_norm44 _ hW.inv,
    mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcomm : (∑ j, p j * (W.det * ∫ w, quad (B j * W⁻¹ * B j) (w - avg j) ∂μ j)) =
      W.det * ∑ j, p j * ∫ w, quad (B j * W⁻¹ * B j) (w - avg j) ∂μ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hcomm]
  ring




open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.patchFamilyN {d n : ℕ} (S : Fin n → Patch d) (A ν : ℝ) : Prop :=
  (∀ j, smoothPatch (S j) A) ∧
  ∀ x : Fin n → Space (d-1), (∀ j, x j ∈ (S j).domain) →
    ν^2 ≤ (Matrix.of (fun i j : Fin n => dot (WithLp.toLp 2 (normal (S i) (x i)))
      (WithLp.toLp 2 (normal (S j) (x j))))).det

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.holderConjugate (p p' : ℝ≥0∞) : Prop := 1 / p + 1 / p' = 1

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.restrictionRange (n : ℕ) (p p' q : ℝ≥0∞) : Prop :=
  holderConjugate p p' ∧ lowerQ n ≤ q ∧
    p' ≤ ((n-1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) * q

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.restrictionBound {d n : ℕ} (p q : ℝ≥0∞) (S : Fin n → Patch d)
    (m : Measure (Space d)) (C : ℝ) : Prop :=
  ∀ g : Fin n → Space (d-1) → ℂ,
    (∀ j, MemLp (g j) p (volume.restrict (S j).domain)) →
      eLpNorm (fun ξ => ∏ j, extension (S j) (g j) ξ) (q / (n : ℝ≥0∞)) m ≤
        ENNReal.ofReal C * ∏ j, eLpNorm (g j) p (volume.restrict (S j).domain)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.globalMultilinearRestriction (d : ℕ) : Prop :=
  ∀ (A ν : ℝ), 0 < A → 0 < ν → ∀ U : Fin d → Set (Space (d-1)),
    ∃ C : ℝ, 0 < C ∧
      ∀ p p' q : ℝ≥0∞, restrictionRange d p p' q →
        ∀ S : Fin d → Patch d, (∀ j, (S j).domain = U j) → patchFamily S A ν →
          restrictionBound p q S volume C

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.globalEndpointRestriction (d : ℕ) : Prop :=
  ∀ (A ν : ℝ), 0 < A → 0 < ν → ∀ U : Fin d → Set (Space (d-1)),
    ∃ C : ℝ, 0 < C ∧
      ∀ S : Fin d → Patch d, (∀ j, (S j).domain = U j) → patchFamily S A ν →
        restrictionBound 2 (lowerQ d) S volume C

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.globalLinearEndpointRestriction (d : ℕ) : Prop :=
  ∀ (A ν : ℝ), 0 < A → 0 < ν → ∀ U : Fin d → Set (Space (d-1)),
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : Fin d → Space (d-1) →L[ℝ] Space d) (S : Fin d → Patch d),
        (∀ j, (S j).domain = U j ∧ (S j).parametrise = L j) → patchFamily S A ν →
          restrictionBound 2 (lowerQ d) S volume C

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.omitCoordinate {d : ℕ} (j : Fin d) (x : Space d) : Space (d-1) :=
  WithLp.toLp 2 (fun i =>
    if h : i.val < j.val then x ⟨i.val, lt_trans h j.isLt⟩
    else x ⟨i.val+1, by have hi := i.isLt; omega⟩)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.classicalLoomisWhitney (d : ℕ) : Prop :=
  ∀ f : Fin d → Space (d-1) → ℝ,
    (∀ j, MemLp (f j) ((d-1 : ℕ) : ℝ≥0∞) volume) →
      Integrable (fun x : Space d => ∏ j, f j (omitCoordinate j x)) ∧
        ENNReal.ofReal (∫ x : Space d, ∏ j, f j (omitCoordinate j x)) ≤
          ∏ j, eLpNorm (f j) ((d-1 : ℕ) : ℝ≥0∞) volume

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedRemark15 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (globalMultilinearRestriction d ↔ globalEndpointRestriction d) ∧
    (globalLinearEndpointRestriction d ↔ classicalLoomisWhitney d)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def KakeyaRestrictionReadback.convolvedTube {d : ℕ} (T : Tube d) (δ : ℝ)
    (μ : Measure (Space d)) (x : Space d) : ℝ :=
  (∫⁻ y, ENNReal.ofReal (indicator T δ (x-y)) ∂μ).toReal

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.convolvedKakeyaEstimate (d : ℕ) (q : ℝ≥0∞) (α : ℝ)
    (axisOnly : Bool) : Prop :=
  ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ T : Fin d → List (Tube d × Measure (Space d)),
      transversal θ (fun j => (T j).map Prod.fst) →
      (∀ j, ∀ t ∈ T j, t.2 Set.univ ≠ ∞) →
      (axisOnly = true → ∀ j, ∀ t ∈ T j, t.1.frame t.1.longAxis = unit j) →
        eLpNorm (fun x : Space d => ∏ j, ((T j).map fun t => convolvedTube t.1 δ t.2 x).sum)
          (q / (d : ℝ≥0∞)) volume ≤
          ENNReal.ofReal (C * δ ^ (-α)) *
            ∏ j, ENNReal.ofReal (δ ^ ((d : ℝ) / q.toReal)) *
              ((T j).map fun t => t.2 Set.univ).sum

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedRemark110 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q : ℝ≥0∞, (d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞) ≤ q →
    kakeyaEstimate d q 0 ↔ convolvedKakeyaEstimate d q 0 false

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedRemark112 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    convolvedKakeyaEstimate d ((d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞)) 0 true ↔ classicalLoomisWhitney d

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedConvolution11 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q : ℝ≥0∞, (d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞) ≤ q →
    ∀ α : ℝ, 0 ≤ α → (kakeyaEstimate d q α ↔ convolvedKakeyaEstimate d q α false)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedRestrictionImpliesKakeya12 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ α : ℝ, 0 ≤ α →
    restrictionEstimate d (lowerQ d) α → kakeyaEstimate d ((d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞)) (2*α)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedGlobalRestrictionImpliesKakeya : Prop :=
  ∀ d : ℕ, 2 ≤ d → globalMultilinearRestriction d →
    ∀ q : ℝ≥0∞, (d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞) ≤ q → kakeyaEstimate d q 0

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.localRestrictionN (d n : ℕ) (p q : ℝ≥0∞) (ε : ℝ) : Prop :=
  ∀ A ν : ℝ, 0 < A → 0 < ν → ∃ C : ℝ, 0 < C ∧
    ∀ S : Fin n → Patch d, patchFamilyN S A ν → ∀ R : ℝ, 1 ≤ R →
      restrictionBound p q S (volume.restrict (Metric.ball 0 R)) (C * R^ε)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedLocalRestriction39 : Prop :=
  ∀ n d : ℕ, 3 ≤ n → n ≤ d → ∀ p p' q : ℝ≥0∞, restrictionRange n p p' q →
    ∀ ε : ℝ, 0 < ε → localRestrictionN d n p q ε

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.globalRestrictionN (d n : ℕ) (p q : ℝ≥0∞) : Prop :=
  ∀ A ν : ℝ, 0 < A → 0 < ν → ∀ U : Fin n → Set (Space (d-1)),
    ∃ C : ℝ, 0 < C ∧ ∀ S : Fin n → Patch d, (∀ j, (S j).domain = U j) →
      patchFamilyN S A ν → restrictionBound p q S volume C

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.linearLocalRestrictionN (d n : ℕ) (p q : ℝ≥0∞) (ε : ℝ) : Prop :=
  ∀ A ν : ℝ, 0 < A → 0 < ν → ∃ C : ℝ, 0 < C ∧
    ∀ (L : Fin n → Space (d-1) →L[ℝ] Space d) (S : Fin n → Patch d),
      (∀ j, (S j).parametrise = L j) →
      patchFamilyN S A ν → ∀ R : ℝ, 1 ≤ R →
        restrictionBound p q S (volume.restrict (Metric.ball 0 R)) (C * R^ε)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedRemark53 : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∀ p p' q : ℝ≥0∞, restrictionRange 2 p p' q → globalRestrictionN d 2 p q) ∧
  (∀ n d : ℕ, 2 ≤ n → n ≤ d → ∀ p p' q : ℝ≥0∞, holderConjugate p p' →
    (∀ ε : ℝ, 0 < ε → linearLocalRestrictionN d n p q ε) →
      lowerQ n ≤ q ∧ p' ≤ ((n-1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) * q)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedRemark19 : Prop :=
  printedInfinityEndpoint ∧ printedKakeyaEndpointEquivalence ∧ printedPlanarKakeyaEndpoint

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.provePrintedRemark19 : printedRemark19 :=
  ⟨provePrintedInfinityEndpoint, provePrintedKakeyaEndpointEquivalence, provePrintedPlanarKakeyaEndpoint⟩

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
def KakeyaRestrictionReadback.printedRemark52 : Prop := printedTwoLinearEndpoint ∧ printedFailureBelowCritical

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
theorem KakeyaRestrictionReadback.provePrintedRemark52 : printedRemark52 :=
  ⟨provePrintedTwoLinearEndpoint, provePrintedFailureBelowCritical⟩




open BCJTJoints in
open scoped ENNReal in
def BCJTJoints.printedRemark72 : Prop :=
  (∀ d : ℕ, 2 ≤ d →
    KakeyaRestrictionReadback.kakeyaEstimate d ((d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞)) 0) →
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∀ (L : Finset (Set Space)), (∀ l ∈ L, IsLine l) →
        Set.Finite {p | IsTransverseJoint L θ p} ∧
          (Nat.card {p // IsTransverseJoint L θ p} : ℝ) ≤
            C * ((L.card : ℝ) ^ (3/2 : ℝ)) * θ ^ (-1/2-ε)

open BCJTJoints in
open scoped ENNReal in
def BCJTJoints.printedQuadraticJointBounds : Prop := printedPerLineJointUpper ∧ printedQuadraticJointUpper

open BCJTJoints in
open scoped ENNReal in
theorem BCJTJoints.provePrintedQuadraticJointBounds : printedQuadraticJointBounds :=
  ⟨provePrintedPerLineJointUpper, provePrintedQuadraticJointUpper⟩

open KakeyaRestrictionReadback in
open Filter MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def claim_1 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ q : ℝ≥0∞, (d : ℝ≥0∞) / (d-1 : ℕ) < q → kakeyaEstimate d q 0) ∧
    (∀ ε > (0 : ℝ), ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ T : Fin d → List (Tube d), transversal θ T →
        eLpNorm (fun x : Space d => ∏ j, tubeSum (T j) δ x)
          ((d-1 : ℕ) : ℝ≥0∞)⁻¹ (volume.restrict (Metric.ball 0 1)) ≤
        ENNReal.ofReal (C * δ^(-ε)) * ∏ j, ENNReal.ofReal (δ^(d-1) * ((T j).length : ℝ)))

open BCJTDomainUniformity in
open Filter MeasureTheory in
open scoped ENNReal BigOperators RealInnerProductSpace Topology in
open KakeyaRestrictionReadback in
open KakeyaDomainGeometry in
noncomputable def claim_2 : Prop :=
  ∀ (d : ℕ) (A ν ε : ℝ) (p p' q : ℝ≥0∞),
    2 ≤ d → 0 < A → 0 < ν → 0 < ε → 1 / p + 1 / p' = 1 →
    lowerQ d ≤ q →
    p' ≤ (((d - 1 : ℕ) : ℝ≥0∞) / (d : ℝ≥0∞)) * q →
    ∃ C : ℝ, 0 < C ∧
      ∀ S : Fin d → Patch d, patchFamily S A ν →
      ∀ g : Fin d → Space (d - 1) → ℂ,
        (∀ j, MemLp (g j) p (volume.restrict (S j).domain)) →
      ∀ R : ℝ, 1 ≤ R →
        eLpNorm (fun ξ : Space d => ∏ j, extension (S j) (g j) ξ)
          (q / (d : ℝ≥0∞)) (volume.restrict (Metric.ball 0 R)) ≤
          ENNReal.ofReal (C * R ^ ε) *
            ∏ j, eLpNorm (g j) p (volume.restrict (S j).domain)

theorem refute_claim_2 : ¬ claim_2 := BCJTDomainUniformity.refutePrintedTheorem116

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def claim_3 : Prop :=
  ∀ (d : ℕ) (α ε : ℝ) (q : ℝ≥0∞), 2 ≤ d → 0 ≤ α → 0 ≤ ε → lowerQ d ≤ q →
    restrictionEstimate d q α → kakeyaEstimate d (q / 2) ε →
      restrictionEstimate d q (α / 2 + ε / 4)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def claim_4 : Prop :=
  ∀ (d : ℕ) (α : ℝ) (q : ℝ≥0∞), 2 ≤ d → 0 ≤ α → lowerQ d ≤ q →
    (restrictionEstimate d q α ↔ thickRestrictionEstimate d q α)

theorem refute_claim_4 : ¬ claim_4 := KakeyaRestrictionReadback.refutePrintedLemma22

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def claim_5 : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 1 ≤ n →
    ∀ A : Fin n → SqMat d, ∀ μ : Fin n → Measure (Vec d), ∀ p : Fin n → ℝ,
      FixedAssumptions A μ p → AntitoneOn (QFixed A μ p) (Set.Ici 0)

theorem prove_claim_5 : claim_5 := KakeyaGaussianReadback.proveProposition31

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def claim_6 : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 1 ≤ n →
    ∀ A : Fin n → SqMat d, ∀ μ : Fin n → Measure (Vec d), ∀ p : Fin n → ℝ,
      FixedAssumptions A μ p →
        QFixed A μ p 1 ≤ QFixed A μ p 0 ∧
        QFixed A μ p 0 = ENNReal.ofReal
          (Real.sqrt (1 / (weighted A p).det) *
            ∏ j, (μ j Set.univ).toReal ^ p j)

theorem prove_claim_6 : claim_6 := KakeyaGaussianReadback.proveCorollary32

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def claim_7 : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ M : Fin n → SqMat d, ∀ p : Fin n → ℝ,
    PrintedGap M p → ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ν : Fin n → Measure (SqMat d × Vec d),
        MovingAssumptions M ν ε →
          ∀ t : ℝ, 0 ≤ t → QMoving ν p t ≤ ENNReal.ofReal (1 + C * ε) * QMoving ν p 0

theorem refute_claim_7 : ¬ claim_7 := KakeyaGaussianReadback.Scalar.proposition41_counterexample

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def claim_8 : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ M : Fin n → SqMat d, ∀ p : Fin n → ℝ,
    PrintedGap M p → ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ν : Fin n → Measure (SqMat d × Vec d),
        MovingAssumptions M ν ε →
          QMoving ν p 1 ≤ ENNReal.ofReal
            ((1 + C * ε) * Real.sqrt (1 / (weighted M p).det) *
              ∏ j, (ν j Set.univ).toReal ^ p j)

theorem refute_claim_8 : ¬ claim_8 := KakeyaGaussianReadback.Scalar.corollary42_counterexample

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix MatrixOrder in
noncomputable def claim_9 : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ M : Fin n → SqMat d, (∀ j, (M j).PosSemidef) →
    ∀ μ : Fin n → Measure (Vec d), (∀ j, IsProbabilityMeasure (μ j)) →
    (∀ j, CompactlyCarried (μ j)) →
    ∀ S : MvPolynomial (Fin n) ℝ,
    (∀ m : Fin n → ℕ, (∀ j, 0 < m j) →
      MvPolynomial.eval (fun j => (m j : ℝ)) S = momentInteger44 M (roots44 M) μ m) →
    ∀ p : Fin n → ℝ, (∀ j, 0 < p j) → (weighted M p).det ≠ 0 →
    let W := weighted M p
    let B := roots44 M
    let avg (j : Fin n) := vectorMean (μ j) id
    MvPolynomial.eval p S = W.det *
      ((∑ j, p j * quad (1 : SqMat d) (avg j)) +
       (∑ j, p j * ∫ w, quad (1 - B j * W⁻¹ * B j) (w - avg j) ∂μ j) -
       quad (1 : SqMat d) (CFC.sqrt W⁻¹ *ᵥ (∑ j, p j • (B j *ᵥ avg j))))

theorem prove_claim_9 : claim_9 := KakeyaGaussianReadback.proveLemma44

open KakeyaGaussianReadback in
open Matrix Module in
open scoped BigOperators Matrix in
noncomputable def claim_10 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ A B : Fin d → SqMat d,
    KernelInputs45 A → KernelInputs45 B →
    (∀ j, j.val < d - 1 → A j = B j) →
      ∀ j, j.val = d - 1 → A j = B j

theorem prove_claim_10 : claim_10 := KakeyaGaussianReadback.provePrintedLemma45

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix in
noncomputable def claim_11 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ W : Fin d → Set (SqMat d),
    admissibleMatrices46 W →
    (∀ ν : ∀ i, Measure (W i × Vec d),
      let μ := fun j => restrictLaw46 (W j) (ν j)
      QMoving μ (endpointExponent46 d) 1 ≤ QMoving μ (endpointExponent46 d) 0) →
    d = 2 ∨ ∃ A : Fin d → SqMat d, ∀ j,
      W j = {A j} ∧ (weighted A (endpointExponent46 d) - A j).PosSemidef

theorem refute_claim_11 : ¬ claim_11 := KakeyaGaussianReadback.refutePrintedProposition46

open KakeyaRestrictionReadback in
open Filter MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def claim_12 : Prop :=
  ∀ (n d : ℕ) (hnd : n ≤ d), 3 ≤ n →
  ∀ q : ℝ≥0∞, (n : ℝ≥0∞) / ((n-1 : ℕ) : ℝ≥0∞) < q →
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ T : Fin n → List (Tube d),
        (∀ j, ∀ t ∈ T j, ‖t.frame t.longAxis - unit (Fin.castLE hnd j)‖ < θ) →
        eLpNorm (fun x : Space d => ∏ j, tubeSum (T j) δ x) (q / (n : ℝ≥0∞)) volume ≤
          ENNReal.ofReal C *
          ∏ j, ENNReal.ofReal (δ ^ ((d : ℝ) / q.toReal) * ((T j).length : ℝ))

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def claim_13 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (ν ε : ℝ) (p p' q : ℝ≥0∞),
    0 < ν → 0 < ε → 1 / p + 1 / p' = 1 →
    2 * (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞) ≤ q →
    p' ≤ ((d - 1 : ℕ) : ℝ≥0∞) / (d : ℝ≥0∞) * q →
    ∃ m C, FiniteDependence (d := d) m C ∧ ∀ A, 0 < C A ∧
      ∀ (φ : Fin d → Phase d) (ψ : Fin d → Cutoff d),
        (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V (d - 1) × V d => φ j z.1 z.2)
          ∧ SmoothCompact (ψ j)) →
        Transversal φ ψ ν → UniformDerivatives φ A →
          ∀ freq : ℝ, 0 < freq →
          ∀ g : Fin d → V (d - 1) → ℂ, (∀ j, MemLp (g j) p volume) →
            eLpNorm (fun ξ : V d => ∏ j, oscillator (φ j) (ψ j) freq (g j) ξ)
              (q / (d : ℝ≥0∞)) volume ≤
            ENNReal.ofReal (C A * freq ^ (ε - (d : ℝ) ^ 2 / q.toReal)) *
              ∏ j, eLpNorm (g j) p volume

theorem refute_claim_13 : ¬ claim_13 := KakeyaSmallFrequencyReadback.theorem62_counterexample

open KakeyaSmallFrequencyReadback in
open MeasureTheory in
open scoped ENNReal BigOperators Matrix Topology in
noncomputable def claim_14 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (ν ε : ℝ) (q : ℝ≥0∞), 0 < ν → 0 < ε →
    (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞) ≤ q →
    ∃ m C, FiniteDependence (d := d) m C ∧ ∀ A, 0 < C A ∧
      ∀ (φ : Fin d → Phase d) (ψ : Fin d → Cutoff d),
        (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V (d - 1) × V d => φ j z.1 z.2)
          ∧ SmoothCompact (ψ j)) →
        Transversal φ ψ ν → UniformDerivatives φ A →
          ∀ δ : ℝ, 0 < δ → ∀ Ts : Fin d → List (V (d - 1) × V (d - 1)),
            eLpNorm (fun ξ : V d => ∏ j, ((Ts j).map (fun pair =>
                tubeIndicator (φ j) (ψ j) δ pair ξ)).sum) (q / (d : ℝ≥0∞)) volume ≤
              ENNReal.ofReal (C A * δ ^ ((d : ℝ) ^ 2 / q.toReal - ε)) *
                ∏ j, ((Ts j).length : ℝ≥0∞)

theorem refute_claim_14 : ¬ claim_14 := KakeyaSmallFrequencyReadback.theorem65_counterexample

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
noncomputable def claim_15 : Prop :=
  ∀ (d : ℕ) (α ε : ℝ) (q : ℝ≥0∞), 2 ≤ d → 0 < α → 0 < ε →
    (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞) < q →
      curvyKakeyaEstimate d q α → KakeyaRestrictionReadback.kakeyaEstimate d q ε →
        curvyKakeyaEstimate d q (α / 2 + ε / 2)

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
noncomputable def claim_16 : Prop :=
  ∀ (d : ℕ) (α ε ε₀ : ℝ) (q : ℝ≥0∞), 2 ≤ d → 0 < α → 0 < ε → 0 < ε₀ →
    2 * (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞) < q →
      oscillatoryRestrictionEstimate d q α → curvyKakeyaEstimate d (q / 2) ε →
        oscillatoryRestrictionEstimate d q (α / 2 + ε / 4 + ε₀)

open BCJTJoints in
open Set in
open scoped BigOperators in
noncomputable def claim_17 : Prop :=
  ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∀ (L : Finset (Set Space)), (∀ l ∈ L, IsLine l) →
      Set.Finite {p | IsTransverseJoint L θ p} ∧
      ((Nat.card {p // IsTransverseJoint L θ p} : ℕ) : ℝ) ≤
        C * ((L.card : ℝ) ^ (3/2+ε)) * θ ^ (-1/2-ε)

open KakeyaPolynomialReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators unitInterval in
noncomputable def claim_18 : Prop :=
  ∀ (d n : ℕ) (F : Fin n → Vec d → ℝ) (G₁ G₂ : Vec n → Vec d → ℝ),
    (∀ j, Measurable (F j) ∧ (∀ x, 0 ≤ F j x) ∧ ∃ B : ℝ, ∀ x, F j x ≤ B) →
    RapidDecrease (fun x => ∏ j, F j x) →
    PolynomialInParameters G₁ → PolynomialInParameters G₂ →
    (∀ k : Fin n → ℕ, weightedIntegral F G₁ (fun j => k j) =
      weightedIntegral F G₂ (fun j => k j)) →
    ∀ p : Vec n, (∀ j, 0 < p j) → weightedIntegral F G₁ p = weightedIntegral F G₂ p

theorem prove_claim_18 : claim_18 := KakeyaPolynomialReadback.proveLemma82

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal NNReal BigOperators in
noncomputable def claim_19 : Prop :=
  ∀ (d : ℕ) (S : Patch d),
    2 ≤ d → IsCompact S.domain → S.domain ∈ nhds 0 →
    Measurable S.parametrise → Measurable (surfaceJacobian S) →
    MeasurableEmbedding (fun x : S.domain => S.parametrise x) →
    (∀ x ∈ S.domain, 0 < surfaceJacobian S x) →
    ∀ g : Space (d-1) → ℂ, Measurable g → IntegrableOn g S.domain →
      ∃ G : Space d → ℂ, Measurable G ∧
        (∀ x ∈ S.domain, G (S.parametrise x) = g x / ((surfaceJacobian S x : ℝ) : ℂ)) ∧
        ∀ ξ, extension S g ξ = surfaceFourier S G ξ

theorem prove_claim_19 : claim_19 := KakeyaRestrictionReadback.provePrintedNormalizedLift

open KakeyaRestrictionReadback in
noncomputable def claim_20 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/2 →
    ∀ (A ν : ℝ) (S : Fin d → Patch d), 0 < A → 0 < ν → patchFamily S A ν →
      ∃ C : Fin d → List (Set (Space (d-1))),
        (∀ j, ∀ y ∈ (S j).domain, ∃ W ∈ C j, y ∈ W) ∧
        (∀ U : Fin d → Set (Space (d-1)), (∀ j, U j ∈ C j) →
          ∃ F : AffineEquiv ℝ (Space d) (Space d),
            (∀ j, ∀ y ∈ U j, F ((S j).parametrise y) ∈ Metric.ball (unit j) ρ) ∧
            ∀ x : Fin d → Space (d - 1), (∀ j, x j ∈ U j) →
              ν₀ ≤ (Matrix.of fun row col : Fin d =>
                normal ⟨U col, fun w => F ((S col).parametrise w)⟩ (x col) row).det)

theorem refute_claim_20 : ¬ claim_20 := BCJTAffineNormalization.refutePrintedCommonAffineNormalization

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def claim_21 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (globalMultilinearRestriction d ↔ globalEndpointRestriction d) ∧
    (globalLinearEndpointRestriction d ↔ classicalLoomisWhitney d)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def claim_22 : Prop :=
  printedInfinityEndpoint ∧ printedKakeyaEndpointEquivalence ∧ printedPlanarKakeyaEndpoint

theorem prove_claim_22 : claim_22 := KakeyaRestrictionReadback.provePrintedRemark19

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def claim_23 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q : ℝ≥0∞, (d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞) ≤ q →
    kakeyaEstimate d q 0 ↔ convolvedKakeyaEstimate d q 0 false

open KakeyaRestrictionReadback in
open MeasureTheory Filter in
open scoped ENNReal BigOperators in
noncomputable def claim_24 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q : ℝ≥0∞, (d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞) ≤ q →
    (kakeyaEstimate d q 0 ↔ widthOneEstimate d q)

theorem prove_claim_24 : claim_24 := KakeyaRestrictionReadback.provePrintedWidthOneEquivalence

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def claim_25 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    convolvedKakeyaEstimate d ((d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞)) 0 true ↔ classicalLoomisWhitney d

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def claim_26 : Prop := printedTwoLinearEndpoint ∧ printedFailureBelowCritical

theorem prove_claim_26 : claim_26 := KakeyaRestrictionReadback.provePrintedRemark52

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def claim_27 : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∀ p p' q : ℝ≥0∞, restrictionRange 2 p p' q → globalRestrictionN d 2 p q) ∧
  (∀ n d : ℕ, 2 ≤ n → n ≤ d → ∀ p p' q : ℝ≥0∞, holderConjugate p p' →
    (∀ ε : ℝ, 0 < ε → linearLocalRestrictionN d n p q ε) →
      lowerQ n ≤ q ∧ p' ≤ ((n-1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) * q)

open BCJTFourierArgument in
open MeasureTheory Set in
open scoped BigOperators in
noncomputable def claim_28 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ Γ : ((Fin n → ℝ) × ℝ) → (Fin n → ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ →
    (∀ ξ, Function.Surjective (fderiv ℝ Γ ξ)) →
    ∀ scale > (0 : ℝ), ∀ ξ : (Fin n → ℝ) × ℝ,
      ∀ g : (Fin n → ℝ) → ℂ, Integrable g →
        printedFourierValue g (scale • Γ ξ) = printedFourierValue g (Γ (scale • ξ))

theorem refute_claim_28 : ¬ claim_28 := BCJTFourierArgument.refutePrintedArgument63

open KakeyaVariableRank in
open KakeyaSmallFrequencyReadback in
noncomputable def claim_29 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∀ (φ : Fin d → Phase d) (x : Fin d → V (d - 1)) (ξ : V d),
      (∀ j, normal (φ j) (x j) ξ ≠ 0) ↔
        ∀ j, (mixedMatrix (φ j) (x j) ξ).rank = d - 1

theorem prove_claim_29 : claim_29 := KakeyaVariableRank.proveRemark64

open KakeyaSmallFrequencyReadback in
open scoped BigOperators in
noncomputable def claim_30 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∀ (Γ : V d → V (d-1)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ →
      (∀ ξ, Function.Surjective (fderiv ℝ Γ ξ)) →
      ∀ (ps : Cutoff d), SmoothCompact ps →
        ∀ (δ : ℝ), 0 < δ → ∀ a ω,
           curvedTube (linearPhase Γ) ps δ a ω =
             ⋃ z ∈ {z | euclideanLength (z-ω) ≤ δ}, restrictedFibre Γ ps a z

theorem prove_claim_30 : claim_30 := KakeyaSmallFrequencyReadback.provePrintedCutoffFibreIdentity

open KakeyaVariableBootstrap in
open MeasureTheory in
open KakeyaSmallFrequencyReadback in
open scoped ENNReal BigOperators in
noncomputable def claim_31 : Prop :=
  ∀ (d : ℕ) (α : ℝ) (q : ℝ≥0∞), 2 ≤ d → 0 < α →
    (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞) ≤ q →
      (curvyKakeyaEstimate d q α ↔ weightedCurvyKakeyaEstimate d q α)

theorem prove_claim_31 : claim_31 := KakeyaVariableBootstrap.proveRemark67

open BCJTJoints in
open scoped ENNReal in
noncomputable def claim_32 : Prop :=
  (∀ d : ℕ, 2 ≤ d →
    KakeyaRestrictionReadback.kakeyaEstimate d ((d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞)) 0) →
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∀ (L : Finset (Set Space)), (∀ l ∈ L, IsLine l) →
        Set.Finite {p | IsTransverseJoint L θ p} ∧
          (Nat.card {p // IsTransverseJoint L θ p} : ℝ) ≤
            C * ((L.card : ℝ) ^ (3/2 : ℝ)) * θ ^ (-1/2-ε)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def claim_33 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q : ℝ≥0∞, (d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞) ≤ q →
    ∀ α : ℝ, 0 ≤ α → (kakeyaEstimate d q α ↔ convolvedKakeyaEstimate d q α false)

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def claim_34 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ α : ℝ, 0 ≤ α →
    restrictionEstimate d (lowerQ d) α → kakeyaEstimate d ((d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞)) (2*α)

open KakeyaRestrictionReadback in
open scoped ENNReal in
noncomputable def claim_35 : Prop :=
  ∀ d : ℕ, 2 ≤ d → restrictionEstimate d (lowerQ d) ((d : ℝ) * ((d : ℝ) - 1) / 2)

theorem refute_claim_35 : ¬ claim_35 := KakeyaRestrictionReadback.refutePrintedInitialRestriction

open KakeyaRestrictionReadback in
open scoped ENNReal in
noncomputable def claim_36 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ((∀ ε : ℝ, 0 < ε → restrictionEstimate d (lowerQ d) ε) ↔
      (∀ ε : ℝ, 0 < ε → kakeyaEstimate d ((d : ℝ≥0∞) / (d-1 : ℕ)) ε))

theorem refute_claim_36 : ¬ claim_36 := KakeyaRestrictionReadback.refutePrintedRestrictionKakeyaEquivalence

open KakeyaGaussianReadback in
open MeasureTheory Matrix in
open scoped BigOperators Matrix ENNReal in
noncomputable def claim_37 : Prop :=
  ∀ (d n : ℕ) (A : Fin n → SqMat d) (p : Fin n → ℝ),
    (∀ j, (A j).PosSemidef ∧ 0 < p j) →
    ((weighted A p).det ≠ 0 ↔ (⨅ j, LinearMap.ker (A j).mulVecLin) = ⊥)

theorem prove_claim_37 : claim_37 := KakeyaGaussianReadback.provePrintedKernelCriterion31

open KakeyaGaussianReadback in
open MeasureTheory in
open scoped BigOperators ENNReal Matrix in
noncomputable def claim_38 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ S : Fin d → Finset (Vec d),
    eLpNorm (loomisWhitneyGaussianProduct S) (ENNReal.ofReal (loomisWhitneyExponent d)) volume ≤
      ENNReal.ofReal (C * ∏ j, ((S j).card : ℝ))

theorem prove_claim_38 : claim_38 := KakeyaGaussianReadback.proveGaussianLoomisWhitney17

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def claim_39 : Prop :=
  ∀ n d : ℕ, 3 ≤ n → n ≤ d → ∀ p p' q : ℝ≥0∞, restrictionRange n p p' q →
    ∀ ε : ℝ, 0 < ε → localRestrictionN d n p q ε

open KakeyaSmallFrequencyReadback in
open Set Filter in
open scoped Topology in
noncomputable def claim_40 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (ν : ℝ), 0 < ν →
  ∀ (A : List (Fin (d-1)) → ℝ), ∃ c C δ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ₀ ∧
    ∀ (ph : Fin d → Phase d) (ps : Fin d → Cutoff d),
      (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V (d - 1) × V d => ph j z.1 z.2)
        ∧ SmoothCompact (ps j)) → Transversal ph ps ν →
      (∀ j β γ, β.length ≤ 1 → γ.length ≤ 2 → ∀ x ξ, |mixed (ph j) β γ x ξ| ≤ A β) →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ j a ω,
        (curvedTube (ph j) (ps j) δ a ω).Nonempty →
        ∃ (γ : ℝ → V d) (I : Set ℝ), I.Nonempty ∧
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ I ∧
          positiveNeighbourhood (γ '' I) (c*δ) ⊆ curvedTube (ph j) (ps j) δ a ω ∧
          curvedTube (ph j) (ps j) δ a ω ⊆ positiveNeighbourhood (γ '' I) (C*δ)

theorem refute_claim_40 : ¬ claim_40 := KakeyaSmallFrequencyReadback.refutePrintedCurvedTubeNeighbourhood

open BCJTJoints in
open Set in
open scoped BigOperators in
noncomputable def claim_41 : Prop :=
  ∀ m : ℕ, ∃ L : Finset (Set Space), (∀ l ∈ L, IsLine l) ∧
    L.card ≤ 3 * m ^ 2 ∧ m ^ 3 ≤ Nat.card {p // IsJoint L p}

theorem prove_claim_41 : claim_41 := BCJTJoints.provePrintedLatticeLowerFamily

open BCJTJoints in
open scoped ENNReal in
noncomputable def claim_42 : Prop := printedPerLineJointUpper ∧ printedQuadraticJointUpper

theorem prove_claim_42 : claim_42 := BCJTJoints.provePrintedQuadraticJointBounds

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped ENNReal BigOperators in
noncomputable def claim_43 : Prop :=
  ∀ d : ℕ, 2 ≤ d → globalMultilinearRestriction d →
    ∀ q : ℝ≥0∞, (d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞) ≤ q → kakeyaEstimate d q 0

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped BigOperators ENNReal RealInnerProductSpace in
noncomputable def claim_44 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ a b δ₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < δ₀ ∧
    ∀ (T : Tube d) (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ENNReal.ofReal (a * δ^(d-1)) ≤ volume (tubeSet T δ) ∧
        volume (tubeSet T δ) ≤ ENNReal.ofReal (b * δ^(d-1))

theorem prove_claim_44 : claim_44 := KakeyaRestrictionReadback.provePrintedTubeVolume

open KakeyaRestrictionReadback in
open MeasureTheory in
open scoped RealInnerProductSpace ENNReal BigOperators in
noncomputable def claim_45 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ q : ℝ≥0∞, (d : ℝ≥0∞) / ((d-1 : ℕ) : ℝ≥0∞) ≤ q →
    ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ T : Fin d → List (Tube d), transversal θ T → (∀ j, ∀ t ∈ T j, t.center = 0) →
      let F := fun x : Space d => ∏ j, tubeSum (T j) δ x
      let W := ∏ j, ENNReal.ofReal (δ ^ ((d : ℝ) / q.toReal) * ((T j).length : ℝ))
      ENNReal.ofReal c * W ≤ eLpNorm F (q / (d : ℝ≥0∞)) volume ∧
        eLpNorm F (q / (d : ℝ≥0∞)) volume ≤ ENNReal.ofReal C * W

theorem prove_claim_45 : claim_45 := KakeyaRestrictionReadback.provePrintedCenteredTubeComparability

end Audit.A6048

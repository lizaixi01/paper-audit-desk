import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11405

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def HWpsi {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (K : ℝ) : Prop :=
  ∀ p : ℝ, 1 ≤ p → Integrable (fun ω => |X ω| ^ p) μ ∧
    (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * Real.sqrt p

noncomputable def hwQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j

noncomputable def hwSlice {n : ℕ} {Ω : Type*} (s : Finset (Fin n))
    (X : Fin n → Ω → ℝ) (ω : Ω) : Fin n → ℝ :=
  ∑ j ∈ s, Pi.single j (X j ω)

noncomputable def hwCross {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  ∑ j, (B i j + B j i) * x j

noncomputable def hwStep {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => B j k + 256 * (B i j + B j i) * (B i k + B k i)

noncomputable def hwMass {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j, ((A i j)^2 + (A j i)^2)

def HWSmall {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, |hwQ A x| ≤ (∑ j, (x j)^2) / 8192

def HWInv {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) : Prop :=
  ∀ x : Fin n → ℝ, hwQ A x ≤ hwQ B x ∧
    ∃ w : Fin n → ℝ, (∀ j ∈ s, w j = 0) ∧
      hwQ B x ≤ hwQ A (x + w) - (∑ j, (w j)^2) / 2048

noncomputable def hwEe (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp a)

theorem hwEeAdd (a b : ℝ) : hwEe (a + b) = hwEe a * hwEe b := by
  simp only [hwEe, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos a).le]

theorem hwEeMono {a b : ℝ} (h : a ≤ b) : hwEe a ≤ hwEe b :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

theorem hwEeConst {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : ℝ) (f : Ω → ℝ) :
    (∫⁻ ω, hwEe (a + f ω) ∂μ) = hwEe a * ∫⁻ ω, hwEe (f ω) ∂μ := by
  simp only [hwEeAdd]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem hwMassDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (A i i)^2 ≤ hwMass A i := by
  exact (le_add_of_nonneg_right (sq_nonneg (A i i))).trans
    (Finset.single_le_sum (f := fun j => (A i j)^2 + (A j i)^2)
      (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))

theorem hwExpense (a d m M : ℝ) (hm : m ≤ 2) (ha : a^2 ≤ M) (hd : |d| ≤ 1/8192)
    (h₁ : 0 ≤ d - a) (h₂ : d - a ≤ 4096 * M) :
    d * m + 256 * d^2 ≤ a * m + 4000000 * M := by
  have hh : d^2 ≤ a^2 + (d - a) := by
    have hh₁ : d + a ≤ 1 := by linarith only [(abs_le.mp hd).2, h₁]
    linarith only [mul_le_mul_of_nonneg_right hh₁ h₁]
  linarith only [mul_le_mul_of_nonneg_left hm h₁, hh, h₂, ha, sq_nonneg a]

theorem hwInitial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    HWInv A A s := by
  intro x
  exact ⟨le_rfl, 0, fun _ _ => rfl, by simp⟩

theorem hwSliceInsert {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ)
    (ω : Ω) {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    hwSlice (insert i s) X ω = hwSlice s X ω + Pi.single i (X i ω) := by
  rw [hwSlice, Finset.sum_insert hi, add_comm, hwSlice]

theorem hwSliceAll {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (ω : Ω) :
    hwSlice Finset.univ X ω = fun i => X i ω := by
  ext i
  simp [hwSlice, Finset.sum_apply, Pi.single_apply]

theorem hwSumMass {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, hwMass A i = 2 * ∑ i, ∑ j, (A i j)^2 := by
  simp only [hwMass, Finset.sum_add_distrib, two_mul]
  congr 1
  exact Finset.sum_comm

theorem hwSqSingle {n : ℕ} (w : Fin n → ℝ) (i : Fin n) (y : ℝ) (h : w i = 0) :
    (∑ j, ((w + (Pi.single i y : Fin n → ℝ)) j)^2) = (∑ j, (w j)^2) + y^2 := by
  have he (j : Fin n) : ((w + (Pi.single i y : Fin n → ℝ)) j)^2 =
      (w j)^2 + (if j = i then y^2 else 0) := by
    by_cases hj : j = i
    · subst j
      simp [h]
    · simp [hj]
  simp only [he, Finset.sum_add_distrib]
  simp

theorem hwYoungPair (a b t : ℝ) :
    (a + b) * t ≤ 4096 * (a^2 + b^2) + t^2 / 4096 := by
  nlinarith only [sq_nonneg (4096*a - t), sq_nonneg (4096*b - t),
    sq_nonneg a, sq_nonneg b]

theorem hwExpand {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (x : Fin n → ℝ) (y : ℝ) :
    hwQ B (x + (Pi.single i y : Fin n → ℝ)) = hwQ B x + (hwCross B i x * y + B i i * y^2) := by
  have he (j k : Fin n) :
      B j k * (x + (Pi.single i y : Fin n → ℝ)) j * (x + (Pi.single i y : Fin n → ℝ)) k =
        B j k * x j * x k +
        (if j = i then B i k * x k * y else 0) +
        (if k = i then B j i * x j * y else 0) +
        (if j = i then if k = i then B i i * y^2 else 0 else 0) := by
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> subst_vars <;> ring
  simp only [hwQ, he, Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel, hwCross, add_mul, Finset.sum_mul,
    Finset.sum_add_distrib, add_assoc]

theorem hwQDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    hwQ A (Pi.single i 1) = A i i := by
  simpa [hwCross, hwQ] using hwExpand A i 0 1

theorem hwYoungSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (w : Fin n → ℝ) :
    hwCross A i w ≤ 4096 * hwMass A i + (∑ j, (w j)^2) / 4096 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hwYoungPair (A i j) (A j i) (w j))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at h
  exact h

theorem hwUpdate {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) :
    hwQ (hwStep B i) x = hwQ B x + 256 * (hwCross B i x)^2 := by
  let b : Fin n → ℝ := fun j => (B i j + B j i) * x j
  have he (j k : Fin n) :
      hwStep B i j k * x j * x k = B j k * x j * x k + 256 * (b j * b k) := by
    simp only [hwStep, Matrix.of_apply, b]
    ring
  simp only [hwQ, he, Finset.sum_add_distrib]
  congr 1
  change _ = 256 * (∑ j, b j)^2
  rw [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem hwDiag {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {s : Finset (Fin n)} {i : Fin n}
    (hA : HWSmall A) (h : HWInv A B s) (hi : i ∈ s) :
    |B i i| ≤ 1/8192 ∧ 0 ≤ B i i - A i i ∧ B i i - A i i ≤ 4096 * hwMass A i := by
  obtain ⟨hlo, w, hw, hhi⟩ := h (Pi.single i 1)
  rw [hwQDiag, hwQDiag] at hlo
  rw [hwQDiag, add_comm (Pi.single i 1)] at hhi
  have hsmall := (abs_le.mp (hA (w + Pi.single i 1))).2
  rw [hwSqSingle w i 1 (hw i hi), one_pow] at hsmall
  have hdiag : |A i i| ≤ 1/8192 := by
    have hs := hA ((0 : Fin n → ℝ) + Pi.single i 1)
    rw [hwSqSingle 0 i 1 rfl, zero_add, hwQDiag] at hs
    simpa using hs
  have hn : 0 ≤ ∑ j, (w j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨abs_le.mpr ⟨(abs_le.mp hdiag).1.trans hlo, ?_⟩, sub_nonneg.mpr hlo, ?_⟩
  · linarith only [hhi, hsmall, hn]
  · rw [hwExpand, one_pow, mul_one, mul_one] at hhi
    linarith only [hhi, hwYoungSum A i w, (abs_le.mp (hA w)).2, hn]

theorem hwNext {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {s : Finset (Fin n)} {i : Fin n}
    (hA : HWSmall A) (h : HWInv A B (insert i s)) (hi : i ∉ s) :
    HWInv A (hwStep B i) s := by
  intro x
  rw [hwUpdate]
  refine ⟨le_add_of_le_of_nonneg (h x).1 (by positivity), ?_⟩
  let y := 512 * hwCross B i x
  obtain ⟨w, hw, hup⟩ := (h (x + (Pi.single i y : Fin n → ℝ))).2
  refine ⟨w + (Pi.single i y : Fin n → ℝ), ?_, ?_⟩
  · intro j hj
    have hne : j ≠ i := by
      intro hji
      exact hi (hji ▸ hj)
    simp [hw j (Finset.mem_insert_of_mem hj), hne]
  · have hdiag := (abs_le.mp (hwDiag hA h (Finset.mem_insert_self i s)).1).1
    have hl := mul_le_mul_of_nonneg_right hdiag (sq_nonneg y)
    rw [hwExpand, add_assoc, add_comm (Pi.single i y : Fin n → ℝ) w] at hup
    rw [hwSqSingle w i y (hw i (Finset.mem_insert_self i s))]
    have hr : 256 * (hwCross B i x)^2 ≤
        hwCross B i x * y + B i i * y^2 - y^2/2048 := by
      dsimp [y] at hl ⊢
      linarith only [hl, sq_nonneg (hwCross B i x)]
    linarith only [hr, hup]

noncomputable def hwOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖

noncomputable def hwHS {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j)^2)

theorem hwQBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    |hwQ A x| ≤ hwOp A * ∑ i, (x i)^2 := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  have hq : hwQ A x = inner ℝ (T u) u := by
    change hwQ A x = dotProduct x (star (A.mulVec x))
    rw [star_trivial]
    simp only [hwQ, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mul_comm (x i)]
  calc
    |hwQ A x| = |inner ℝ (T u) u| := congrArg abs hq
    _ ≤ ‖T u‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖T‖ * ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg _)
    _ = hwOp A * ∑ i, (x i)^2 := by
      rw [mul_assoc, ← sq, EuclideanSpace.real_norm_sq_eq]
      rfl

theorem hwOpPos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ≠ 0) :
    0 < hwOp A := by
  unfold hwOp
  apply norm_pos_iff.mpr
  simp [hA]

theorem hwHSPos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ≠ 0) :
    0 < hwHS A := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h
    exact hA (Matrix.ext fun i j => not_not.mp fun hij => h ⟨i, j, hij⟩)
  apply Real.sqrt_pos_of_pos
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, ?_⟩
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hij⟩

theorem hwHSSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (hwHS A)^2 = ∑ i, ∑ j, (A i j)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

open MeasureTheory

lemma hwExpRemainder (x u : ℝ) (hu : 0 ≤ u) (hx : x ≤ u) :
    Real.exp x ≤ 1 + x + x^2 * Real.exp u := by
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg x) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have ht : Real.exp x - 1 ≤ x * Real.exp x := by linarith
  have hr : Real.exp x - 1 - x ≤ x * (Real.exp x - 1) := by linarith
  rcases le_total 0 x with hp | hn
  · have ha := mul_le_mul_of_nonneg_left ht hp
    have hb := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (sq_nonneg x)
    linarith
  · have ha := mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) hn
    have hb := mul_le_mul_of_nonneg_left (Real.one_le_exp hu) (sq_nonneg x)
    linarith

lemma hwPolynomialExp (z : ℝ) (hz : 0 ≤ z) :
    z + z^2 ≤ 20 * Real.exp (z/2) := by
  have h : z ≤ 4 * Real.exp (z/4) := by linarith [Real.add_one_le_exp (z/4)]
  have h2 := pow_le_pow_left₀ hz h 2
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show z/4 + z/4 = z/2 by ring] at h2
  linarith [Real.add_one_le_exp (z/2)]

lemma hwScalarPoint (b d y : ℝ) (hd : |d| ≤ 1/8) :
    Real.exp (b * y + d * y^2) ≤
      1 + (b * y + d * y^2) + 20 * (b^2 + d^2) * Real.exp (b^2) * Real.exp (y^2) := by
  have hx : b * y + d * y^2 ≤ b^2 + y^2/2 := by
    have hh := mul_le_mul_of_nonneg_right (abs_le.mp hd).2 (sq_nonneg y)
    linarith [sq_nonneg (b - y/2), sq_nonneg y]
  have hh : (b * y + d * y^2)^2 ≤ (b^2 + d^2) * (y^2 + (y^2)^2) := by
    linarith [sq_nonneg (b * y^2 - d * y)]
  refine (hwExpRemainder _ _ (by positivity) hx).trans (add_le_add_right ?_ _)
  calc
    _ ≤ (b^2 + d^2) * (20 * Real.exp (y^2/2)) * Real.exp (b^2 + y^2/2) := by
      exact mul_le_mul_of_nonneg_right
        (hh.trans (mul_le_mul_of_nonneg_left (hwPolynomialExp _ (sq_nonneg y))
          (by positivity))) (Real.exp_pos _).le
    _ = _ := by
      rw [Real.exp_add, show Real.exp (y^2) =
        Real.exp (y^2/2) * Real.exp (y^2/2) by rw [← Real.exp_add, add_halves]]
      ring

lemma hwScalarAbsorb (b d m : ℝ) (hd : |d| ≤ 1/8) (hm : 0 ≤ m) (hm2 : m ≤ 2) :
    1 + d * m + 20 * (b^2 + d^2) * Real.exp (b^2) * 2 ≤
      Real.exp (d * m + 256 * (b^2 + d^2)) := by
  have hdm : 1 ≤ 2 * Real.exp (d*m) := by
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp hd).1 hm, Real.add_one_le_exp (d*m)]
  have ha : 1 + d*m ≤ Real.exp (d*m + b^2) := by
    linarith [Real.add_one_le_exp (d*m + b^2), sq_nonneg b]
  have hb : Real.exp (b^2) ≤ 2 * Real.exp (d*m + b^2) := by
    rw [Real.exp_add]
    linarith [mul_le_mul_of_nonneg_right hdm (Real.exp_pos (b^2)).le]
  calc
    _ ≤ Real.exp (d*m + b^2) * (80 * (b^2 + d^2) + 1) := by
      linarith [mul_le_mul_of_nonneg_left hb (add_nonneg (sq_nonneg b) (sq_nonneg d))]
    _ ≤ Real.exp (d*m + b^2) * Real.exp (80 * (b^2 + d^2)) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [sq_nonneg b, sq_nonneg d]

theorem hwScalar {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) (hY1 : Integrable Y μ)
    (hY2 : Integrable (fun ω => (Y ω)^2) μ) (hz : ∫ ω, Y ω ∂μ = 0)
    (he : Integrable (fun ω => Real.exp ((Y ω)^2)) μ)
    (he2 : (∫ ω, Real.exp ((Y ω)^2) ∂μ) ≤ 2) (b d : ℝ) (hd : |d| ≤ 1/8) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (b * Y ω + d * (Y ω)^2)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (d * (∫ ω, (Y ω)^2 ∂μ) + 256 * (b^2 + d^2))) := by
  let c := 20 * (b^2 + d^2) * Real.exp (b^2)
  have hc : 0 ≤ c := by unfold c; positivity
  have hm : (∫ ω, (Y ω)^2 ∂μ) ≤ 2 := by
    refine (integral_mono hY2 he ?_).trans he2
    intro ω
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hlin : Integrable (fun ω => b * Y ω + d * (Y ω)^2) μ :=
    (hY1.const_mul b).add (hY2.const_mul d)
  have hmain : Integrable (fun ω => 1 + (b * Y ω + d * (Y ω)^2)) μ :=
    (integrable_const (μ := μ) (1 : ℝ)).add hlin
  have hdom := hmain.add (he.const_mul c)
  have hf : Integrable (fun ω => Real.exp (b * Y ω + d * (Y ω)^2)) μ := by
    refine hdom.mono_nonneg ?_ (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun ω => hwScalarPoint b d (Y ω) hd)
    exact Measurable.aestronglyMeasurable (by fun_prop)
  rw [← ofReal_integral_eq_lintegral_ofReal hf
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  refine (integral_mono hf hdom (fun ω => hwScalarPoint b d (Y ω) hd)).trans ?_
  change (∫ ω, 1 + (b * Y ω + d * (Y ω)^2) + c * Real.exp ((Y ω)^2) ∂μ) ≤ _
  rw [integral_add hmain (he.const_mul c), integral_add (integrable_const (1 : ℝ)) hlin,
    integral_add (hY1.const_mul b) (hY2.const_mul d), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_const_mul, integral_const_mul, hz, mul_zero, zero_add]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left he2 hc) (1 + d * (∫ ω, (Y ω)^2 ∂μ))).trans
    (hwScalarAbsorb b d _ hd (integral_nonneg fun ω => sq_nonneg (Y ω)) hm)

open MeasureTheory

lemma hwExpCoeff (n : ℕ) :
    ((n : ℝ) / 32) ^ n / (n.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
  have hb := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  calc
    _ = ((n : ℝ) ^ n / (n.factorial : ℝ)) / 32 ^ n := by rw [div_pow, div_right_comm]
    _ ≤ Real.exp n / 32 ^ n := div_le_div_of_nonneg_right hb (by positivity)
    _ = (Real.exp 1 / 32) ^ n := by rw [div_pow, Real.exp_one_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_three]) n

lemma hwMomentCoeff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {K : ℝ} (hK : 0 < K) (hp : HWpsi μ X K) (n : ℕ) :
    Integrable (fun ω => ((X ω / (8*K))^2)^n / (n.factorial : ℝ)) μ ∧
    (∫ ω, ((X ω / (8*K))^2)^n / (n.factorial : ℝ) ∂μ) ≤ (1 / 2 : ℝ) ^ n := by
  by_cases hn : n = 0
  · simp [hn]
  have hpos : 0 < 2 * n := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hn)
  obtain ⟨hint, hbound⟩ := hp ((2 * n : ℕ) : ℝ) (by exact_mod_cast (Nat.succ_le_of_lt hpos : 1 ≤ 2*n))
  simp only [Real.rpow_natCast, pow_abs_two_mul] at hint hbound
  have hnonneg : 0 ≤ ∫ ω, (X ω) ^ (2*n) ∂μ :=
    integral_nonneg fun ω => by rw [pow_mul]; positivity
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg hnonneg _) hbound (2*n)
  rw [one_div, Real.rpow_inv_natCast_pow hnonneg hpos.ne'] at hh
  have hf (ω : Ω) : ((X ω / (8*K))^2)^n = (X ω)^(2*n) / (8*K)^(2*n) := by
    rw [← pow_mul, div_pow]
  simp only [hf]
  refine ⟨(hint.div_const _).div_const _, ?_⟩
  rw [integral_div, integral_div]
  refine le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hh (by positivity)) (by positivity)) ?_
  rw [← div_pow, pow_mul, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have heq : K ^ 2 * ((2 * n : ℕ) : ℝ) / (8 * K) ^ 2 = (n : ℝ) / 32 := by
    push_cast
    field_simp
    ring
  rw [heq]
  exact hwExpCoeff n

theorem hwMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {K : ℝ} (hK : 0 < K) (_hX : Measurable X) (hp : HWpsi μ X K) :
    Integrable (fun ω => Real.exp ((X ω / (8*K))^2)) μ ∧
    (∫ ω, Real.exp ((X ω / (8*K))^2) ∂μ) ≤ 2 := by
  let F : ℕ → Ω → ℝ := fun n ω => ((X ω / (8*K))^2)^n / (n.factorial : ℝ)
  have hpos (n : ℕ) (ω : Ω) : 0 ≤ F n ω := by unfold F; positivity
  have hbound (n : ℕ) : (∫ ω, F n ω ∂μ) ≤ (1 / 2 : ℝ) ^ n := (hwMomentCoeff hK hp n).2
  have hs : Summable fun n => ∫ ω, ‖F n ω‖ ∂μ := by
    simp only [Real.norm_of_nonneg (hpos _ _)]
    exact hasSum_geometric_two.summable.of_nonneg_of_le
      (fun n => integral_nonneg (hpos n)) hbound
  have ht := hasSum_integral_of_summable_integral_norm
    (fun n => (hwMomentCoeff hK hp n).1) hs
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine ⟨Integrable.of_integral_ne_zero ?_, hasSum_le hbound ht hasSum_geometric_two⟩
  have hl := le_hasSum ht 0 (fun n _ => integral_nonneg (hpos n))
  apply ne_of_gt
  exact lt_of_lt_of_le (by simp) hl

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem hwSplit {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    {s : Finset (Fin n)} {i : Fin n} (his : i ∉ s)
    (F : (Fin n → ℝ) → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    (∫⁻ ω, F (hwSlice s X ω) (X i ω) ∂μ) =
    ∫⁻ ω, ∫⁻ v, F (hwSlice s X ω) (X i v) ∂μ ∂μ := by
  let E : Fin n → ℝ → (Fin n → ℝ) := fun j x => Pi.single j x
  have hE (j : Fin n) : Measurable (E j) := by
    refine Measurable.of_eval fun k => ?_
    by_cases hk : k = j
    · simp only [E, hk, Pi.single_eq_same]
      exact measurable_id
    · simp only [E, Pi.single_eq_of_ne hk]
      exact measurable_const
  let Z : Fin n → Ω → (Fin n → ℝ) := fun j => E j ∘ X j
  have hZ (j : Fin n) : Measurable (Z j) := (hE j).comp (hm j)
  have hZi : iIndepFun Z μ := hi.comp E hE
  have hsum : hwSlice s X = ∑ j ∈ s, Z j := by
    funext ω
    exact (Finset.sum_apply ω s Z).symm
  have hslice : Measurable (hwSlice s X) :=
    s.measurable_sum (f := Z) (fun j _ => hZ j)
  have hind : IndepFun (hwSlice s X) (X i) μ := by
    rw [hsum]
    have h := (hZi.indepFun_finsetSum_of_notMem hZ his).comp
      measurable_id (measurable_pi_apply i)
    simpa only [Function.comp_def, id_eq, Z, E, Pi.single_eq_same] using h
  calc
    _ = ∫⁻ p, Function.uncurry F p ∂μ.map (fun ω => (hwSlice s X ω, X i ω)) :=
      (lintegral_map hF (hslice.prodMk (hm i))).symm
    _ = ∫⁻ z, Function.uncurry F (Prod.map (hwSlice s X) (X i) z) ∂μ.prod μ := by
      rw [hind.map_prod_eq_prod_map_map hslice.aemeasurable (hm i).aemeasurable,
        Measure.map_prod_map μ μ hslice (hm i), lintegral_map hF (hslice.prodMap (hm i))]
    _ = _ := lintegral_prod _ (hF.comp (hslice.prodMap (hm i))).aemeasurable

theorem hwMean {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (h1 : ∀ i, Integrable (X i) μ) (h2 : ∀ i, Integrable (fun ω => (X i ω)^2) μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0) (A : Matrix (Fin n) (Fin n) ℝ) :
    (∫ ω, hwQ A (fun i => X i ω) ∂μ) =
    ∑ i, A i i * (∫ ω, (X i ω)^2 ∂μ) := by
  have hterm (i j : Fin n) : Integrable (fun ω => A i j * (X i ω * X j ω)) μ := by
    apply Integrable.const_mul
    by_cases hij : i = j
    · subst j
      simpa only [sq] using h2 i
    · exact (hi.indepFun hij).integrable_mul (h1 i) (h1 j)
  simp only [hwQ, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hterm i j), Finset.sum_eq_single i]
  · simp only [integral_const_mul, sq]
  · intro j _ hji
    rw [integral_const_mul, (hi.indepFun hji.symm).integral_fun_mul_eq_mul_integral
      (hm i).aestronglyMeasurable (hm j).aestronglyMeasurable, hz i, zero_mul, mul_zero]
  · simp

open MeasureTheory

lemma hwTailSide {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} (hW : Measurable W) {u : ℝ}
    (hg : (∫⁻ ω, ENNReal.ofReal (Real.exp (W ω)) ∂μ) ≤ ENNReal.ofReal (Real.exp u))
    (v : ℝ) (s : Set Ω) (hs : ∀ ω ∈ s, v ≤ W ω) :
    μ.real s ≤ Real.exp (u - v) := by
  have hm : ENNReal.ofReal (Real.exp v) * μ s ≤ ENNReal.ofReal (Real.exp u) := by
    refine le_trans ?_ ((mul_meas_ge_le_lintegral hW.exp.ennreal_ofReal
      (ENNReal.ofReal (Real.exp v))).trans hg)
    have hsub : s ⊆ {ω | ENNReal.ofReal (Real.exp v) ≤ ENNReal.ofReal (Real.exp (W ω))} := by
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hs ω hω))
    exact mul_le_mul_right (measure_mono hsub) _
  have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hd
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hd

theorem hwTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : Measurable Z) {S R : ℝ} (hS : 0 < S) (hR : 0 < R)
    (hg : ∀ r : ℝ, |r| * R ≤ 1/1048576 →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (r * Z ω)) ∂μ) ≤
        ENNReal.ofReal (Real.exp (100000000000 * r^2 * S)))
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | |Z ω| > t} ≤ 2 * Real.exp (-(1/400000000000) * min (t^2/S) (t/R)) := by
  let r := (1 / 200000000000 : ℝ) * min (t/S) (1/R)
  have hr : 0 ≤ r := by unfold r; positivity
  have hrS : r * S ≤ (1 / 200000000000) * t := by
    unfold r
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hS.le).trans_eq (div_mul_cancel₀ _ hS.ne')
  have hrR : |r| * R ≤ 1 / 1048576 := by
    rw [abs_of_nonneg hr]
    unfold r
    rw [mul_assoc]
    have h := (mul_le_mul_of_nonneg_right (min_le_right (t/S) (1/R)) hR.le).trans_eq
      (div_mul_cancel₀ _ hR.ne')
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1/200000000000)).trans
      (by norm_num)
  have hopt : 100000000000 * r^2 * S - r*t ≤ -(1/400000000000) * min (t^2/S) (t/R) := by
    have e : r*t = 1/200000000000 * min (t^2/S) (t/R) := by
      unfold r
      rw [mul_assoc, min_mul_of_nonneg _ _ ht, show t / S * t = t^2 / S by ring,
        show 1 / R * t = t / R by ring]
    linarith only [e, mul_le_mul_of_nonneg_left hrS hr]
  have hu := hwTailSide (hZ.const_mul r) (hg r hrR) (r*t) {ω | t < Z ω}
    (fun _ hω => mul_le_mul_of_nonneg_left (le_of_lt hω) hr)
  have hl := hwTailSide (hZ.const_mul (-r)) (hg (-r) (by rw [abs_neg]; exact hrR))
    (r*t) {ω | t < -Z ω} (fun ω hω => by
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (le_of_lt hω) hr)
  rw [neg_sq] at hl
  have hsub : {ω | |Z ω| > t} ⊆ {ω | t < Z ω} ∪ {ω | t < -Z ω} := by
    intro ω h
    change t < |Z ω| at h
    change t < Z ω ∨ t < -Z ω
    exact lt_abs.mp h
  rw [two_mul]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (hu.trans (Real.exp_le_exp.mpr hopt)) (hl.trans (Real.exp_le_exp.mpr hopt))))

theorem hwPoint {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Fin n → Ω → ℝ}
    (hm : ∀ i, Measurable (Y i)) (h1 : ∀ i, Integrable (Y i) μ)
    (h2 : ∀ i, Integrable (fun ω => (Y i ω)^2) μ)
    (hz : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    (he : ∀ i, Integrable (fun ω => Real.exp ((Y i ω)^2)) μ ∧
      (∫ ω, Real.exp ((Y i ω)^2) ∂μ) ≤ 2)
    {A B : Matrix (Fin n) (Fin n) ℝ} {s : Finset (Fin n)} {i : Fin n}
    (hA : HWSmall A) (h : HWInv A B s) (hi : i ∈ s) (x : Fin n → ℝ) :
    (∫⁻ v, hwEe (hwQ B x + (hwCross B i x * Y i v + B i i * (Y i v)^2)) ∂μ) ≤
      hwEe (A i i * (∫ v, (Y i v)^2 ∂μ) + 4000000 * hwMass A i + hwQ (hwStep B i) x) := by
  obtain ⟨hd, h₁, h₂⟩ := hwDiag hA h hi
  have hsc := hwScalar (hm i) (h1 i) (h2 i) (hz i) (he i).1 (he i).2
    (hwCross B i x) (B i i) (hd.trans (by norm_num))
  have hm2 : (∫ ω, (Y i ω)^2 ∂μ) ≤ 2 := by
    refine (integral_mono (h2 i) (he i).1 ?_).trans (he i).2
    intro ω
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hc := hwExpense _ _ _ _ hm2 (hwMassDiag A i) hd h₁ h₂
  rw [hwEeConst, hwUpdate]
  refine (mul_le_mul_right hsc (hwEe (hwQ B x))).trans ?_
  change hwEe _ * hwEe (B i i * _ + 256 * _) ≤ _
  rw [← hwEeAdd]
  apply hwEeMono
  linarith only [hc]

theorem hwInduct {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Fin n → Ω → ℝ}
    (hm : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (h1 : ∀ i, Integrable (Y i) μ)
    (h2 : ∀ i, Integrable (fun ω => (Y i ω)^2) μ)
    (hz : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    (he : ∀ i, Integrable (fun ω => Real.exp ((Y i ω)^2)) μ ∧
      (∫ ω, Real.exp ((Y i ω)^2) ∂μ) ≤ 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : HWSmall A) (s : Finset (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (h : HWInv A B s) :
    (∫⁻ ω, hwEe (hwQ B (hwSlice s Y ω)) ∂μ) ≤
      hwEe (∑ i ∈ s, (A i i * (∫ v, (Y i v)^2 ∂μ) + 4000000 * hwMass A i)) := by
  induction s using Finset.induction_on generalizing B with
  | empty => simp [hwSlice, hwQ, hwEe]
  | @insert i s his ih =>
    let F := fun (x : Fin n → ℝ) (y : ℝ) =>
      hwEe (hwQ B x + (hwCross B i x * y + B i i * y^2))
    have hF : Measurable (Function.uncurry F) := by
      unfold Function.uncurry F hwEe hwQ hwCross
      fun_prop
    let c := A i i * (∫ v, (Y i v)^2 ∂μ) + 4000000 * hwMass A i
    simp only [hwSliceInsert Y _ his, hwExpand]
    change (∫⁻ ω, F (hwSlice s Y ω) (Y i ω) ∂μ) ≤ _
    rw [hwSplit hm hind his F hF, Finset.sum_insert his, hwEeAdd]
    calc
      _ ≤ ∫⁻ ω, hwEe (c + hwQ (hwStep B i) (hwSlice s Y ω)) ∂μ :=
        lintegral_mono fun ω => hwPoint hm h1 h2 hz he hA h
          (Finset.mem_insert_self i s) (hwSlice s Y ω)
      _ = hwEe c * (∫⁻ ω, hwEe (hwQ (hwStep B i) (hwSlice s Y ω)) ∂μ) :=
        hwEeConst μ c _
      _ ≤ _ := mul_le_mul_right (ih _ (hwNext hA h his)) (hwEe c)

theorem hwCentered {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Fin n → Ω → ℝ}
    (hm : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (h1 : ∀ i, Integrable (Y i) μ)
    (h2 : ∀ i, Integrable (fun ω => (Y i ω)^2) μ)
    (hz : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    (he : ∀ i, Integrable (fun ω => Real.exp ((Y i ω)^2)) μ ∧
      (∫ ω, Real.exp ((Y i ω)^2) ∂μ) ≤ 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : HWSmall A) :
    (∫⁻ ω, hwEe (hwQ A (fun i => Y i ω) - (∫ v, hwQ A (fun i => Y i v) ∂μ)) ∂μ) ≤
      hwEe (8000000 * ∑ i, ∑ j, (A i j)^2) := by
  have hs := hwInduct hm hind h1 h2 hz he hA Finset.univ A (hwInitial A _)
  simp only [hwSliceAll, Finset.sum_add_distrib, ← Finset.mul_sum, hwSumMass] at hs
  rw [hwMean hm hind h1 h2 hz A]
  simp only [sub_eq_neg_add]
  rw [hwEeConst]
  refine (mul_le_mul_right hs _).trans ?_
  rw [← hwEeAdd]
  apply hwEeMono
  exact le_of_eq (by ring)

theorem hwScaledQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (u : ℝ) :
    hwQ (u • A) x = u * hwQ A x := by
  simp only [hwQ, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem hwUndoScale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (r : ℝ) {u : ℝ} (hu : 0 < u) :
    hwQ ((r * u^2) • A) (fun i => x i / u) = r * hwQ A x := by
  simp only [hwQ, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem hwScaledSmall {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {r K : ℝ}
    (hr : |r| * (K^2 * hwOp A) ≤ 1 / 1048576) :
    HWSmall ((r * (8*K)^2) • A) := by
  intro x
  rw [hwScaledQ, abs_mul, abs_mul r, abs_of_nonneg (sq_nonneg (8*K))]
  refine (mul_le_mul_of_nonneg_left (hwQBound A x) (by positivity :
    0 ≤ |r| * (8*K)^2)).trans ?_
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (x j))
  linarith only [mul_le_mul_of_nonneg_right hr hsum, hsum]

theorem hwScaledMass {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r K : ℝ) :
    8000000 * (∑ i, ∑ j, (((r * (8*K)^2) • A) i j)^2) ≤
      100000000000 * r^2 * (K^4 * (hwHS A)^2) := by
  have heq (u : ℝ) :
      (∑ i, ∑ j, ((u • A) i j)^2) = u^2 * (hwHS A)^2 := by
    simp only [hwHSSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [heq]
  linarith only [show 0 ≤ r^2 * (K^4 * (hwHS A)^2) by positivity]

theorem hwXOne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {K : ℝ}
    (h : HWpsi μ X K) :
    Integrable (fun ω => |X ω|) μ ∧ (∫ ω, |X ω| ∂μ) ≤ K := by
  simpa using h 1 le_rfl

theorem hwXTwo {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {K : ℝ}
    (h : HWpsi μ X K) : Integrable (fun ω => (X ω)^2) μ := by
  simpa only [Real.rpow_two, sq_abs] using (h 2 (by norm_num)).1

theorem hwDegenerate {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ} {K : ℝ}
    (hp : ∀ i, HWpsi μ (X i) K) (A : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (ht : 0 ≤ t) (h : K ≤ 0 ∨ A = 0) :
    μ.real {ω | |hwQ A (fun i => X i ω) - (∫ v, hwQ A (fun i => X i v) ∂μ)| > t} = 0 := by
  have hzero : (fun ω => hwQ A (fun i => X i ω)) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    rcases h with hk | ha
    · have hz : ∀ᵐ ω ∂μ, ∀ i, X i ω = 0 := by
        refine ae_all_iff.mpr fun i => ?_
        obtain ⟨ha, hb⟩ := hwXOne (hp i)
        have hs : (∫ ω, |X i ω| ∂μ) = 0 :=
          le_antisymm (hb.trans hk) (integral_nonneg fun _ => abs_nonneg _)
        have hz := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) ha).mp hs
        filter_upwards [hz] with ω hω
        exact abs_eq_zero.mp hω
      filter_upwards [hz] with ω hω
      simp [hwQ, hω]
    · simp [ha, hwQ]
  have hμ : (∫ v, hwQ A (fun i => X i v) ∂μ) = 0 := by
    rw [integral_congr_ae hzero, integral_zero]
  rw [hμ]
  refine (measureReal_congr (t := ∅) ?_).trans measureReal_empty
  filter_upwards [hzero] with ω hω
  change hwQ A (fun i => X i ω) = 0 at hω
  change (|hwQ A (fun i => X i ω) - 0| > t) ↔ False
  rw [hω, sub_zero, abs_zero]
  exact iff_false_intro (not_lt.mpr ht)

theorem hwMainMgf {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ} {K : ℝ}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0) (hp : ∀ i, HWpsi μ (X i) K) (hk : 0 < K)
    (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (hr : |r| * (K^2 * hwOp A) ≤ 1 / 1048576) :
    (∫⁻ ω, hwEe (r * (hwQ A (fun i => X i ω) - (∫ v, hwQ A (fun i => X i v) ∂μ))) ∂μ) ≤
      hwEe (100000000000 * r^2 * (K^4 * (hwHS A)^2)) := by
  let Y := fun i ω => X i ω / (8*K)
  have hym (i : Fin n) : Measurable (Y i) := (hm i).div_const _
  have hyi : iIndepFun Y μ := by
    let g : Fin n → ℝ → ℝ := fun _ x => x / (8*K)
    exact hi.comp g (fun _ => measurable_id.div_const _)
  have hy1 (i : Fin n) : Integrable (Y i) μ := by
    have hxi : Integrable (X i) μ :=
      (hwXOne (hp i)).1.mono' (hm i).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => (Real.norm_eq_abs _).le)
    exact hxi.div_const _
  have hy2 (i : Fin n) : Integrable (fun ω => (Y i ω)^2) μ := by
    simp only [Y, div_pow]
    exact (hwXTwo (hp i)).div_const _
  have hyz (i : Fin n) : (∫ ω, Y i ω ∂μ) = 0 := by
    unfold Y
    rw [integral_div, hz, zero_div]
  have hc := hwCentered hym hyi hy1 hy2 hyz
    (fun i => hwMoment hk (hm i) (hp i)) (hwScaledSmall A hr)
  have heq (ω : Ω) : hwQ ((r * (8*K)^2) • A) (fun i => Y i ω) =
      r * hwQ A (fun i => X i ω) :=
    hwUndoScale A (fun i => X i ω) r (show 0 < 8*K by positivity)
  simp only [heq, integral_const_mul, ← mul_sub] at hc
  exact hc.trans (hwEeMono (hwScaledMass A r K))

universe u

-- [REPAIR] TYPO_FIX L130-L136: read X in the moment formula as the same scalar xi whose norm is defined.
-- [REPAIR] IMPLICIT_GUARD L131-L135: finite moments require integrability for each real p >= 1.
-- [REPAIR] SAFE_GENERALIZATION L149-L155,L200: allow n = 0 and bound the strict tail by zero for K <= 0 or A = 0 without division.
def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
  ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → ℝ) (K : ℝ),
    (∀ i, Measurable (X i)) → iIndepFun X μ →
    (∀ i, ∫ ω, X i ω ∂μ = 0) → (∀ i, HWpsi μ (X i) K) →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ), 0 ≤ t →
      μ.real {ω | |hwQ A (fun i => X i ω) - (∫ v, hwQ A (fun i => X i v) ∂μ)| > t} ≤
        if K ≤ 0 ∨ A = 0 then 0 else
          2 * Real.exp (-c * min (t^2 / (K^4 * (hwHS A)^2)) (t / (K^2 * hwOp A)))

theorem prove_claim_1 : claim_1 := by
  refine ⟨1/400000000000, by norm_num, ?_⟩
  intro n Ω _ μ _ X K hm hi hz hp A t ht
  split
  next h => exact (hwDegenerate hp A t ht h).le
  next h =>
    have hk : 0 < K := lt_of_not_ge (fun hK => h (Or.inl hK))
    have ha : A ≠ 0 := fun hA => h (Or.inr hA)
    let Z := fun ω => hwQ A (fun i => X i ω) - (∫ v, hwQ A (fun i => X i v) ∂μ)
    have hZ : Measurable Z := by
      unfold Z hwQ
      fun_prop
    exact hwTail hZ (mul_pos (pow_pos hk 4) (pow_pos (hwHSPos A ha) 2))
      (mul_pos (pow_pos hk 2) (hwOpPos A ha)) (hwMainMgf hm hi hz hp hk A) t ht

end Audit.A11405

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11417

open MeasureTheory Matrix
open scoped ENNReal BigOperators Matrix

noncomputable def qtSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

noncomputable def qtOp {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)‖

noncomputable def qtE (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

-- [REPAIR] The ratio at A = 0 is undefined in print. Use total division (0/0 = 0).
-- [REPAIR] In this case both squared norms vanish and the strict event is empty.
noncomputable def qtThreshold (T D L M σ t : ℝ) : ℝ :=
  σ^2 * (T + 2 * Real.sqrt (D * t) + 2 * L * t) +
    M * Real.sqrt (1 + 4 * Real.sqrt (L^2 / D * t) + 4 * L^2 / D * t)

-- [REPAIR] Natural dimensions include empty index sets. The zero-form case covers them.
-- [REPAIR] Random vectors are measurable on a probability space. Nonnegative
-- [REPAIR] extended integrals encode the MGF including its required finiteness.
def claim_1 : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (σ : ℝ),
    Measurable X → 0 ≤ σ →
    (∀ α : Fin n → ℝ, (∫⁻ ω, qtE (α ⬝ᵥ (X ω - μ)) ∂P) ≤ qtE (σ^2 * qtSq α / 2)) →
    ∀ t : ℝ, 0 < t →
    let B := Aᵀ * A
    P.real {ω | qtSq (A *ᵥ X ω) >
      qtThreshold B.trace (B^2).trace (qtOp B) (qtSq (A *ᵥ μ)) σ t} ≤ Real.exp (-t)

def qtSpectralLaw : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
  let B := Aᵀ * A
  ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
    (∀ i, 0 ≤ d i ∧ d i ≤ qtOp B) ∧
    (∀ x, qtSq (A *ᵥ x) = ∑ i, d i * ((U *ᵥ x) i)^2) ∧
    (∀ a, qtSq (Uᵀ *ᵥ a) = qtSq a) ∧
    B.trace = ∑ i, d i ∧ (B^2).trace = ∑ i, (d i)^2

def qtGaussLaw : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W Y : Ω → ℝ) (C μ a σ : ℝ), Measurable W → Measurable Y →
    0 ≤ a → 0 < 1 - 2*a*σ^2 →
    (∀ z : ℝ, (∫⁻ ω, qtE (W ω + z * Y ω) ∂P) ≤ qtE (C + z * μ + σ^2*z^2/2)) →
    (∫⁻ ω, qtE (W ω + a*(Y ω)^2) ∂P) ≤
      qtE (C + (-Real.log (1-2*a*σ^2)/2 + a*μ^2/(1-2*a*σ^2)))

def qtInductLaw : Prop :=
  ∀ {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin n → ℝ) (μ a : Fin n → ℝ) (σ : ℝ), Measurable X →
    (∀ i, 0 ≤ a i ∧ 0 < 1-2*a i*σ^2) →
    (∀ α : Fin n → ℝ, (∫⁻ ω, qtE (α ⬝ᵥ X ω) ∂P) ≤ qtE (α ⬝ᵥ μ + σ^2 * qtSq α / 2)) →
    (∫⁻ ω, qtE (∑ i, a i*(X ω i)^2) ∂P) ≤
      qtE (∑ i, (-Real.log (1-2*a i*σ^2)/2 + a i*(μ i)^2/(1-2*a i*σ^2)))

def qtLogLaw : Prop :=
  ∀ {n : ℕ} (d μ : Fin n → ℝ) (σ η L : ℝ),
    (∀ i, 0 ≤ d i ∧ d i ≤ L) → 0 ≤ η → 0 < 1-2*η*L*σ^2 →
    (∑ i, (-Real.log (1-2*(η*d i)*σ^2)/2 + (η*d i)*(μ i)^2/(1-2*(η*d i)*σ^2))) ≤
    η*σ^2*(∑ i,d i) + (η^2*σ^4*(∑ i, (d i)^2) + η*(∑ i,d i*(μ i)^2))/(1-2*η*L*σ^2)

def qtTiltLaw : Prop :=
  ∀ T D L M σ t : ℝ, 0 < D → 0 ≤ L → 0 < σ → 0 < t →
    ∃ η : ℝ, 0 < η ∧ 0 < 1-2*η*L*σ^2 ∧
    η*σ^2*T + (η^2*σ^4*D + η*M)/(1-2*η*L*σ^2) - η * qtThreshold T D L M σ t = -t

def qtZeroLaw : Prop :=
  ∀ {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin n → ℝ) (μ : Fin n → ℝ), Measurable X →
    (∀ α : Fin n → ℝ, (∫⁻ ω, qtE (α ⬝ᵥ (X ω - μ)) ∂P) ≤ qtE (0^2 * qtSq α / 2)) →
    X =ᵐ[P] fun _ => μ

open Matrix

private lemma qtGramSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    qtSq (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
  simp only [qtSq, dotProduct, pow_two]

private lemma qtEigenOp {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : B.IsHermitian) (i : Fin n) : h.eigenvalues i ≤ qtOp B := by
  let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)
  have he : T (h.eigenvectorBasis i) = h.eigenvalues i • h.eigenvectorBasis i := by
    apply PiLp.ext
    intro j
    exact congrFun (h.mulVec_eigenvectorBasis i) j
  have hn := T.le_opNorm (h.eigenvectorBasis i)
  rw [he, norm_smul, h.eigenvectorBasis.orthonormal.1 i, mul_one, mul_one,
    Real.norm_eq_abs] at hn
  exact (le_abs_self _).trans hn

private lemma qtDiagSq {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (d x : Fin n → ℝ) :
    x ⬝ᵥ ((V * diagonal d * Vᵀ) *ᵥ x) =
      ∑ i, d i * ((Vᵀ *ᵥ x) i)^2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal, pow_two, mul_left_comm]

private lemma qtDiagTraceSq {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (hv : Vᵀ * V = 1) (d : Fin n → ℝ) :
    ((V * diagonal d * Vᵀ)^2).trace = ∑ i, (d i)^2 := by
  let D := diagonal d
  have hs : (V * D * Vᵀ)^2 = V * (D * D) * Vᵀ := by
    rw [pow_two, Matrix.mul_assoc (V * D) Vᵀ, ← Matrix.mul_assoc Vᵀ (V * D) Vᵀ,
      ← Matrix.mul_assoc Vᵀ V D, hv, Matrix.one_mul, ← Matrix.mul_assoc (V * D) D Vᵀ,
      Matrix.mul_assoc V D D]
  rw [hs, trace_mul_cycle, hv, Matrix.one_mul]
  simp only [D, diagonal_mul_diagonal, trace_diagonal, pow_two]

theorem qt_spectral : qtSpectralLaw := by
  intro m n A
  have hp : (Aᵀ * A).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self A
  let h := hp.isHermitian
  let d : Fin n → ℝ := h.eigenvalues
  let V : Matrix (Fin n) (Fin n) ℝ := h.eigenvectorUnitary
  have hv : Vᵀ * V = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hs : Aᵀ * A = V * diagonal d * Vᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial V, ← star_eq_conjTranspose]
    exact h.spectral_theorem
  refine ⟨Vᵀ, d, fun i => ⟨hp.eigenvalues_nonneg i, qtEigenOp h i⟩,
    ?_, ?_, ?_, ?_⟩
  · intro x
    rw [qtGramSq, hs, qtDiagSq]
  · intro a
    rw [transpose_transpose, qtGramSq, hv, one_mulVec]
    simp only [qtSq, dotProduct, pow_two]
  · rw [hs, trace_mul_cycle, hv, Matrix.one_mul, trace_diagonal]
  · rw [hs, qtDiagTraceSq V hv]

open MeasureTheory
open scoped ENNReal

private noncomputable def qtDensity (z : ℝ) : ℝ :=
  Real.sqrt (1 / (2 * Real.pi)) * Real.exp (-z^2 / 2)

private lemma qtGaussShift (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    (∫⁻ z : ℝ, ENNReal.ofReal (a * Real.exp (-b * (z - c)^2))) =
      ENNReal.ofReal (a * Real.sqrt (Real.pi / b)) := by
  have hi : Integrable (fun z : ℝ => a * Real.exp (-b * (z - c)^2)) :=
    ((integrable_exp_neg_mul_sq hb).comp_sub_right c).const_mul a
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => mul_nonneg ha (Real.exp_pos _).le), integral_const_mul,
    integral_sub_right_eq_self (μ := volume) (fun x : ℝ => Real.exp (-b * x^2)) c,
    integral_gaussian]

private lemma qtGaussScale (t : ℝ) (ht : 0 < t) :
    Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / (t / 2)) =
      Real.exp (-Real.log t / 2) := by
  have hp := Real.pi_pos
  have hh : Real.log (Real.sqrt (1 / t)) = -Real.log t / 2 := by
    rw [Real.log_sqrt (by positivity), one_div, Real.log_inv]
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 / (2 * Real.pi)), ← hh,
    Real.exp_log (by positivity)]
  congr 1
  field_simp

-- The scalar Gaussian tilt is valid up to the strict integrability boundary.
private lemma qtGaussMix (C y a σ : ℝ) (ha : 0 ≤ a) (ht : 0 < 1 - 2*a*σ^2) :
    (∫⁻ z : ℝ, ENNReal.ofReal (qtDensity z) *
      qtE (C + (Real.sqrt (2*a)*z)*y + σ^2*(Real.sqrt (2*a)*z)^2/2)) =
      qtE (C + (-Real.log (1-2*a*σ^2)/2 + a*y^2/(1-2*a*σ^2))) := by
  let t := 1 - 2*a*σ^2
  let r := Real.sqrt (2*a)
  have hp : 0 < t := ht
  have hr : r^2 = 2*a := Real.sq_sqrt (by positivity)
  have hs (z : ℝ) :
      -z^2/2 + (C + (r*z)*y + σ^2*(r*z)^2/2) =
        (C + a*y^2/t) + -(t/2)*(z-r*y/t)^2 := by
    calc
      _ = C + r*y*z - t*z^2/2 := by rw [mul_pow, hr]; unfold t; ring
      _ = C + (r^2/2)*y^2/t + -(t/2)*(z-r*y/t)^2 := by field_simp; ring
      _ = _ := by rw [hr]; ring
  calc
    _ = ∫⁻ z : ℝ, ENNReal.ofReal
        (Real.sqrt (1 / (2 * Real.pi)) * Real.exp (C + a*y^2/t) *
          Real.exp (-(t/2) * (z-r*y/t)^2)) := by
      apply lintegral_congr
      intro z
      have hw : 0 ≤ qtDensity z := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
      change ENNReal.ofReal (qtDensity z) * qtE (C + (r*z)*y + σ^2*(r*z)^2/2) = _
      rw [qtE, ← ENNReal.ofReal_mul hw, qtDensity, mul_assoc, ← Real.exp_add,
        hs, Real.exp_add, mul_assoc]
    _ = _ := by
      rw [qtGaussShift]
      · rw [mul_right_comm, qtGaussScale t hp, ← Real.exp_add, qtE]
        change ENNReal.ofReal (Real.exp _) =
          ENNReal.ofReal (Real.exp (C + (-Real.log t / 2 + a*y^2/t)))
        rw [add_left_comm]
      · positivity
      · positivity

private lemma qtGaussLinear (C y a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ z : ℝ, ENNReal.ofReal (qtDensity z) * qtE (C + (Real.sqrt (2*a)*z)*y)) =
      qtE (C + a*y^2) := by
  simpa using qtGaussMix C y a 0 ha (by simp)

theorem qt_gauss : qtGaussLaw := by
  intro Ω m P p W Y C μ a σ hW hY ha ht h
  let f : Ω → ℝ → ℝ≥0∞ := fun ω z =>
    ENNReal.ofReal (qtDensity z) * qtE (W ω + (Real.sqrt (2*a)*z)*Y ω)
  have hf : Measurable (Function.uncurry f) := by
    simp only [f, qtDensity, qtE]
    fun_prop
  calc
    _ = ∫⁻ ω, ∫⁻ z : ℝ, f ω z ∂volume ∂P := by
      exact lintegral_congr fun ω => (qtGaussLinear (W ω) (Y ω) a ha).symm
    _ = ∫⁻ z : ℝ, ∫⁻ ω, f ω z ∂P := lintegral_lintegral_swap (f := f) hf.aemeasurable
    _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (qtDensity z) *
        qtE (C + (Real.sqrt (2*a)*z)*μ + σ^2*(Real.sqrt (2*a)*z)^2/2) := by
      refine lintegral_mono fun z => ?_
      dsimp only [f]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (h (Real.sqrt (2*a)*z)) _
    _ = _ := qtGaussMix C μ a σ ha ht

open MeasureTheory
open scoped Matrix ENNReal

private lemma qtISq {n : ℕ} (α : Fin n → ℝ) {i : Fin n} (h : α i = 0) (z : ℝ) :
    qtSq (α + (Pi.single i z : Fin n → ℝ)) = qtSq α + z^2 := by
  have hsq (x : Fin n → ℝ) : qtSq x = x ⬝ᵥ x := by simp only [qtSq, dotProduct, sq]
  rw [hsq, hsq, add_dotProduct, dotProduct_add, dotProduct_single, single_dotProduct]
  simp [h, sq]

-- While summing squares on s, keep an arbitrary linear tilt on its complement.
-- The next coordinate can then use the full family of one-dimensional bounds.
theorem qt_induct (hG : qtGaussLaw) : qtInductLaw := by
  intro n Ω _ P _ X μ a σ hX ha hM
  let g (i : Fin n) := -Real.log (1 - 2*a i*σ^2)/2 + a i*(μ i)^2/(1 - 2*a i*σ^2)
  have h (s : Finset (Fin n)) (α : Fin n → ℝ) (hz : ∀ j ∈ s, α j = 0) :
      (∫⁻ ω, qtE ((∑ j ∈ s, a j * (X ω j)^2) + α ⬝ᵥ X ω) ∂P) ≤
        qtE ((∑ j ∈ s, g j) + α ⬝ᵥ μ + σ^2 * qtSq α / 2) := by
    induction s using Finset.induction_on generalizing α with
    | empty => simpa only [Finset.sum_empty, zero_add] using hM α
    | @insert i s hi ih =>
      let W (ω : Ω) := (∑ j ∈ s, a j * (X ω j)^2) + α ⬝ᵥ X ω
      let C := (∑ j ∈ s, g j) + α ⬝ᵥ μ + σ^2 * qtSq α / 2
      have hW : Measurable W := by
        unfold W dotProduct
        fun_prop
      have hY : Measurable (fun ω => X ω i) := (measurable_pi_apply i).comp hX
      have hlin (z : ℝ) :
          (∫⁻ ω, qtE (W ω + z * X ω i) ∂P) ≤ qtE (C + z * μ i + σ^2*z^2/2) := by
        have hzero : ∀ j ∈ s, (α + (Pi.single i z : Fin n → ℝ)) j = 0 := by
          intro j hj
          have hji : j ≠ i := fun e => hi (e ▸ hj)
          simp [hji, hz j (Finset.mem_insert_of_mem hj)]
        have hα := hz i (Finset.mem_insert_self i s)
        have hr : (∑ j ∈ s, g j) + (α + Pi.single i z) ⬝ᵥ μ +
            σ^2 * qtSq (α + Pi.single i z) / 2 = C + z * μ i + σ^2*z^2/2 := by
          unfold C
          rw [add_dotProduct, single_dotProduct, qtISq α hα z]
          ring
        have hl (ω : Ω) : (∑ j ∈ s, a j * (X ω j)^2) +
            (α + Pi.single i z) ⬝ᵥ X ω = W ω + z * X ω i := by
          unfold W
          rw [add_dotProduct, single_dotProduct, ← add_assoc]
        have hstep := ih (α + Pi.single i z) hzero
        simp only [hl, hr] at hstep
        exact hstep
      have hf := hG P W (fun ω => X ω i) C (μ i) (a i) σ hW hY (ha i).1 (ha i).2 hlin
      have hl (ω : Ω) : (∑ j ∈ insert i s, a j * (X ω j)^2) + α ⬝ᵥ X ω =
          W ω + a i * (X ω i)^2 := by
        unfold W
        rw [Finset.sum_insert hi, add_assoc, add_comm (a i * (X ω i)^2)]
      have hr : (∑ j ∈ insert i s, g j) + α ⬝ᵥ μ + σ^2 * qtSq α / 2 = C + g i := by
        unfold C
        rw [Finset.sum_insert hi, add_assoc (g i), add_assoc (g i), add_comm (g i)]
      simp only [hl, hr]
      exact hf
  have h0 : qtSq (0 : Fin n → ℝ) = 0 := by simp [qtSq]
  have hu := h Finset.univ 0 (fun _ _ => rfl)
  simp only [zero_dotProduct, h0, mul_zero, zero_div, add_zero] at hu
  exact hu

-- For 0 < r ≤ 1, sinh (log r) ≤ log r bounds the logarithmic remainder.
lemma qtLogScalar {x : ℝ} (hx : 0 ≤ x) (hr : 0 < 1 - 2 * x) :
    -Real.log (1 - 2 * x) / 2 ≤ x + x^2 / (1 - 2 * x) := by
  have hs := Real.sinh_le_self_iff.mpr
    (Real.log_nonpos hr.le (sub_le_self _ (mul_nonneg (by positivity) hx)))
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hr] at hs
  refine (div_le_div_of_nonneg_right (neg_le_neg hs) (by positivity : (0 : ℝ) ≤ 2)).trans_eq ?_
  field_simp
  ring

lemma qtLogTerm {d σ η L : ℝ} (m : ℝ) (hd : 0 ≤ d) (hle : d ≤ L)
    (hη : 0 ≤ η) (hL : 0 < 1 - 2 * η * L * σ^2) :
    -Real.log (1 - 2 * (η * d) * σ^2) / 2 + (η * d) * m^2 / (1 - 2 * (η * d) * σ^2)
      ≤ η * σ^2 * d + (η^2 * σ^4 * d^2 + η * (d * m^2)) / (1 - 2 * η * L * σ^2) := by
  have hb : 1 - 2 * η * L * σ^2 ≤ 1 - 2 * (η * d) * σ^2 := by
    rw [← mul_assoc 2 η d]
    exact sub_le_sub_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
        (sq_nonneg σ)) _
  have hd' := lt_of_lt_of_le hL hb
  rw [mul_assoc 2 (η * d) (σ^2)] at hd' hb ⊢
  refine (add_le_add (qtLogScalar (by positivity) hd') le_rfl).trans ?_
  rw [add_assoc, ← add_div]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ (η * d * σ^2)^2 + (η * d) * m^2) hL hb)).trans_eq ?_
  ring

theorem qt_log : qtLogLaw := by
  intro n d μ σ η L hd hη hL
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => qtLogTerm (μ i) (hd i).1 (hd i).2 hη hL

-- With d = sqrt D and s = sqrt t the coefficient of the noncentral term
-- equals the reciprocal of the MGF denominator at the chosen parameter.
private lemma qtTiltMean {d L s : ℝ} (hd : 0 < d) (hL : 0 ≤ L) (hs : 0 < s) :
    Real.sqrt (1 + 4 * Real.sqrt (L^2 / d^2 * s^2) + 4 * L^2 / d^2 * s^2) =
      (d + 2 * L * s) / d := by
  have hi : Real.sqrt (L^2 / d^2 * s^2) = L / d * s := by
    rw [show L^2 / d^2 * s^2 = (L / d * s)^2 by rw [mul_pow, div_pow],
      Real.sqrt_sq (show 0 ≤ L / d * s by positivity)]
  rw [hi, show 1 + 4 * (L / d * s) + 4 * L^2 / d^2 * s^2 =
      ((d + 2 * L * s) / d)^2 by field_simp; ring,
      Real.sqrt_sq (show 0 ≤ (d + 2 * L * s) / d by positivity)]

private lemma qtTiltCore (T M : ℝ) {d L σ s : ℝ}
    (hd : 0 < d) (hL : 0 ≤ L) (hσ : 0 < σ) (hs : 0 < s) :
    ∃ η : ℝ, 0 < η ∧ 0 < 1 - 2 * η * L * σ^2 ∧
      η * σ^2 * T + (η^2 * σ^4 * d^2 + η * M) / (1 - 2 * η * L * σ^2) -
        η * qtThreshold T (d^2) L M σ (s^2) = -(s^2) := by
  let w := d + 2 * L * s
  have hw : 0 < w := by unfold w; positivity
  let η := s / (σ^2 * w)
  have hy : 1 - 2 * η * L * σ^2 = d / w := by
    unfold η
    field_simp
    unfold w
    ring
  refine ⟨η, div_pos hs (mul_pos (sq_pos_of_pos hσ) hw), ?_, ?_⟩
  · rw [hy]
    exact div_pos hd hw
  · rw [hy, qtThreshold, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le,
      Real.sqrt_sq hs.le, qtTiltMean hd hL hs]
    unfold η
    field_simp
    unfold w
    ring

theorem qt_tilt : qtTiltLaw := by
  intro T D L M σ t hD hL hσ ht
  have h := qtTiltCore T M (Real.sqrt_pos.mpr hD) hL hσ (Real.sqrt_pos.mpr ht)
  rw [Real.sq_sqrt hD.le, Real.sq_sqrt ht.le] at h
  exact h

open MeasureTheory
open scoped ENNReal

private lemma qt_exp_pair {x : ℝ} (hx : x ≠ 0) :
    1 + 1 < qtE x + qtE (-x) := by
  have h : (1 : ℝ) + 1 < Real.exp x + Real.exp (-x) := by
    linarith [Real.add_one_lt_exp hx, Real.add_one_le_exp (-x)]
  have h' := (ENNReal.ofReal_lt_ofReal_iff
    (add_pos (Real.exp_pos x) (Real.exp_pos (-x)))).mpr h
  rw [ENNReal.ofReal_add zero_le_one zero_le_one, ENNReal.ofReal_one,
    ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le] at h'
  exact h'

theorem qt_zero : qtZeroLaw := by
  intro n Ω _ P _ X μ hX h
  have hcoord (i : Fin n) : ∀ᵐ ω ∂P, X ω i = μ i := by
    let Y (ω : Ω) := X ω i - μ i
    have hY : Measurable Y := (hX.eval (a := i)).sub measurable_const
    have hp : (∫⁻ ω, qtE (Y ω) ∂P) ≤ 1 := by
      simpa [qtE, Y] using h (Pi.single i 1)
    have hn : (∫⁻ ω, qtE (-Y ω) ∂P) ≤ 1 := by
      have hn' := h (-(Pi.single i 1))
      simp only [neg_dotProduct, single_one_dotProduct] at hn'
      simpa [qtE, Y] using hn'
    have hm : Measurable (fun ω => qtE (Y ω)) := hY.exp.ennreal_ofReal
    have he : (fun _ : Ω => (1 : ℝ≥0∞) + 1) =ᵐ[P]
        fun ω => qtE (Y ω) + qtE (-Y ω) := by
      apply ae_eq_of_ae_le_of_lintegral_le
      · refine ae_of_all _ fun ω => ?_
        by_cases hz : Y ω = 0
        · simp [hz, qtE]
        · exact (qt_exp_pair hz).le
      · simp
      · exact (hm.add hY.neg.exp.ennreal_ofReal).aemeasurable
      · rw [lintegral_add_left hm, lintegral_const, measure_univ, mul_one]
        exact add_le_add hp hn
    filter_upwards [he] with ω hω
    by_contra hne
    exact (qt_exp_pair (show Y ω ≠ 0 from sub_ne_zero.mpr hne)).ne hω
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  exact funext hω

open MeasureTheory Matrix
open scoped ENNReal

private lemma qtMeasMul {m n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {X : Ω → Fin n → ℝ} (hX : Measurable X) (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (fun ω => A *ᵥ X ω) := by
  apply Measurable.of_eval
  intro i
  simp only [mulVec, dotProduct]
  fun_prop

private lemma qtRotate {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Fin n → ℝ} {μ : Fin n → ℝ} {σ : ℝ}
    (h : ∀ α : Fin n → ℝ, (∫⁻ ω, qtE (α ⬝ᵥ (X ω - μ)) ∂P) ≤ qtE (σ^2 * qtSq α / 2))
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : ∀ a, qtSq (Uᵀ *ᵥ a) = qtSq a) (α : Fin n → ℝ) :
    (∫⁻ ω, qtE (α ⬝ᵥ (U *ᵥ X ω)) ∂P) ≤ qtE (α ⬝ᵥ (U *ᵥ μ) + σ^2 * qtSq α / 2) := by
  have h' := h (Uᵀ *ᵥ α)
  rw [hU] at h'
  have he (x : Fin n → ℝ) :
      qtE (α ⬝ᵥ (U *ᵥ x)) = qtE (α ⬝ᵥ (U *ᵥ μ)) * qtE ((Uᵀ *ᵥ α) ⬝ᵥ (x - μ)) := by
    rw [dotProduct_sub, mulVec_transpose, ← dotProduct_mulVec, ← dotProduct_mulVec]
    unfold qtE
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_comm, sub_add_cancel]
  calc
    _ = qtE (α ⬝ᵥ (U *ᵥ μ)) * (∫⁻ ω, qtE ((Uᵀ *ᵥ α) ⬝ᵥ (X ω - μ)) ∂P) := by
      rw [← lintegral_const_mul' _ _ (show qtE (α ⬝ᵥ (U *ᵥ μ)) ≠ ⊤ from ENNReal.ofReal_ne_top)]
      exact lintegral_congr fun ω => he (X ω)
    _ ≤ qtE (α ⬝ᵥ (U *ᵥ μ)) * qtE (σ^2 * qtSq α / 2) := mul_le_mul_right h' _
    _ = _ := by
      unfold qtE
      rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private lemma qtMgf (hI : qtInductLaw) (hL : qtLogLaw) {n : ℕ}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → Fin n → ℝ) (ν d : Fin n → ℝ) (σ η L : ℝ) (hY : Measurable Y)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ L) (hη : 0 ≤ η) (ht : 0 < 1-2*η*L*σ^2)
    (h : ∀ α : Fin n → ℝ, (∫⁻ ω, qtE (α ⬝ᵥ Y ω) ∂P) ≤ qtE (α ⬝ᵥ ν + σ^2 * qtSq α / 2)) :
    (∫⁻ ω, qtE (η * ∑ i, d i*(Y ω i)^2) ∂P) ≤
    qtE (η*σ^2*(∑ i,d i) + (η^2*σ^4*(∑ i, (d i)^2) + η*(∑ i,d i*(ν i)^2))/(1-2*η*L*σ^2)) := by
  have ha (i : Fin n) : 0 ≤ η*d i ∧ 0 < 1-2*(η*d i)*σ^2 := by
    refine ⟨mul_nonneg hη (hd i).1, ht.trans_le ?_⟩
    rw [← mul_assoc 2 η (d i)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd i).2 (by positivity)) (sq_nonneg σ)) _
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hL d ν σ η L hd hη ht)))
  have hi := hI P Y ν (fun i => η*d i) σ hY ha h
  refine (le_of_eq ?_).trans hi
  apply lintegral_congr
  intro ω
  rw [Finset.mul_sum]
  exact congrArg qtE (Finset.sum_congr rfl (fun i _ => (mul_assoc η (d i) _).symm))

private lemma qtTailSide {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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


private lemma qtNull {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (Q : Ω → ℝ) {r t : ℝ} (h : ∀ᵐ ω ∂P, Q ω ≤ r) :
    P.real {ω | Q ω > r} ≤ Real.exp (-t) := by
  refine le_trans ?_ (Real.exp_pos _).le
  refine le_of_eq ((measureReal_congr (t := ∅) ?_).trans measureReal_empty)
  filter_upwards [h] with ω hω
  exact iff_false_intro (not_lt.mpr hω)

private lemma qtZeroThreshold (T D L M t : ℝ) (hM : 0 ≤ M) (ht : 0 < t) (hD : 0 ≤ D) :
    M ≤ qtThreshold T D L M 0 t := by
  have hinner : 1 ≤ 1 + 4 * Real.sqrt (L^2 / D * t) + 4 * L^2 / D * t :=
    calc
      (1 : ℝ) ≤ 1 + 4 * Real.sqrt (L^2 / D * t) := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  simp only [qtThreshold, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add]
  exact le_mul_of_one_le_right hM (by simpa using Real.sqrt_le_sqrt hinner)

private lemma qtApplyTail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Q : Ω → ℝ) (η u r t : ℝ) (hQ : Measurable Q) (hη : 0 < η) (he : u - η*r = -t)
    (hg : (∫⁻ ω, qtE (η * Q ω) ∂P) ≤ qtE u) :
    P.real {ω | Q ω > r} ≤ Real.exp (-t) := by
  have hm : Measurable (fun ω => η * Q ω) := measurable_const.mul hQ
  rw [← he]
  exact qtTailSide (μ := P) (u := u) hm hg (η*r) {ω | Q ω > r}
    (fun _ hω => mul_le_mul_of_nonneg_left (le_of_lt hω) hη.le)

private lemma qtDiagonal (hI : qtInductLaw) (hL : qtLogLaw) (hT : qtTiltLaw)
    {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → Fin n → ℝ) (ν d : Fin n → ℝ) (σ L t : ℝ) (hY : Measurable Y)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ L) (hσ : 0 < σ) (hop : 0 ≤ L) (ht : 0 < t)
    (h : ∀ α : Fin n → ℝ, (∫⁻ ω, qtE (α ⬝ᵥ Y ω) ∂P) ≤ qtE (α ⬝ᵥ ν + σ^2 * qtSq α / 2)) :
    P.real {ω | (∑ i, d i*(Y ω i)^2) > qtThreshold (∑ i, d i) (∑ i, (d i)^2)
      L (∑ i, d i*(ν i)^2) σ t} ≤ Real.exp (-t) := by
  by_cases hz : ∀ i, d i = 0
  · refine qtNull (fun ω => ∑ i, d i*(Y ω i)^2) (ae_of_all _ fun ω => ?_)
    simp only [qtThreshold, hz, zero_pow (by decide : 2 ≠ 0), zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, Real.sqrt_zero]
    positivity
  obtain ⟨i, hi⟩ := not_forall.mp hz
  have hpD : 0 < ∑ j, (d j)^2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  obtain ⟨η, hη, hb, he⟩ := hT (∑ j, d j) _ L (∑ j, d j*(ν j)^2) σ t hpD hop hσ ht
  have hg := qtMgf hI hL P Y ν d σ η L hY hd hη.le hb h
  have hm : Measurable (fun ω => ∑ j, d j*(Y ω j)^2) := by fun_prop
  exact qtApplyTail P _ η _ _ t hm hη he hg

private lemma qtSigmaZero (hZ : qtZeroLaw)
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (T D L t : ℝ)
    (hX : Measurable X) (hD : 0 ≤ D) (ht : 0 < t)
    (h : ∀ α : Fin n → ℝ, (∫⁻ ω, qtE (α ⬝ᵥ (X ω - μ)) ∂P) ≤ qtE (0^2 * qtSq α / 2)) :
    P.real {ω | qtSq (A *ᵥ X ω) > qtThreshold T D L (qtSq (A *ᵥ μ)) 0 t} ≤ Real.exp (-t) := by
  refine qtNull (fun ω => qtSq (A *ᵥ X ω)) ?_
  filter_upwards [hZ P X μ hX h] with ω hω
  rw [hω]
  have hM : 0 ≤ qtSq (A *ᵥ μ) := Finset.sum_nonneg (fun i _ => sq_nonneg ((A *ᵥ μ) i))
  exact qtZeroThreshold T D L _ t hM ht hD

private lemma qtMakeMatrix (hI : qtInductLaw) (hL : qtLogLaw) (hT : qtTiltLaw)
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin n → ℝ) (μ d : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (σ L t : ℝ) (hX : Measurable X) (hσ : 0 < σ) (ht : 0 < t) (hop : 0 ≤ L)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ L)
    (hQ : ∀ x, qtSq (A *ᵥ x) = ∑ i, d i * ((U *ᵥ x) i)^2)
    (hU : ∀ a, qtSq (Uᵀ *ᵥ a) = qtSq a)
    (h : ∀ α : Fin n → ℝ, (∫⁻ ω, qtE (α ⬝ᵥ (X ω - μ)) ∂P) ≤ qtE (σ^2 * qtSq α / 2)) :
    P.real {ω | qtSq (A *ᵥ X ω) > qtThreshold (∑ i, d i) (∑ i, (d i)^2)
      L (qtSq (A *ᵥ μ)) σ t} ≤ Real.exp (-t) := by
  have hy := qtMeasMul hX U
  have hr := qtRotate (U := U) (P := P) (X := X) (μ := μ) (σ := σ) h hU
  have hh := qtDiagonal hI hL hT P (fun ω => U *ᵥ X ω) (U *ᵥ μ) d σ L t hy hd hσ hop ht hr
  refine le_trans (le_of_eq (congrArg P.real ?_)) hh
  ext ω
  simp only [Set.mem_ofPred_eq, hQ]

private lemma qtOpNonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ qtOp B := by
  unfold qtOp
  exact norm_nonneg _

theorem qtAll (hS : qtSpectralLaw) (hI : qtInductLaw) (hL : qtLogLaw)
    (hT : qtTiltLaw) (hZ : qtZeroLaw) : claim_1 := by
  intro m n A Ω _ P _ X μ σ hX hσ h t ht
  dsimp only
  obtain ⟨U, d, hd, hQ, hU, htr, htr2⟩ := hS A
  rw [htr, htr2]
  rcases hσ.eq_or_lt with hz | hp
  · subst σ
    exact qtSigmaZero hZ A P X μ (∑ i, d i) (∑ i, (d i)^2) (qtOp (Aᵀ * A)) t hX
      (Finset.sum_nonneg (fun i _ => sq_nonneg (d i))) ht h
  exact qtMakeMatrix hI hL hT A P X μ d U σ (qtOp (Aᵀ * A)) t hX hp ht
    (qtOpNonneg _) hd hQ hU h

theorem prove_claim_1 : claim_1 :=
  qtAll qt_spectral (qt_induct qt_gauss) qt_log qt_tilt qt_zero

end Audit.A11417

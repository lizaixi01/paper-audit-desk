import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234

open MeasureTheory Real Filter Topology GaussianFourier
open scoped RealInnerProductSpace BigOperators ComplexConjugate

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d p q n : ℕ}

noncomputable def dalpha (d : ℕ) (a : ℝ) :=
  2 * π ^ ((d:ℝ)/2) * Gamma (1-a/2) /
    (a * (2:ℝ)^a * Gamma (((d:ℝ)+a)/2))

noncomputable def cd (d : ℕ) := π ^ ((1+(d:ℝ))/2) / Gamma ((1+(d:ℝ))/2)

noncomputable def shell (d : ℕ) (e : ℝ) : Set (Vec d) := {z | e ≤ ‖z‖ ∧ ‖z‖ ≤ 1/e}

noncomputable def diffCos (x t : Vec d) := 1 - cos ⟪x,t⟫
noncomputable def sing (a : ℝ) (x t : Vec d) := diffCos x t / ‖t‖ ^ ((d:ℝ)+a)

def claim_1 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ a : ℝ, 0 < a → a < 2 → ∀ x : Vec d,
    Tendsto (fun e : ℝ => ∫ t in shell d e, sing a x t)
      (𝓝[>] 0) (𝓝 (dalpha d a * ‖x‖ ^ a))

def claim_17 : Prop := ∀ d : ℕ, 0 < d → dalpha d 1 = cd d

theorem prove_claim_17 : claim_17 := by
  intro d hd
  unfold cd dalpha
  rw [show (1:ℝ)-1/2=1/2 by norm_num, Real.Gamma_one_half_eq, Real.rpow_one,
    Real.sqrt_eq_rpow, add_comm (1:ℝ), add_div, Real.rpow_add pi_pos]
  ring

theorem posD {a : ℝ} (ha : 0 < a) (hb : a < 2) (d : ℕ) :
    0 < dalpha d a := by
  have h1 := Real.Gamma_pos_of_pos (show (0:ℝ) < 1-a/2 by linarith)
  have h2 := Real.Gamma_pos_of_pos (show (0:ℝ) < ((d:ℝ)+a)/2 by positivity)
  unfold dalpha
  positivity

theorem posC (d : ℕ) : 0 < cd d := by
  have h := Real.Gamma_pos_of_pos (show (0:ℝ) < (1+(d:ℝ))/2 by positivity)
  unfold cd
  positivity

theorem intIf {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hn : (∫ x, f x ∂μ) ≠ 0) : Integrable f μ := by
  by_contra h
  exact hn (integral_undef h)

theorem laplace {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    (∫ u in Set.Ioi (0:ℝ), u ^ (s-1) * exp (-b*u)) = b ^ (-s) * Gamma s := by
  simpa only [Real.rpow_one, div_one, one_div, inv_one, mul_one, sub_add_cancel] using
    (integral_rpow_mul_exp_neg_mul_rpow (p := (1:ℝ)) one_pos (q := s-1) (by linarith) hb)

theorem halfPow {a z : ℝ} (ha : 0 < a) (hb : a < 1) (hz : 0 < z) :
    (∫ t in Set.Ioi (0:ℝ), t ^ (-a-1) * (1 - exp (-z*t))) =
      z ^ a / a * Gamma (1-a) := by
  let f (s t : ℝ) := t ^ (-a) * exp (-s*t)
  have elem {s : ℝ} (hs : 0 < s) :
      (∫ t in Set.Ioi (0:ℝ), f s t) = s^(a-1) * Gamma (1-a) := by
    simpa only [show (1:ℝ)-a-1 = -a by ring, show -(1-a) = a-1 by ring]
      using laplace (s := 1-a) (by linarith) hs
  have powint : (∫ s in Set.Ioc (0:ℝ) z, s^(a-1) * Gamma (1-a)) =
      z ^ a / a * Gamma (1-a) := by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hz.le, integral_rpow (.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]
  have prod : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc 0 z)).prod (volume.restrict (Set.Ioi 0))) := by
    apply (integrable_prod_iff (by unfold Function.uncurry f; fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hg := Gamma_pos_of_pos (show 0 < 1-a by linarith)
      have hs' : 0 < s := hs.1
      apply intIf
      simp only [Function.uncurry, elem hs']
      positivity
    · have hg := Gamma_pos_of_pos (show 0 < 1-a by linarith)
      apply (intIf (f := fun s : ℝ => s^(a-1) * Gamma (1-a))
        (μ := volume.restrict (Set.Ioc 0 z)) (by rw [powint]; positivity)).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [← elem hs.1]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change 0 < t at ht
      simp only [Function.uncurry, Real.norm_eq_abs, f]
      rw [abs_of_pos (by positivity)]
  rw [← powint]
  have eq : (∫ s in Set.Ioc 0 z, s^(a-1) * Gamma (1-a)) =
      ∫ s in Set.Ioc 0 z, ∫ t in Set.Ioi 0, f s t :=
    setIntegral_congr_fun measurableSet_Ioc (fun _ hs => (elem hs.1).symm)
  rw [eq, integral_integral_swap prod]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  dsimp only [f]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hz.le]
  simp_rw [show ∀ s : ℝ, -s*t = s*(-t) by intro; ring]
  rw [intervalIntegral.integral_comp_mul_right exp (neg_ne_zero.mpr ht.ne'),
    integral_exp, smul_eq_mul, zero_mul, Real.exp_zero,
    Real.rpow_sub_one ht.ne']
  ring

theorem invLap {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    (∫ u in Set.Ioi (0:ℝ), u ^ (-s-1) * exp (-u⁻¹*b)) =
    b ^ (-s) * Gamma s := by
  rw [← laplace hs hb, ← integral_comp_rpow_Ioi (fun u => u ^ (s-1) * exp (-b*u))
    (show (-1:ℝ) ≠ 0 by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change 0 < u at hu
  dsimp only
  rw [abs_neg, abs_one, one_mul, smul_eq_mul, ← mul_assoc,
    ← Real.rpow_mul hu.le, ← Real.rpow_add hu, Real.rpow_neg_one]
  rw [show (-1:ℝ)-1 + -1*(s-1) = -s-1 by ring, neg_mul, neg_mul, mul_comm b]

theorem integralCos {b : ℝ} (hb : 0 < b) (x : Vec d) :
    (∫ t : Vec d, exp (-b * ‖t‖ ^ 2) * diffCos x t) =
      (π / b) ^ ((d:ℝ)/2) * (1 - exp (-(‖x‖^2) / (4*b))) := by
  let f (t : Vec d) := Complex.exp (-(b:ℂ) * (‖t‖:ℂ) ^ 2 + Complex.I * (⟪x,t⟫:ℂ))
  have hi : Integrable f :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (show 0 < (b:ℂ).re from hb) Complex.I x
  have hz : (∫ t, f t) = (↑((π/b)^((d:ℝ)/2) * exp (-(‖x‖^2)/(4*b))) : ℂ) := by
    unfold f
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (show 0 < (b:ℂ).re from hb),
      Complex.I_sq, Complex.ofReal_mul, Complex.ofReal_cpow (show 0 ≤ π/b by positivity), Complex.ofReal_exp]
    simp [Vec]
  have hm : Integrable (fun t : Vec d => exp (-b * ‖t‖^2)) := by
    apply intIf
    rw [integral_rexp_neg_mul_sq_norm hb]
    positivity
  have he : ∀ t : Vec d,
      exp (-b * ‖t‖^2) * diffCos x t = exp (-b * ‖t‖^2) - RCLike.re (f t) := by
    intro t
    rw [show RCLike.re (f t) = (f t).re by rfl]
    simp [f, diffCos, Complex.exp_re, ← Complex.ofReal_pow, mul_sub]
  simp_rw [he]
  rw [integral_sub hm hi.re, integral_rexp_neg_mul_sq_norm hb, integral_re hi, hz]
  have hr : ∀ y : ℝ, RCLike.re (y:ℂ) = y := fun _ => rfl
  rw [hr]
  simp [Vec, mul_sub]

noncomputable def heat (a : ℝ) (x : Vec d) (b : ℝ) (t : Vec d) :=
  b ^ (-(((d:ℝ)+a)/2)-1) * (exp (-b⁻¹ * ‖t‖^2) * diffCos x t)

theorem heatOne {a : ℝ} (ha : 0 < a) (x t : Vec d) :
    (∫ b in Set.Ioi (0:ℝ), heat a x b t) = Gamma (((d:ℝ)+a)/2) * sing a x t := by
  by_cases ht : t = 0
  · simp [ht, sing, heat, diffCos]
  have hn := norm_pos_iff.mpr ht
  unfold heat sing
  simp_rw [← mul_assoc]
  rw [integral_mul_const, invLap (by positivity) (by positivity),
    Real.rpow_neg (by positivity), ← Real.rpow_natCast_mul hn.le 2]
  rw [show (↑(2:ℕ):ℝ) * ((d+a)/2) = d + a by push_cast; ring]
  ring

theorem heatTwo (a : ℝ) (x : Vec d) {b : ℝ} (hb : 0 < b) :
    (∫ t, heat a x b t) =
      π ^ ((d:ℝ)/2) * (b ^ (-(a/2)-1) * (1 - exp (-(‖x‖^2/4)*b))) := by
  unfold heat
  rw [integral_const_mul, integralCos (inv_pos.mpr hb), div_inv_eq_mul,
    Real.mul_rpow pi_pos.le hb.le, show -(‖x‖ ^ 2) / (4 * b⁻¹) = -(‖x‖ ^ 2 /4)*b by
      field_simp]
  rw [← mul_assoc, mul_left_comm (b ^ _) (π ^ _), ← Real.rpow_add hb,
    show -(((d:ℝ)+a)/2)-1 + (d:ℝ)/2 = -(a/2)-1 by ring, mul_assoc]

theorem heatMass {a : ℝ} (ha : 0 < a) (hb : a < 2) {x : Vec d} (hx : x ≠ 0) :
    (∫ b in Set.Ioi (0:ℝ), ∫ t, heat a x b t) =
      Gamma (((d:ℝ)+a)/2) * (dalpha d a * ‖x‖^a) := by
  have hn := norm_pos_iff.mpr hx
  trans ∫ b in Set.Ioi (0:ℝ), π ^ ((d:ℝ)/2) *
      (b ^ (-(a/2)-1) * (1 - exp (-(‖x‖^2/4)*b)))
  · exact setIntegral_congr_fun measurableSet_Ioi (fun b h => heatTwo a x h)
  rw [integral_const_mul, halfPow (by positivity) (by linarith) (by positivity),
    Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hn.le 2,
    show (4:ℝ) = 2^2 by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) 2,
    show (↑(2:ℕ):ℝ) * (a/2) = a by push_cast; ring]
  unfold dalpha
  have hp := Gamma_pos_of_pos (show 0 < ((d:ℝ)+a)/2 by positivity)
  field_simp

theorem simpSing {a : ℝ} (ha : 0 < a) (hb : a < 2) (x : Vec d) :
    Integrable (sing a x) ∧ (∫ t, sing a x t) = dalpha d a * ‖x‖^a := by
  by_cases hx : x = 0
  · rw [hx, show sing a (0:Vec d) = (fun _ => 0) by funext; simp [sing,diffCos]]
    simp [Real.zero_rpow ha.ne']
  have hn := norm_pos_iff.mpr hx
  have hp := Gamma_pos_of_pos (show 0 < ((d:ℝ)+a)/2 by positivity)
  have hc := posD ha hb d
  have pr : Integrable (Function.uncurry (heat a x))
      ((volume.restrict (Set.Ioi (0:ℝ))).prod volume) := by
    apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable; unfold Function.uncurry heat diffCos; fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with b h
      change 0 < b at h
      apply intIf
      change (∫ t, heat a x b t) ≠ 0
      rw [heatTwo a x h]
      have hs : 0 < 1 - exp (-(‖x‖^2/4)*b) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) h))
      positivity
    · have hint : Integrable (fun b => ∫ t, heat a x b t)
          (volume.restrict (Set.Ioi (0:ℝ))) := intIf (by rw [heatMass ha hb hx]; positivity)
      apply hint.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with b h
      change 0 < b at h
      apply integral_congr_ae
      filter_upwards with t
      change heat a x b t = ‖heat a x b t‖
      have hz : 0 ≤ diffCos x t := sub_nonneg.mpr (cos_le_one _)
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold heat; positivity)]
  have hh := (integral_integral_swap pr).symm.trans (heatMass ha hb hx)
  simp_rw [heatOne ha, integral_const_mul] at hh
  have v := mul_left_cancel₀ hp.ne' hh
  exact ⟨intIf (by rw [v]; positivity), v⟩

theorem shell_meas (e : ℝ) : MeasurableSet (shell d e) :=
  (measurableSet_le measurable_const measurable_norm).inter
   (measurableSet_le measurable_norm measurable_const)

theorem pvFull {f : Vec d → ℝ} (hf : Integrable f) (hz : f 0 = 0) :
    Tendsto (fun e : ℝ => ∫ t in shell d e, f t) (𝓝[>] 0) (𝓝 (∫ t, f t)) := by
  simp_rw [← integral_indicator (shell_meas _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
    (.of_forall (fun e => (hf.indicator (shell_meas e)).aestronglyMeasurable)) ?_ hf.norm ?_
  · exact .of_forall (fun e => .of_forall (fun t => norm_indicator_le_norm_self _ _))
  · filter_upwards with t
    apply tendsto_const_nhds.congr'
    by_cases ht : t = 0
    · filter_upwards with e
      simp [ht, hz, Set.indicator]
    filter_upwards [(eventually_lt_nhds (norm_pos_iff.mpr ht)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0)),
      tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop ‖t‖)] with e h₁ h₂
    exact (Set.indicator_of_mem (show t ∈ shell d e from ⟨h₁.le, by simpa [one_div] using h₂⟩) f).symm

theorem prove_claim_1 : claim_1 := by
  intro d hd a ha hb x
  obtain ⟨hi,eq⟩ := simpSing ha hb x
  rw [← eq]
  exact pvFull hi (by simp [sing, diffCos])

noncomputable def ph (x t : Vec d) :=
  Complex.exp (Complex.I * (⟪x,t⟫:ℂ))

noncomputable def invK (t : Vec d) := 1 / ‖t‖ ^ ((d:ℝ)+1)
noncomputable def kernel (x t : Vec d) := (1 - ph x t)*(invK t:ℂ)

theorem kcompact (d : ℕ) (e : ℝ) : IsCompact (shell d e) := by
  have h : shell d e = {t : Vec d | e ≤ ‖t‖} ∩ Metric.closedBall 0 (1/e) := by
    ext; simp [shell, Metric.mem_closedBall]
  rw [h]
  exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)

theorem invKC {e : ℝ} (he : 0 < e) :
    ContinuousOn (@invK d) (shell d e) := by
  unfold invK
  refine continuousOn_const.div (continuous_norm.continuousOn.rpow_const ?_) ?_
  · exact fun t h => .inl (he.trans_le h.1).ne'
  exact fun t h => (Real.rpow_pos_of_pos (he.trans_le h.1) _).ne'

theorem ss_nn (a : ℝ) (x t : Vec d) : 0 ≤ sing a x t :=
  div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)

theorem inv_nn (t : Vec d) : 0 ≤ invK t := by unfold invK; positivity

theorem simpKernel (x t : Vec d) :
    kernel x t = (sing 1 x t:ℂ) - (sin ⟪x,t⟫ * invK t : ℝ) * Complex.I := by
  unfold kernel sing ph diffCos invK
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  push_cast
  ring

theorem kernelIntegral (x : Vec d) {e : ℝ} (he : 0 < e) :
    (∫ t in shell d e, kernel x t) = (↑(∫ t in shell d e, sing 1 x t) : ℂ) := by
  let g := fun t : Vec d => sin ⟪x,t⟫ * invK t
  have hi : ContinuousOn g (shell d e) :=
    (show Continuous (fun t => sin ⟪x,t⟫) by fun_prop).continuousOn.mul (invKC he)
  have ho : (∫ t in shell d e, g t) = 0 := by
    rw [← integral_indicator (shell_meas _)]
    have ht := integral_neg_eq_self ((shell d e).indicator g) volume
    have eq : ∀ t : Vec d, (shell d e).indicator g (-t) = - (shell d e).indicator g t := by
      intro t
      by_cases h : t ∈ shell d e
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show -t ∈ shell d e by simpa [shell] using h)]
        simp [g, invK]
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (show -t ∉ shell d e by simpa [shell] using h), neg_zero]
    simp_rw [eq, integral_neg] at ht
    linarith
  have hh : IntegrableOn g (shell d e) := hi.integrableOn_compact (kcompact _ _)
  have hu : Integrable (fun t => (g t:ℂ)*Complex.I) (volume.restrict (shell d e)) :=
    hh.ofReal.mul_const Complex.I
  have hj := (simpSing (by norm_num : 0 < (1:ℝ)) (by norm_num) x).1
  simp_rw [simpKernel]
  change (∫ t in shell d e, (sing 1 x t:ℂ) - (g t:ℂ)*Complex.I) = _
  have ht : Integrable (fun t => (sing 1 x t:ℂ)) (volume.restrict (shell d e)) :=
    (hj.integrableOn (s := shell d e)).ofReal
  rw [integral_sub ht hu, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, ho, Complex.ofReal_zero, zero_mul, sub_zero]

noncomputable def onePV (x : Vec d) (e : ℝ) := ∫ t in shell d e, kernel x t

theorem pvExp (hd : 0 < d) (x : Vec d) :
    Tendsto (onePV x) (𝓝[>] 0) (𝓝 ((cd d * ‖x‖ : ℝ):ℂ)) := by
  have h := prove_claim_1 d hd 1 (by norm_num) (by norm_num) x
  rw [Real.rpow_one, prove_claim_17 d hd] at h
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (kernelIntegral x he).symm

def claim_21 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ X : Vec p, ∀ Y : Vec q,
    Tendsto (onePV X) (𝓝[>] 0) (𝓝 ((cd p * ‖X‖ : ℝ):ℂ)) ∧
    Tendsto (onePV Y) (𝓝[>] 0) (𝓝 ((cd q * ‖Y‖ : ℝ):ℂ))

theorem prove_claim_21 : claim_21 := by
  intro p q hp hq X Y
  exact ⟨pvExp hp X, pvExp hq Y⟩

abbrev Tab (n : ℕ) := Fin n → Fin n → ℝ

noncomputable def avg (f : Fin n → ℝ) := (∑ i, f i) / (n:ℝ)
noncomputable def mean2 (a : Tab n) := avg fun i => avg (a i)
noncomputable def dc (a : Tab n) : Tab n :=
  fun i j => a i j - avg (a i) - avg (fun k => a k j) + mean2 a
noncomputable def rawProd (a b : Tab n) :=
  mean2 fun i j => a i j * b i j
noncomputable def emp (a b : Tab n) := rawProd (dc a) (dc b)
noncomputable def scaled (a b : Tab n) :=
  if emp a a * emp b b > 0 then emp a b / √(emp a a * emp b b) else 0
noncomputable def sampleR (a b : Tab n) := √(scaled a b)
noncomputable def distTab {E : Type} [MetricSpace E] (X : Fin n → E) : Tab n :=
  fun i j => dist (X i) (X j)
noncomputable def alphaTab {E : Type} [MetricSpace E] (a : ℝ) (X : Fin n → E) : Tab n :=
  fun i j => dist (X i) (X j) ^ a
noncomputable def firstS (a b : Tab n) := rawProd a b
noncomputable def secondS (a b : Tab n) := mean2 a * mean2 b
noncomputable def thirdS (a b : Tab n) :=
  (∑ i, ∑ j, ∑ k, a i j * b i k) / (n:ℝ)^3

theorem avg_add (f g : Fin n → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]
theorem avg_sub (f g : Fin n → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]
theorem avg_left (b : ℝ) (f : Fin n → ℝ) :
    avg (fun i => b * f i) = b * avg f := by
  rw [avg, ← Finset.mul_sum, avg, mul_div_assoc]
theorem avg_right (f : Fin n → ℝ) (b : ℝ) :
    avg (fun i => f i * b) = avg f * b := by
  rw [avg, ← Finset.sum_mul, avg, div_mul_eq_mul_div]
theorem avg_const (hn : 0 < n) (b : ℝ) : avg (fun _ : Fin n => b) = b := by
  simp [avg]
  field_simp
theorem avg_swap (a : Tab n) :
    avg (fun i => avg (a i)) = avg (fun j => avg fun i => a i j) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem dc_row (hn : 0 < n) (a : Tab n) (i : Fin n) :
    avg (dc a i) = 0 := by
  unfold dc mean2
  rw [avg_add, avg_sub, avg_sub, avg_const hn, avg_const hn, ← avg_swap]
  ring

theorem dc_col (hn : 0 < n) (a : Tab n) (j : Fin n) :
    avg (fun i => dc a i j) = 0 := by
  unfold dc mean2
  rw [avg_add, avg_sub, avg_sub, avg_const hn, avg_const hn]
  ring

theorem emp_reduce (hn : 0 < n) (a b : Tab n) :
    emp a b = rawProd a (dc b) := by
  let c := dc b
  unfold emp rawProd mean2
  change avg (fun i => avg (fun j => dc a i j * c i j)) =
    avg (fun i => avg (fun j => a i j * c i j))
  have h : ∀ i, avg (fun j => dc a i j * c i j) =
      avg (fun j => a i j * c i j) - avg (fun j => avg (fun k => a k j) * c i j) := by
    intro i
    simp only [dc, add_mul, sub_mul, avg_add, avg_sub, avg_left]
    simp only [show avg (fun j => c i j) = 0 from dc_row hn b i]
    ring
  simp_rw [h]
  rw [avg_sub, avg_swap (fun i j => avg (fun k => a k j) * c i j)]
  simp only [avg_left, show ∀ j, avg (fun i => c i j) = 0 from dc_col hn b, mul_zero]
  simp [avg]

theorem third_eq (a b : Tab n) :
    thirdS a b = avg (fun i => avg (a i) * avg (b i)) := by
  simp only [thirdS, avg, ← Finset.mul_sum, ← Finset.sum_mul, div_mul_div_comm,
    ← Finset.sum_div, div_div, pow_succ, pow_one, pow_zero, one_mul]

def claim_23 : Prop :=
  ∀ (p q n : ℕ), 0 < p → 0 < q → 0 < n →
    ∀ X : Fin n → Vec p, ∀ Y : Fin n → Vec q,
    let a := distTab X
    let b := distTab Y
    emp a b = firstS a b + secondS a b - 2 * thirdS a b

theorem emp_eq (hn : 0 < n) (a b : Tab n)
    (ha : ∀ i j, a i j = a j i) (hb : ∀ i j, b i j = b j i) :
    emp a b = firstS a b + secondS a b - 2 * thirdS a b := by
  rw [emp_reduce hn, third_eq]
  have cols : avg (fun i => avg (fun j => a i j * avg (fun k => b k j))) =
      avg (fun i => avg (a i) * avg (b i)) := by
    rw [avg_swap (fun i j => a i j * avg (fun k => b k j))]
    congr 1
    funext j
    rw [avg_right]
    rw [show (fun i => a i j) = a j from funext (fun i => ha i j),
      show (fun i => b i j) = b j from funext (fun i => hb i j)]
  unfold firstS secondS rawProd mean2
  simp only [dc, mul_add, mul_sub, avg_add, avg_sub, avg_right, cols, mean2]
  ring

theorem prove_claim_23 : claim_23 := by
  intro p q n hp hq hn X Y
  exact emp_eq hn _ _ (fun _ _ => dist_comm _ _) (fun _ _ => dist_comm _ _)

theorem emp_sq (a : Tab n) :
    emp a a = (∑ i, ∑ j, dc a i j ^ 2) / (n:ℝ)^2 := by
  simp [emp, rawProd, mean2, avg, ← Finset.sum_div, div_div, sq]

theorem emp_nn (a : Tab n) : 0 ≤ emp a a := by
  rw [emp_sq]
  positivity

theorem zero_dc (hn : 0 < n) (a : Tab n) : emp a a = 0 ↔ ∀ i j, dc a i j = 0 := by
  rw [emp_sq, div_eq_zero_iff]
  have hp : (n:ℝ)^2 ≠ 0 := by positivity
  simp only [hp, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro i
  rw [Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)]
  simp

def claim_20 : Prop :=
  ∀ p n : ℕ, 0 < p → 0 < n → ∀ X : Fin n → Vec p,
    √(emp (distTab X) (distTab X)) = 0 ↔ ∀ i j, X i = X j

theorem prove_claim_20 : claim_20 := by
  intro p n hp hn X
  rw [Real.sqrt_eq_zero (emp_nn _), zero_dc hn]
  constructor
  · intro h i j
    have k := h i i
    have l := h j j
    have m := h i j
    simp only [dc, distTab, dist_self] at k l m
    rw [show (fun r => dist (X r) (X i)) = (fun r => dist (X i) (X r))
      from funext (fun r => dist_comm _ _)] at k
    rw [show (fun r => dist (X r) (X j)) = (fun r => dist (X j) (X r))
      from funext (fun r => dist_comm _ _)] at l m
    exact dist_eq_zero.mp (by unfold distTab at k l m; linarith)
  · intro h i j
    have hd : distTab X = fun _ _ => 0 := funext fun k => funext fun r => dist_eq_zero.mpr (h k r)
    simp [hd, dc, mean2, avg]

noncomputable def char (u : ℝ) := Complex.exp (Complex.I * (u:ℂ))
theorem char_add (s t : ℝ) : char (s+t) = char s * char t := by
  simp [char, mul_add, Complex.exp_add]
theorem char_neg (s : ℝ) : char (-s) = conj (char s) := by
  simp [char, ← Complex.exp_conj, mul_comm]
theorem char_diff (s t : ℝ) : char (s - t) = char s * conj (char t) := by
  rw [sub_eq_add_neg, char_add, char_neg]
theorem char_real (s : ℝ) : (char s).re = cos s := by
  simp [char, Complex.exp_re]
theorem char_norm (s : ℝ) : ‖char s‖ = 1 := by
  simp [char, Complex.norm_exp]

variable {ι : Type} [Fintype ι]
noncomputable def wave (c u : ι → ℝ) := ∑ i, (c i:ℂ) * char (u i)

theorem waveSq (c u : ι → ℝ) : ‖wave c u‖ ^ 2 =
    ∑ i, ∑ j, c i * c j * cos (u i - u j) := by
  have E (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [E]
  simp only [wave, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [map_mul, Complex.conj_ofReal, ← char_real, char_diff]
  rw [show (c i:ℂ) * char (u i) * (↑(c j) * conj (char (u j))) =
    ↑(c i * c j) * (char (u i) * conj (char (u j))) by push_cast; ring]
  simp [Complex.mul_re]

theorem waveSum (c u v : ι → ℝ) (hc : ∑ i, c i = 0)
    (hu : wave c u = 0) (hv : wave c v = 0) :
    ‖wave c (u + v)‖^2 + ‖wave c (u - v)‖^2 =
    2 * ∑ i, ∑ j, c i * c j * ((1 - cos (u i - u j)) * (1 - cos (v i - v j))) := by
  have hz := waveSq c u
  have hy := waveSq c v
  rw [hu, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hz
  rw [hv, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hy
  have h0 : ∑ i, ∑ j, c i*c j = 0 := by simp [← Finset.mul_sum, hc]
  rw [waveSq, waveSq]
  have e : ∀ i j, c i*c j * cos ((u+v) i - (u+v) j) + c i*c j * cos ((u-v) i - (u-v) j) =
      2 * (c i*c j * ((1 - cos (u i - u j)) * (1 - cos (v i - v j))) - c i*c j
        + c i*c j*cos (u i-u j) + c i*c j*cos (v i-v j)) := by
    intro i j
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show u i+v i-(u j+v j)=u i-u j+(v i-v j) by ring,
        show u i-v i-(u j-v j)=u i-u j-(v i-v j) by ring, Real.cos_add, Real.cos_sub (u i-u j) (v i-v j)]
    ring
  simp_rw [← Finset.sum_add_distrib, e]
  simp_rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← hz, ← hy, h0]
  ring

noncomputable def coeff (n : ℕ) (i : Fin n × Fin n) :=
  (if i.1 = i.2 then 1/(n:ℝ) else 0) - 1/(n:ℝ)^2

noncomputable def ca (f : Fin n → ℂ) := (∑ i, f i)/(n:ℂ)

theorem evalCoeff (f : Tab n) :
    (∑ i : Fin n × Fin n, coeff n i * f i.1 i.2) =
    avg (fun i => f i i) - mean2 f := by
  rw [Fintype.sum_prod_type]
  simp only [coeff, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, mean2, avg, ← Finset.sum_div]
  ring

theorem evalC (a b : Fin n → ℂ) :
    (∑ i : Fin n × Fin n, (coeff n i:ℂ) * (a i.1 * b i.2)) =
    ca (fun i => a i * b i) - ca a * ca b := by
  rw [Fintype.sum_prod_type]
  simp only [coeff, Complex.ofReal_sub, apply_ite Complex.ofReal,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_natCast,
    Complex.ofReal_pow, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, ca]
  rw [← Finset.sum_mul]
  ring

theorem c_zero (hn : 0 < n) : ∑ i, coeff n i = 0 := by
  simpa [mean2, avg_const hn] using evalCoeff (n := n) (fun _ _ => 1)

theorem waveLeft (hn : 0 < n) (u : Fin n → ℝ) :
    wave (coeff n) (fun i => u i.1) = 0 ∧ wave (coeff n) (fun i => u i.2) = 0 := by
  have h : ca (fun _ : Fin n => (1:ℂ)) = 1 := by simp [ca, hn.ne']
  constructor
  · simpa only [h, mul_one, sub_self, wave] using evalC (fun i => char (u i)) (fun _ => 1)
  · simpa only [h, one_mul, sub_self, wave] using evalC (fun _ => 1) (fun i => char (u i))

theorem coeff_energy (a b : Tab n) (ha : ∀ i j, a i j = a j i) (hb : ∀ i j, b i j = b j i) :
    (∑ i, ∑ j, coeff n i * coeff n j *
      (a i.1 j.1 * b i.2 j.2)) = firstS a b + secondS a b - 2 * thirdS a b := by
  let f : Tab n := fun k l => avg (fun j => a k j * b l j) - avg (a k) * avg (b l)
  have e (i : Fin n × Fin n) :
      (∑ j, coeff n i * coeff n j * (a i.1 j.1 * b i.2 j.2)) = coeff n i * f i.1 i.2 := by
    simp_rw [mul_assoc (coeff n i), ← Finset.mul_sum]
    have g := evalCoeff (fun k l => a i.1 k * b i.2 l)
    simp only [mean2, avg_left, avg_right] at g
    exact congrArg (fun y => coeff n i * y) g
  simp_rw [e]
  rw [evalCoeff f]
  have m : avg (fun k => avg (fun l => avg fun j => a k j * b l j)) =
      avg (fun j => avg (a j) * avg (b j)) := by
    have h (k : Fin n) : avg (fun l => avg fun j => a k j * b l j) =
        avg (fun j => a k j * avg (b j)) := by
      rw [avg_swap (fun l j => a k j * b l j)]
      congr 1
      funext j
      rw [avg_left, show (fun l => b l j) = b j from funext (fun l => hb l j)]
    simp_rw [h]
    rw [avg_swap (fun k j => a k j * avg (b j))]
    congr 1
    funext j
    rw [avg_right, show (fun k => a k j) = a j from funext (fun k => ha k j)]
  rw [third_eq]
  simp only [firstS, secondS, rawProd, f, mean2, avg_sub, avg_left, avg_right, m]
  ring

noncomputable def radE {p q : ℕ} (c : ι → ℝ) (X : ι → Vec p) (Y : ι → Vec q)
    (z : Vec p × Vec q) :=
  ‖wave c (fun i => ⟪X i,z.1⟫ + ⟪Y i,z.2⟫)‖ ^ 2 * (invK z.1 * invK z.2)

theorem radId (c : ι → ℝ) (X : ι → Vec p) (Y : ι → Vec q)
    (hc : ∑ i, c i = 0)
    (hx : ∀ t : Vec p, wave c (fun i => ⟪X i,t⟫) = 0)
    (hy : ∀ s : Vec q, wave c (fun i => ⟪Y i,s⟫) = 0)
    (z : Vec p × Vec q) :
    radE c X Y z + radE c X Y (z.1,-z.2) =
    2 * ∑ i, ∑ j, c i * c j * (sing 1 (X i-X j) z.1 * sing 1 (Y i-Y j) z.2) := by
  let u (i : ι) := ⟪X i,z.1⟫
  let v (i : ι) := ⟪Y i,z.2⟫
  have h := waveSum c u v hc (hx _) (hy _)
  simp only [radE, inner_neg_right, ← sub_eq_add_neg, ← add_mul, show invK (-z.2) = invK z.2 by simp [invK]]
  change (‖wave c (u + v)‖ ^ 2 + ‖wave c (u - v)‖ ^ 2) * _ = _
  rw [h, mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sing, diffCos, inner_sub_left, invK, u, v]
  ring

theorem intRad (hp : 0 < p) (hq : 0 < q) (c : ι → ℝ) (X : ι → Vec p) (Y : ι → Vec q)
    (hc : ∑ i, c i = 0)
    (hx : ∀ t : Vec p, wave c (fun i => ⟪X i,t⟫) = 0)
    (hy : ∀ s : Vec q, wave c (fun i => ⟪Y i,s⟫) = 0) :
    Integrable (radE c X Y) (volume.prod volume) ∧
    (∫ z, radE c X Y z ∂(volume.prod volume)) =
      cd p * cd q * ∑ i, ∑ j, c i*c j * (dist (X i) (X j) * dist (Y i) (Y j)) := by
  let W := (volume : Measure (Vec p)).prod (volume : Measure (Vec q))
  let D (i j : ι) (z : Vec p × Vec q) :=
    c i*c j*(sing 1 (X i-X j) z.1 * sing 1 (Y i-Y j) z.2)
  let g := radE c X Y
  let r (z : Vec p × Vec q) := g (z.1,-z.2)
  have hi (i j : ι) : Integrable (D i j) W :=
    ((simpSing zero_lt_one (by norm_num) (X i-X j)).1.mul_prod
      (simpSing zero_lt_one (by norm_num) (Y i-Y j)).1).const_mul (c i*c j)
  have hm (i : ι) : Integrable (fun z => ∑ j, D i j z) W :=
    integrable_finsetSum _ fun _ _ => hi _ _
  have ht : Integrable (fun z => g z + r z) W := by
    have heq : (fun z => g z + r z) = (fun z => 2 * ∑ i, ∑ j, D i j z) :=
      funext (radId c X Y hc hx hy)
    rw [heq]
    exact (integrable_finsetSum _ (fun i _ => hm i)).const_mul 2
  have nn (z) : 0 ≤ g z :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nn _) (inv_nn _))
  have nnr (z) : 0 ≤ r z := nn _
  have m : Measurable g := by
    unfold g radE wave char invK
    fun_prop
  have ig : Integrable g W := by
    apply ht.mono' m.aestronglyMeasurable
    filter_upwards with z
    simp only [Real.norm_eq_abs, abs_of_nonneg (nn z)]
    exact le_add_of_nonneg_right (nnr z)
  have ir : Integrable r W := by
    apply ht.mono' (m.comp (show Measurable (fun z : Vec p × Vec q => (z.1,-z.2)) by fun_prop)).aestronglyMeasurable
    filter_upwards with z
    change ‖r z‖ ≤ g z + r z
    simp only [Real.norm_eq_abs, abs_of_nonneg (nnr z)]
    exact le_add_of_nonneg_left (nn z)
  have he : (∫ z, r z ∂W) = ∫ z, g z ∂W := by
    rw [integral_prod _ ir, integral_prod _ ig]
    exact integral_congr_ae (.of_forall fun t => integral_neg_eq_self (fun s => g (t,s)) volume)
  have hD (i j : ι) : (∫ z, D i j z ∂W) =
      cd p * cd q * (c i * c j * (dist (X i) (X j) * dist (Y i) (Y j))) := by
    unfold D W
    rw [integral_const_mul, integral_prod_mul (sing 1 (X i-X j)) (sing 1 (Y i-Y j)),
      (simpSing zero_lt_one (by norm_num) _).2, (simpSing zero_lt_one (by norm_num) _).2,
      prove_claim_17 p hp, prove_claim_17 q hq, Real.rpow_one, Real.rpow_one,
      dist_eq_norm, dist_eq_norm]
    ring
  have e : (∫ z, g z + r z ∂W) = ∫ z, 2 * ∑ i, ∑ j, D i j z ∂W :=
    integral_congr_ae (.of_forall (radId c X Y hc hx hy))
  rw [integral_add ig ir, he, integral_const_mul, integral_finsetSum _ (fun i _ => hm i)] at e
  have h2 (i) : (∫ z, ∑ j, D i j z ∂W) = ∑ j, ∫ z, D i j z ∂W :=
    integral_finsetSum _ (fun j _ => hi i j)
  simp_rw [h2, hD, ← Finset.mul_sum] at e
  exact ⟨ig, by change (∫ z, g z ∂W) = _; linarith⟩

noncomputable def eXi (X : Fin n → Vec p) (Y : Fin n → Vec q) (z : Vec p × Vec q) :=
  ca (fun i => ph (X i) z.1 * ph (Y i) z.2) -
  ca (fun i => ph (X i) z.1) * ca (fun i => ph (Y i) z.2)

noncomputable def epower (X : Fin n → Vec p) (Y : Fin n → Vec q) (z : Vec p × Vec q) :=
  ‖eXi X Y z‖^2 * (invK z.1 * invK z.2) / (cd p * cd q)

noncomputable def empiricalNorm (X : Fin n → Vec p) (Y : Fin n → Vec q) :=
  ∫ z, epower X Y z ∂(volume.prod volume)

def claim_2 : Prop :=
  ∀ p q n : ℕ, 0 < p → 0 < q → 0 < n →
  ∀ X : Fin n → Vec p, ∀ Y : Fin n → Vec q,
    let a := distTab X
    let b := distTab Y
    Integrable (epower X Y) (volume.prod volume) ∧ 0 ≤ emp a b ∧
    emp a b = empiricalNorm X Y ∧ empiricalNorm X Y = firstS a b + secondS a b - 2 * thirdS a b

theorem prove_claim_2 : claim_2 := by
  intro p q n hp hq hn X Y a b
  let L (i : Fin n × Fin n) := X i.1
  let R (i : Fin n × Fin n) := Y i.2
  have hz : ∀ t : Vec p, wave (coeff n) (fun i => ⟪L i,t⟫) = 0 :=
    fun t => (waveLeft hn (fun k => ⟪X k,t⟫)).1
  have hy : ∀ s : Vec q, wave (coeff n) (fun i => ⟪R i,s⟫) = 0 :=
    fun s => (waveLeft hn (fun k => ⟪Y k,s⟫)).2
  obtain ⟨hi, hv⟩ := intRad hp hq (coeff n) L R (c_zero hn) hz hy
  have hxi : epower X Y = fun z => radE (coeff n) L R z / (cd p * cd q) := by
    funext z
    have eq : eXi X Y z = wave (coeff n) (fun i => ⟪L i,z.1⟫ + ⟪R i,z.2⟫) := by
      simp only [eXi, wave, char_add]
      exact (evalC (fun k => ph (X k) z.1) (fun k => ph (Y k) z.2)).symm
    simp only [epower, eq, radE]
  have ev : empiricalNorm X Y = firstS a b + secondS a b - 2 * thirdS a b := by
    rw [empiricalNorm, hxi, integral_div, hv, mul_div_cancel_left₀ _
      (mul_ne_zero (posC p).ne' (posC q).ne')]
    exact coeff_energy a b (fun _ _ => dist_comm _ _) (fun _ _ => dist_comm _ _)
  have eq : emp a b = empiricalNorm X Y := (prove_claim_23 p q n hp hq hn X Y).trans ev.symm
  refine ⟨by rw [hxi]; exact hi.div_const _, ?_, eq,ev⟩
  rw [eq]
  exact integral_nonneg (fun z =>
    div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nn _) (inv_nn _)))
      (mul_nonneg (posC p).le (posC q).le))

noncomputable def covN (X Y : Fin n → ℝ) :=
  avg fun i => (X i - avg X) * (Y i - avg Y)
noncomputable def pearN (X Y : Fin n → ℝ) :=
  covN X Y / √(covN X X * covN Y Y)
noncomputable def sqDist (X : Fin n → ℝ) : Tab n :=
  fun i j => (X i - X j)^2

theorem sqrow (hn : 0 < n) (X : Fin n → ℝ) (i : Fin n) :
    avg (sqDist X i) = (X i)^2 - 2 * X i * avg X + avg (fun k => (X k)^2) := by
  unfold sqDist
  simp only [sub_sq, avg_add, avg_sub, avg_const hn, avg_left]

theorem sqdc (hn : 0 < n) (X : Fin n → ℝ) (i j : Fin n) :
    dc (sqDist X) i j = -2*(X i - avg X)*(X j - avg X) := by
  have H : (fun k => sqDist X k j) = sqDist X j :=
    funext fun k => by unfold sqDist; exact sub_sq_comm _ _
  rw [dc, H, mean2, sqrow hn, sqrow hn]
  simp only [sqrow hn, avg_add, avg_sub, avg_const hn, avg_right, avg_left]
  unfold sqDist
  ring

theorem sqemp (hn : 0 < n) (X Y : Fin n → ℝ) :
    emp (sqDist X) (sqDist Y) = 4 * (covN X Y)^2 := by
  have h (i j : Fin n) : dc (sqDist X) i j * dc (sqDist Y) i j =
      4*((X i-avg X)*(Y i-avg Y))*((X j-avg X)*(Y j-avg Y)) := by
    rw [sqdc hn, sqdc hn]
    ring
  simp only [emp, rawProd, mean2, h, avg_left, avg_right, covN]
  ring

theorem pear_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < a*b) :
    √(4*c^2 / √(4*a^2 * (4*b^2))) = |c / √(a*b)| := by
  rw [show 4*a^2*(4*b^2) = (4*(a*b))^2 by ring, Real.sqrt_sq (by positivity),
    mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0), Real.sqrt_div (by positivity),
    Real.sqrt_sq_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem pearEmp (hn : 0 < n) (X Y : Fin n → ℝ)
    (hc : 0 < covN X X * covN Y Y) :
    sampleR (sqDist X) (sqDist Y) = |pearN X Y| := by
  have hnneg (u : Fin n → ℝ) : 0 ≤ covN u u := by
    simp only [covN, avg, ← sq]
    positivity
  simp only [sampleR, scaled, sqemp hn]
  have h : 0 < 4 * covN X X ^ 2 * (4 * covN Y Y ^ 2) := by
    rw [show 4 * covN X X ^ 2 * (4 * covN Y Y ^ 2) = 16*(covN X X * covN Y Y)^2 by ring]
    positivity
  rw [if_pos h]
  exact pear_sq (hnneg X) (hnneg Y) hc

def claim_38 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ X Y : Fin n → ℝ,
    (0 < covN X X * covN Y Y → sampleR (alphaTab 2 X) (alphaTab 2 Y) = |pearN X Y|) ∧
    √(emp (alphaTab 2 X) (alphaTab 2 Y)) = 2 * |covN X Y|

theorem prove_claim_38 : claim_38 := by
  intro n hn X Y
  have e (u : Fin n → ℝ) : alphaTab 2 u = sqDist u := by
    funext i j
    simp [alphaTab, sqDist, Real.dist_eq, Real.rpow_two, sq_abs]
  rw [e, e]
  refine ⟨pearEmp hn X Y, ?_⟩
  rw [sqemp hn, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  rw [show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]

def claim_33 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ X Y : Fin n → ℝ, (∀ i, X i = 0 ∨ X i = 1) →
    (∀ i, Y i = 0 ∨ Y i = 1) → 0 < covN X X * covN Y Y →
      sampleR (distTab X) (distTab Y) = |pearN X Y|

theorem prove_claim_33 : claim_33 := by
  intro n hn X Y hx hy hc
  have e (u : Fin n → ℝ) (h : ∀ i, u i = 0 ∨ u i = 1) : distTab u = sqDist u := by
    funext i j
    rcases h i with hi|hi <;> rcases h j with hj|hj <;>
      norm_num [distTab, sqDist, Real.dist_eq, hi, hj]
  rw [e X hx, e Y hy]
  exact pearEmp hn X Y hc

theorem dcTwo {E : Type} [MetricSpace E] (X : Fin 2 → E) :
    dc (distTab X) = fun i j => if i = j then -dist (X 0) (X 1)/2 else dist (X 0) (X 1)/2 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dc, mean2, avg, distTab, Fin.sum_univ_two, dist_comm (X 1) (X 0)] <;> ring

theorem twoEmp {E F : Type} [MetricSpace E] [MetricSpace F] (X : Fin 2 → E) (Y : Fin 2 → F) :
    emp (distTab X) (distTab Y) = dist (X 0) (X 1)*dist (Y 0) (Y 1) / 4 := by
  rw [emp, dcTwo, dcTwo]
  norm_num [rawProd, mean2, avg, Fin.sum_univ_two]
  ring

theorem twoR {E F : Type} [MetricSpace E] [MetricSpace F] (X : Fin 2 → E) (Y : Fin 2 → F)
    (hx : X 0 ≠ X 1) (hy : Y 0 ≠ Y 1) : sampleR (distTab X) (distTab Y) = 1 := by
  have ha := dist_pos.mpr hx
  have hb := dist_pos.mpr hy
  simp only [sampleR, scaled, twoEmp]
  rw [if_pos (by positivity), show dist (X 0) (X 1)*dist (X 0) (X 1)/4 *
      (dist (Y 0) (Y 1)*dist (Y 0) (Y 1)/4) =
      (dist (X 0) (X 1)*dist (Y 0) (Y 1)/4)^2 by ring,
      Real.sqrt_sq (by positivity), div_self (by positivity), Real.sqrt_one]

def claim_29 : Prop :=
  ∀ p n : ℕ, 0 < p → 0 < n → ∀ X Y : Fin n → Vec p,
    Submodule.span ℝ (Set.range X) = ⊤ → Submodule.span ℝ (Set.range Y) = ⊤ →
    sampleR (distTab X) (distTab Y) = 1 → ∀ ε : ℝ, |ε| ≠ 1 → ε ≠ 0 →
    (∀ i j, dc (distTab X) i j = ε * dc (distTab Y) i j) →
    ∃ (a : Vec p) (C : Vec p ≃ₗᵢ[ℝ] Vec p), ∀ i, Y i = a + ε • C (X i)

theorem fullOne (X : Fin 2 → Vec 1) (h : X 0 ≠ 0) : Submodule.span ℝ (Set.range X) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  simp [Vec, h]

theorem refute_claim_29 : ¬ claim_29 := by
  intro h
  let v : Vec 1 := EuclideanSpace.single (0:Fin 1) (1:ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  let X : Fin 2 → Vec 1 := ![(2:ℝ) • v, 0]
  let Y : Fin 2 → Vec 1 := ![v, 0]
  have dx : dist (X 0) (X 1) = 2 := by norm_num [X, norm_smul, hv]
  have dy : dist (Y 0) (Y 1) = 1 := by norm_num [Y, hv]
  have hx := dist_pos.mp (show 0 < dist (X 0) (X 1) by linarith)
  have hy := dist_pos.mp (show 0 < dist (Y 0) (Y 1) by linarith)
  obtain ⟨a,C,hC⟩ := h 1 2 (by decide) (by decide) X Y (fullOne X hx) (fullOne Y hy)
    (twoR X Y hx hy) 2 (by norm_num) (by norm_num)
    (by intro i j; rw [dcTwo, dcTwo]; dsimp; split <;> rw [dx,dy] <;> norm_num)
  rw [hC, hC, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, ← map_sub, C.norm_map,
    ← dist_eq_norm, dx] at dy
  norm_num at dy

open scoped ENNReal
abbrev Pairs (p q : ℕ) := Vec p × Vec q

noncomputable def coin {Ω : Type} [MeasurableSpace Ω] (a b : Ω) : Measure Ω :=
  (2:ℝ≥0∞)⁻¹ • Measure.dirac a + (2:ℝ≥0∞)⁻¹ • Measure.dirac b

theorem coinProb {Ω : Type} [MeasurableSpace Ω] (a b : Ω) : IsProbabilityMeasure (coin a b) := by
  constructor
  simp [coin, Measure.add_apply, Measure.smul_apply, ENNReal.inv_two_add_inv_two]

theorem ae_at_atom {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Prop}
    (h : ∀ᵐ x ∂μ, P x) {a : Ω} (ha : μ {a} ≠ 0) : P a := by
  by_contra hn
  exact ha (measure_mono_null (Set.singleton_subset_iff.mpr hn) (ae_iff.mp h))

def claim_28 : Prop :=
  ∀ p q n : ℕ, 0 < p → 0 < q → 0 < n → ∀ μ : Measure (Pairs p q), IsProbabilityMeasure μ →
    ∀ᵐ Z ∂Measure.pi (fun _ : Fin n => μ),
      let X := fun i => (Z i).1
      let Y := fun i => (Z i).2
      sampleR (distTab X) (distTab Y) = 1 →
        Module.finrank ℝ (Submodule.span ℝ (Set.range X)) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range Y))

theorem refute_claim_28 : ¬ claim_28 := by
  intro h
  let Y : Fin 2 → Vec 2 := EuclideanSpace.basisFun (Fin 2) ℝ
  let X : Fin 2 → Vec 2 := ![Y 0,0]
  let Z := fun i => (X i, Y i)
  have li : LinearIndependent ℝ Y := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.linearIndependent
  have hy : Y 0 ≠ Y 1 := li.injective.ne (by decide)
  have hx : X 0 ≠ X 1 := li.ne_zero 0
  let μ := coin (Z 0) (Z 1)
  haveI hp : IsProbabilityMeasure μ := coinProb _ _
  have hi : Measure.pi (fun _ : Fin 2 => μ) {Z} ≠ 0 := by
    rw [Measure.pi_singleton]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    fin_cases i <;> simp [μ, coin, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem]
  have bad := ae_at_atom (h 2 2 2 (by decide) (by decide) (by decide) μ hp) hi (twoR X Y hx hy)
  change Module.finrank ℝ (Submodule.span ℝ (Set.range X)) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range Y)) at bad
  have ex : Submodule.span ℝ (Set.range X) = Submodule.span ℝ {Y 0} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact Submodule.subset_span (Set.mem_singleton (Y 0))
      · exact Submodule.zero_mem _
    · exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨0,rfl⟩)
  rw [ex, finrank_span_singleton (li.ne_zero 0), finrank_span_eq_card li, Fintype.card_fin] at bad
  contradiction

noncomputable def cen (u : Fin n → ℂ) (i : Fin n) := u i - ca u
noncomputable def meanSq (u : Fin n → ℂ) := avg fun i => ‖u i‖^2

theorem ecs (hn : 0 < n) (u v : Fin n → ℂ) :
    ‖ca (fun i => u i * v i)‖ ^ 2 ≤ meanSq u * meanSq v := by
  have h1 : ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    simpa [norm_mul] using (norm_sum_le (Finset.univ : Finset (Fin n)) (fun i => u i * v i))
  have h₂ := le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖))
  simp only [ca, meanSq, avg, norm_div, Complex.norm_natCast, div_pow,
    div_mul_div_comm, sq (n:ℝ)]
  exact div_le_div_of_nonneg_right h₂ (by positivity)

theorem cam (hn : 0 < n) (u : Fin n → ℂ) : ‖ca u‖ ^ 2 ≤ meanSq u := by
  have h := ecs hn u (fun _ => 1)
  simpa [meanSq, avg_const hn] using h

def claim_25 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ u v : Fin n → ℂ,
    let a := ca fun i => u i*v i
    let b := ca u * ca v
    ‖a-b‖^2 ≤ 2*‖a‖^2 + 2*‖b‖^2 ∧
    2*‖a‖^2 + 2*‖b‖^2 ≤ 4*meanSq u*meanSq v

theorem prove_claim_25 : claim_25 := by
  intro n hn u v a b
  constructor
  · have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  · have hb : ‖b‖ ^ 2 ≤ meanSq u * meanSq v := by
      unfold b
      rw [norm_mul, mul_pow]
      exact mul_le_mul (cam hn u) (cam hn v) (sq_nonneg _) ((sq_nonneg _).trans (cam hn u))
    have ha : ‖a‖ ^ 2 ≤ meanSq u * meanSq v := ecs hn u v
    linarith

noncomputable def twoPV (X : Vec p) (Y : Vec q) (e : ℝ) :=
  ∫ s in shell q e, ∫ t in shell p e,
    (1 - ph X t * ph Y s) * (invK t:ℂ) * (invK s:ℂ)

def claim_22 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ X : Vec p, ∀ Y : Vec q,
    Tendsto (twoPV X Y) (𝓝[>] 0) (𝓝 ((cd p * cd q * ‖X‖ * ‖Y‖:ℝ):ℂ))

theorem twoPV_zero (x : Vec d) {e : ℝ} (he : 0 < e) :
    twoPV x (0:Vec d) e = ((↑((∫ t in shell d e, sing 1 x t) *
        ∫ s in shell d e, invK s) : ℂ)) := by
  have eq (s : Vec d) : ph 0 s = 1 := by simp [ph]
  unfold twoPV
  simp_rw [eq, mul_one]
  change (∫ s in shell d e, ∫ t in shell d e, kernel x t * (invK s:ℂ)) = _
  simp_rw [integral_mul_const, integral_const_mul, integral_complex_ofReal, kernelIntegral x he]
  rw [Complex.ofReal_mul]

theorem refute_claim_22 : ¬ claim_22 := by
  intro h
  let x : Vec 1 := EuclideanSpace.single (0:Fin 1) (1:ℝ)
  have hx : ‖x‖ = 1 := by simp [x]
  have hz := h 1 1 (by decide) (by decide) x 0
  simp only [norm_zero, mul_zero, Complex.ofReal_zero] at hz
  have hl := prove_claim_1 1 (by decide) 1 (by norm_num) (by norm_num) x
  rw [prove_claim_17 1 (by decide), Real.rpow_one, hx, mul_one] at hl
  have hr := (Complex.continuous_re.tendsto _).comp hz
  rw [Complex.zero_re] at hr
  have hc : cd 1 * cd 1 ≤ 2 * (0:ℝ) := by
    apply le_of_tendsto_of_tendsto (hl.mul hl) (hr.const_mul 2)
    filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    change (∫ t in shell 1 e, sing 1 x t) * _ ≤ 2 * (twoPV x 0 e).re
    rw [twoPV_zero x he, Complex.ofReal_re, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (integral_nonneg (ss_nn 1 x))
    rw [← integral_const_mul]
    have hi : IntegrableOn (@invK 1) (shell 1 e) :=
      (invKC he).integrableOn_compact (kcompact _ _)
    apply integral_mono (simpSing zero_lt_one (by norm_num) x).1.integrableOn (hi.const_mul 2)
    intro t
    change sing 1 x t ≤ 2 * invK t
    unfold sing invK diffCos
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos ⟪x,t⟫]) (by positivity)
  nlinarith [posC 1]

noncomputable def smallG (d : ℕ) (i : Fin d) (y : ℝ) :=
  ∫ z in {z : Vec d | ‖z‖ < y}, (1 - cos (z i)) / ‖z‖ ^ ((d:ℝ)+1)

def claim_24 : Prop :=
  ∀ d : ℕ, ∀ hd : 0 < d,
    (∀ y : ℝ, 0 ≤ smallG d ⟨0,hd⟩ y ∧ smallG d ⟨0,hd⟩ y ≤ cd d) ∧
    Tendsto (smallG d ⟨0,hd⟩) (𝓝 0) (𝓝 0)

theorem prove_claim_24 : claim_24 := by
  intro d hd
  let i : Fin d := ⟨0,hd⟩
  let x : Vec d := EuclideanSpace.single i (1:ℝ)
  have hx : ‖x‖ = 1 := by simp [x]
  have he (z : Vec d) : ⟪x,z⟫ = z i := by simp [x, EuclideanSpace.inner_single_left]
  let B := fun y : ℝ => {z : Vec d | ‖z‖ < y}
  have hm (y : ℝ) : MeasurableSet (B y) := measurableSet_lt measurable_norm measurable_const
  have hh : smallG d i = fun y => ∫ t in B y, sing 1 x t := by
    funext y
    simp only [sing, diffCos, he, smallG, B]
  obtain ⟨hi,hv⟩ := simpSing (by norm_num : 0 < (1:ℝ)) (by norm_num) x
  rw [prove_claim_17 d hd, hx, Real.one_rpow, mul_one] at hv
  change (∀ y, 0 ≤ smallG d i y ∧ smallG d i y ≤ cd d) ∧ _
  rw [hh]
  constructor
  · intro y
    refine ⟨integral_nonneg (ss_nn 1 x), ?_⟩
    rw [← hv]
    exact setIntegral_le_integral hi (.of_forall (ss_nn 1 x))
  · have tz : 𝓝 (0:ℝ) = 𝓝 (∫ _ : Vec d, (0:ℝ)) := by simp
    change Tendsto (fun y => ∫ t in B y, sing 1 x t) (𝓝 0) (𝓝 0)
    simp_rw [← integral_indicator (hm _)]
    conv_rhs => rw [tz]
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖sing 1 x t‖)
      (.of_forall (fun e => (hi.indicator (hm e)).aestronglyMeasurable))
      (.of_forall (fun e => .of_forall (fun t => norm_indicator_le_norm_self _ _))) hi.norm ?_
    filter_upwards with t
    apply tendsto_const_nhds.congr'
    by_cases ht : t = 0
    · filter_upwards with e
      simp [ht, Set.indicator, sing, diffCos]
    filter_upwards [eventually_lt_nhds (norm_pos_iff.mpr ht)] with e h
    exact (Set.indicator_of_notMem (show t ∉ B e from not_lt.mpr h.le) _).symm

open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω]

noncomputable def fc (μ : Measure Ω) (X : Ω → Vec p) (t : Vec p) :=
  ∫ w, ph (X w) t ∂μ
noncomputable def joint (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q) (z : Pairs p q) :=
  ∫ w, ph (X w) z.1 * ph (Y w) z.2 ∂μ
noncomputable def gap (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q) (z : Pairs p q) :=
  joint μ X Y z - fc μ X z.1 * fc μ Y z.2

theorem fc_char (μ : Measure Ω) {X : Ω → Vec p} (hX : Measurable X) :
    fc μ X = charFun (μ.map X) := by
  funext t
  rw [charFun_apply, integral_map hX.aemeasurable (by fun_prop)]
  simp [fc, ph, mul_comm Complex.I]

theorem joint_char (μ : Measure Ω) {X : Ω → Vec p} {Y : Ω → Vec q}
    (hX : Measurable X) (hY : Measurable Y) (z : Pairs p q) :
    joint μ X Y z =
      charFun (μ.map (fun w => WithLp.toLp 2 (X w,Y w))) (WithLp.toLp 2 z) := by
  have m : Measurable (fun w => WithLp.toLp 2 (X w,Y w)) := by fun_prop
  rw [charFun_apply, integral_map m.aemeasurable (by fun_prop)]
  simp [joint, ph, WithLp.prod_inner_apply, add_mul, Complex.exp_add, mul_comm Complex.I]

theorem gap_indep (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Vec p} {Y : Ω → Vec q}
    (hX : Measurable X) (hY : Measurable Y) :
    gap μ X Y = 0 ↔ IndepFun X Y μ := by
  rw [indepFun_iff_charFun_prod hX.aemeasurable hY.aemeasurable]
  simp only [funext_iff, gap, Pi.zero_apply, sub_eq_zero, joint_char μ hX hY, fc_char μ hX,
    fc_char μ hY]
  exact ⟨fun h t => h t.ofLp, fun h z => h (WithLp.toLp 2 z)⟩

theorem gap_cont (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Vec p} {Y : Ω → Vec q}
    (hX : Measurable X) (hY : Measurable Y) :
    Continuous (gap μ X Y) := by
  unfold gap
  simp only [joint_char μ hX hY, fc_char μ hX, fc_char μ hY]
  exact (continuous_charFun.comp (show Continuous (@WithLp.toLp 2 (Pairs p q)) by fun_prop)).sub
    ((continuous_charFun.comp continuous_fst).mul (continuous_charFun.comp continuous_snd))

def claim_15 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
  IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q),
  Measurable X → Measurable Y → ∀ w : Pairs p q → ℝ, Measurable w →
  (∀ z, 0 < w z) → Integrable (fun z => ‖gap μ X Y z‖^2 * w z) →
  ((∫ z, ‖gap μ X Y z‖^2 * w z) = 0 ↔ IndepFun X Y μ)

theorem prove_claim_15 : claim_15 := by
  intro p q hp hq Ω m μ hμ X Y hX hY w mw hw hi
  rw [← gap_indep μ hX hY]
  have he := gap_cont μ hX hY
  constructor
  · intro hz
    apply (Continuous.ae_eq_iff_eq volume he (show Continuous (0 : Pairs p q → ℂ) from continuous_const)).mp
    have h := (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall (fun z => mul_nonneg (sq_nonneg _) (hw z).le)) hi).mp hz
    filter_upwards [h] with z h0
    change ‖gap μ X Y z‖ ^ 2 * w z = 0 at h0
    have h1 := (mul_eq_zero.mp h0).resolve_right (hw z).ne'
    simpa using h1
  · intro h
    simp [h]

noncomputable def spin : Fin 2 → Vec 1 := ![0,EuclideanSpace.single (0:Fin 1) (1:ℝ)]
noncomputable def freq : Vec 1 := EuclideanSpace.single (0:Fin 1) π

theorem ph_zero (s : Vec d) : ph 0 s = 1 := by simp [ph]
theorem ph_spin : ph (spin 1) freq = -1 := by
  simp [spin, ph, freq, EuclideanSpace.inner_single_left, mul_comm Complex.I, Complex.exp_pi_mul_I]

noncomputable def skew : Measure (Fin 2) :=
  (2:ℝ≥0∞)⁻¹ • Measure.dirac (0:Fin 2) + (2:ℝ≥0∞)⁻¹ • coin (0:Fin 2) 1

theorem skewProb : IsProbabilityMeasure skew := by
  haveI := coinProb (0:Fin 2) 1
  constructor
  simp [skew, Measure.add_apply, Measure.smul_apply, ENNReal.inv_two_add_inv_two]

theorem expect_coin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Fin 2 → E) : (∫ i, f i ∂coin (0:Fin 2) 1) =
    (2:ℝ)⁻¹ • f 0 + (2:ℝ)⁻¹ • f 1 := by
  unfold coin
  rw [integral_add_measure (Integrable.of_finite.smul_measure (by simp)) (Integrable.of_finite.smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

theorem expect_skew {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Fin 2 → E) : (∫ i, f i ∂skew) =
    (2:ℝ)⁻¹ • f 0 + (2:ℝ)⁻¹ • ((2:ℝ)⁻¹ • f 0 + (2:ℝ)⁻¹ • f 1) := by
  haveI := coinProb (0:Fin 2) 1
  unfold skew
  rw [integral_add_measure (Integrable.of_finite.smul_measure (by simp)) (Integrable.of_finite.smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    integral_dirac, expect_coin]
  simp

def claim_27 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q),
    Measurable X → Measurable Y → Integrable X μ → Integrable Y μ →
    ∀ (t : Vec p) (s : Vec q),
    let U := fun i => ph (X i) t - fc μ X t
    let V := fun i => ph (Y i) s - fc μ Y s
    ‖gap μ X Y (t,s)‖^2 = ‖∫ i, U i * V i ∂μ‖^2 ∧
    ‖∫ i, U i * V i ∂μ‖^2 ≤ (∫ i, ‖U i‖*‖V i‖ ∂μ)^2 ∧
    (∫ i, ‖U i‖*‖V i‖ ∂μ)^2 ≤ (∫ i, ‖U i‖^2*‖V i‖^2 ∂μ) ∧
    (∫ i, ‖U i‖^2*‖V i‖^2 ∂μ) = (1-‖fc μ X t‖^2)*(1-‖fc μ Y s‖^2)

theorem refute_claim_27 : ¬ claim_27 := by
  intro h
  haveI := skewProb
  have m : Measurable spin := measurable_of_finite _
  have bad := (h 1 1 (by decide) (by decide) (Fin 2) skew skewProb spin spin m m
    (.of_finite) (.of_finite) freq freq).2.2.2
  have h0 : ph (spin 0) freq = 1 := ph_zero _
  have v : fc skew spin freq = 1/2 := by
    rw [fc, expect_skew, h0, ph_spin]
    norm_num [Complex.real_smul]
  rw [expect_skew] at bad
  have n1 : ‖(1:ℂ) / 2‖ = 1/2 := by rw [norm_div]; norm_num
  have n2 : ‖(1:ℂ)-1/2‖ = 1/2 := by rw [show (1:ℂ)-1/2 = 1/2 by ring, n1]
  have n3 : ‖(-1:ℂ)-1/2‖ = 3/2 := by rw [show (-1:ℂ)-1/2 = -(3/2) by ring, norm_neg, norm_div]; norm_num
  norm_num [v,h0,ph_spin,n1,n2,n3] at bad

def claim_30 : Prop :=
  ∀ p : ℕ, 0 < p → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ X Y : Ω → Vec p,
    Measurable X → Measurable Y → Integrable X μ → Integrable Y μ →
    IndepFun X Y μ → ∀ t s : Vec p,
    let Δ := joint μ (X+Y) (X+Y) (t,s) - fc μ X (t+s) * fc μ Y (t+s)
    let Δ₁ := joint μ X X (t,s) - fc μ X t * fc μ X s
    let Δ₂ := joint μ Y Y (t,s) - fc μ Y t * fc μ Y s
    Δ = gap μ (X+Y) (X+Y) (t,s) ∧
    Δ = fc μ X (t+s) * fc μ Y (t+s) - fc μ X t * fc μ X s * fc μ Y t * fc μ Y s ∧
    Δ = Δ₁ * fc μ Y (t+s) + fc μ X t * fc μ X s * Δ₂

theorem refute_claim_30 : ¬ claim_30 := by
  intro h
  haveI := coinProb (0:Fin 2) 1
  have bad := (h 1 (by decide) (Fin 2) _ (coinProb 0 1) spin (fun _ => 0)
    (measurable_of_finite _) measurable_const .of_finite .of_finite
    (indepFun_const_right _ _) freq (-freq)).1
  have h0 : ph (spin 0) freq = 1 := ph_zero _
  have v : fc (coin 0 1) spin freq = 0 := by
    rw [fc, expect_coin, h0, ph_spin]
    norm_num [Complex.real_smul]
  have g (X : Fin 2 → Vec 1) : fc (coin 0 1) X 0 = 1 := by simp [fc, ph]
  change joint _ (spin + 0) (spin + 0) _ - _ = gap _ (spin + 0) (spin + 0) _ at bad
  simp only [add_neg_cancel, gap, g, add_zero, v, zero_mul, one_mul, sub_zero] at bad
  exact one_ne_zero (sub_eq_self.mp bad)

noncomputable def dev (μ : Measure Ω) (X : Ω → Vec p) (w : Ω) (t : Vec p) :=
  ‖ph (X w) t - fc μ X t‖^2 * invK t / cd p

def claim_26 : Prop :=
  ∀ (p q n : ℕ), 0 < p → 0 < q → 0 < n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ (X : Ω → Vec p) (Y : Ω → Vec q), Measurable X → Measurable Y →
    Integrable X μ → Integrable Y μ →
    ∀ δ : ℝ, 0 < δ → ∀ᵐ Z ∂Measure.pi (fun _ : Fin n => μ),
    ∀ k : Fin n,
    let tail := {t : Vec p | 1/δ < ‖t‖}
    let M := 16 * (∫ t in tail, invK t / cd p) *
       ∫ s, avg fun j => dev μ Y (Z j) s
    (∫ t in tail, dev μ X (Z k) t) ≤ M ∧
    M ≤ 16 * δ * 2 * avg (fun j => ‖Y (Z j)‖ + ∫ u, ‖Y u‖ ∂μ)

theorem refute_claim_26 : ¬ claim_26 := by
  intro h
  let μ := coin (0:Fin 2) 1
  haveI hp : IsProbabilityMeasure μ := coinProb _ _
  let Z := fun _ : Fin 1 => (0:Fin 2)
  have pos : Measure.pi (fun _ : Fin 1 => μ) {Z} ≠ 0 := by
    rw [Measure.pi_singleton]
    simp [Z, μ, coin, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem]
  have top := h 1 1 1 (by decide) (by decide) (by decide) (Fin 2) μ hp spin (fun _ => 0)
    (measurable_of_finite _) measurable_const .of_finite .of_finite 1 one_pos
  let D := {t : Vec 1 | 1/(1:ℝ) < ‖t‖}
  have hd : IsOpen D := isOpen_lt continuous_const continuous_norm
  have he : (∫ t in D, dev μ spin 0 t) ≤ 0 := by
    have bad := ae_at_atom top pos 0
    simpa [Z,avg,D] using bad.1.trans bad.2
  have h0 (t : Vec 1) : ph (spin 0) t = 1 := ph_zero _
  have f (t : Vec 1) : fc μ spin t = ((1:ℂ) + ph (spin 1) t) / 2 := by
    rw [fc]
    unfold μ
    rw [expect_coin, h0]
    simp [Complex.real_smul]
    ring
  have hnorm (t : Vec 1) :
      ‖ph (spin 0) t - fc μ spin t‖^2 = diffCos (spin 1) t / 2 := by
    rw [h0, f, show (1:ℂ)-(1+ph (spin 1) t)/2 = (1-ph (spin 1) t)/2 by ring,
      norm_div, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq (ph _ _)]
    have hk : ‖ph (spin 1) t‖ = 1 := char_norm _
    rw [hk]
    simp [ph, Complex.exp_re, diffCos]
    ring
  have eq : dev μ spin 0 = (fun t => sing 1 (spin 1) t / (2 * cd 1)) := by
    funext t
    rw [dev, hnorm, invK, sing]
    ring
  have hi : Integrable (dev μ spin 0) := by
    rw [eq]
    exact (simpSing zero_lt_one (by norm_num) _).1.div_const _
  have hnn (t) : 0 ≤ dev μ spin 0 t :=
    div_nonneg (mul_nonneg (sq_nonneg _) (inv_nn _)) (posC _).le
  have hz := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hnn)
    (hi.integrableOn (s := D))).mp (le_antisymm he (integral_nonneg hnn))
  have hcont : ContinuousOn (dev μ spin 0) D := by
    rw [eq]
    have hh : ContinuousOn (diffCos (spin 1)) D := by unfold diffCos; fun_prop
    refine (hh.div (continuous_norm.continuousOn.rpow_const ?_) ?_).div_const _
    · exact fun t ht => Or.inl (show 0 < ‖t‖ from lt_trans (by norm_num : 0 < 1/(1:ℝ)) ht).ne'
    · exact fun t ht => (Real.rpow_pos_of_pos (lt_trans (by norm_num : 0 < 1/(1:ℝ)) ht) _).ne'
  have hf : freq ∈ D := by simp [freq, D, Real.pi_pos.le]; linarith [Real.two_le_pi]
  have bad := Measure.eqOn_of_ae_eq hz hcont (show ContinuousOn (0 : Vec 1 → ℝ) D from continuousOn_const)
    (by rw [hd.interior_eq]; exact subset_closure) hf
  change dev μ spin 0 freq = 0 at bad
  rw [dev, h0, f, ph_spin] at bad
  have hiK : 0 < invK freq := by
    unfold invK
    have hy : 0 < ‖freq‖ := lt_trans (by norm_num : 0 < 1/(1:ℝ)) hf
    positivity
  have hc := posC 1
  norm_num [hiK.ne', hc.ne'] at bad

noncomputable def cross4 (z₁ z₂ z₃ z₄ : Pairs p q) :=
  dist z₁.1 z₂.1 * ((dist z₁.2 z₂.2 - dist z₃.2 z₂.2) - (dist z₁.2 z₄.2 - dist z₃.2 z₄.2))

noncomputable def fixOne (μ : Measure (Vec p)) (ν : Measure (Vec q)) (z : Pairs p q)
    (K : Pairs p q → Pairs p q → Pairs p q → Pairs p q → ℝ) :=
  ∫ a, ∫ b, ∫ c, ∫ y, ∫ w, K z (a,w.1) (b,y) (c,w.2) ∂ν.prod ν ∂ν ∂μ ∂μ ∂μ

theorem vanish4 (ν : Measure (Vec q)) [IsProbabilityMeasure ν] (y v : Vec q) (a : ℝ) :
    (∫ w, a * ((dist y w.1 - dist v w.1) - (dist y w.2 - dist v w.2)) ∂ν.prod ν) = 0 := by
  let f := fun w : Vec q × Vec q =>
    a * ((dist y w.1 - dist v w.1) - (dist y w.2 - dist v w.2))
  have bd : ∀ t, |dist y t - dist v t| ≤ dist y v := fun t => abs_dist_sub_le _ _ _
  have hi : Integrable f (ν.prod ν) := by
    refine (integrable_const (|a| * (dist y v + dist y v))).mono'
      (by unfold f; fun_prop) (.of_forall fun w => ?_)
    change ‖f w‖ ≤ |a| * (dist y v + dist y v)
    unfold f
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_trans (abs_sub _ _) (add_le_add (bd _) (bd _))) (abs_nonneg a)
  have e : (∫ w, f w.swap ∂ν.prod ν) = ∫ w, f w ∂ν.prod ν := integral_prod_swap f
  have v (w : Vec q × Vec q) : f w.swap = -f w := by simp only [f, Prod.fst_swap, Prod.snd_swap]; ring
  simp_rw [v, integral_neg] at e
  change (∫ w, f w ∂ν.prod ν) = 0
  linarith

def claim_35 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q →
   (∀ n : ℕ, 0 < n → ∀ Z : Fin n → Pairs p q,
     emp (distTab (fun i => (Z i).1)) (distTab (fun i => (Z i).2)) =
      avg (fun i => avg (fun j => avg (fun k => avg (fun l => cross4 (Z i) (Z j) (Z k) (Z l)))))) ∧
   (∀ (μ : Measure (Vec p)) (ν : Measure (Vec q)), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
     MemLp id 2 μ → MemLp id 2 ν → ∀ z : Pairs p q,
     fixOne μ ν z cross4 = 0 ∧
     fixOne μ ν z (fun x a b c => cross4 a x c b) = 0 ∧
     fixOne μ ν z (fun x a b c => cross4 b a x c) = 0 ∧
     fixOne μ ν z (fun x a b c => cross4 a b c x) = 0)

theorem prove_claim_35 : claim_35 := by
  intro p q hp hq
  constructor
  · intro n hn Z
    rw [emp_reduce hn]
    unfold rawProd mean2
    congr 1; funext i
    congr 1; funext j
    simp only [dc, distTab, cross4, avg_left, avg_sub, avg_const hn, mean2]
    unfold distTab
    ring
  · intro μ ν hm hn hm2 hn2 z
    have he (x y : Vec q) (b : ℝ) :
        (∫ w, b * ((dist w.1 x - dist w.2 x) - (dist w.1 y - dist w.2 y)) ∂ν.prod ν) = 0 := by
      convert vanish4 ν x y b using 1
      apply integral_congr_ae
      filter_upwards with w
      rw [dist_comm w.1 x, dist_comm w.2 x, dist_comm w.1 y, dist_comm w.2 y]
      ring
    simp only [fixOne, cross4, vanish4, he, integral_zero, and_self]

noncomputable def cprod {S : Type} [MeasurableSpace S] (μ : Measure S)
    (X Y : S → ℝ) := fun w => (X w - ∫ s, X s ∂μ)*(Y w - ∫ s, Y s ∂μ)

noncomputable def pop2 {S : Type} [MeasurableSpace S] (μ : Measure S)
    (X Y : S → ℝ) :=
  let A := fun (f : S → ℝ) (w : S × S) =>
      -2 * (f w.1 - ∫ s, f s ∂μ) * (f w.2 - ∫ s, f s ∂μ)
  ∫ w, A X w * A Y w ∂μ.prod μ

theorem pop2_eq {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (X Y : S → ℝ) : pop2 μ X Y = 4 * (∫ w, cprod μ X Y w ∂μ)^2 := by
  let f := cprod μ X Y
  trans ∫ w : S × S, 4 * (f w.1 * f w.2) ∂μ.prod μ
  · apply integral_congr_ae
    filter_upwards with w
    unfold f cprod
    ring
  rw [integral_const_mul, integral_prod_mul f f, sq]

def claim_37 : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure S), IsProbabilityMeasure μ →
    ∀ X Y : S → ℝ, Measurable X → Measurable Y → MemLp X 2 μ → MemLp Y 2 μ →
    let a := ∫ w, cprod μ X X w ∂μ
    let b := ∫ w, cprod μ Y Y w ∂μ
    let c := ∫ w, cprod μ X Y w ∂μ
    0 < a*b → √(pop2 μ X Y / √(pop2 μ X X * pop2 μ Y Y)) = |c/√(a*b)|

theorem prove_claim_37 : claim_37 := by
  intro S m μ h X Y mx my hX hY a b c hab
  have ha : 0 ≤ a := integral_nonneg (fun w => mul_self_nonneg _)
  have hb : 0 ≤ b := integral_nonneg (fun w => mul_self_nonneg _)
  rw [pop2_eq, pop2_eq, pop2_eq]
  exact pear_sq ha hb hab

noncomputable def gaussianV (z : ℝ) :=
  ∫ t : ℝ, ∫ s : ℝ, exp (-(t^2) - s^2 - 2*z*t*s)
def eigen2 (z r : ℝ) : Prop :=
  ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ u + z*v = r*u ∧ z*u+v = r*v

def claim_43 : Prop :=
  ∀ z : ℝ, |z| < 1 → gaussianV z = π/√(1-z^2) ∧
    (∀ r : ℝ, eigen2 z r ↔ r = 1+z ∨ r = 1-z) ∧
    ∀ l : ℝ, 0 < l → (∫ t : ℝ, exp (-l*t^2)) = √(π/l)

theorem prove_claim_43 : claim_43 := by
  intro z hz
  refine ⟨?_, ?_, fun l _ => integral_gaussian l⟩
  · have hl : 0 < 1-z^2 := by nlinarith [sq_abs z, abs_nonneg z]
    have h (t : ℝ) : (∫ s : ℝ, exp (-(t^2) - s^2 - 2*z*t*s)) = exp (-(1-z^2)*t^2) * √π := by
      have e (s : ℝ) : exp (-(t^2) - s^2 - 2*z*t*s) =
          exp (-(1-z^2)*t^2) * exp (-(1:ℝ)*(s+z*t)^2) := by
        rw [← Real.exp_add]; congr 1; ring
      simp_rw [e]
      rw [integral_const_mul, integral_add_right_eq_self (fun s : ℝ => exp (-(1:ℝ)*s^2)) (z*t),
        integral_gaussian, div_one]
    unfold gaussianV
    simp_rw [h]
    rw [integral_mul_const, integral_gaussian, Real.sqrt_div pi_pos.le,
      div_mul_eq_mul_div, Real.mul_self_sqrt pi_pos.le]
  · intro r
    constructor
    · rintro ⟨u,v,h,e,f⟩
      have k : (r-(1+z))*(r-(1-z)) = 0 := by
        rcases h with hu|hv
        · apply mul_right_cancel₀ hu
          linear_combination (1-r)*e-z*f
        · apply mul_right_cancel₀ hv
          linear_combination (1-r)*f-z*e
      simpa only [mul_eq_zero, sub_eq_zero] using k
    · rintro (rfl|rfl)
      · exact ⟨1,1,.inl one_ne_zero,by ring, by ring⟩
      exact ⟨1,-1,.inl one_ne_zero,by ring, by ring⟩

noncomputable def gaussMoment (k : ℕ) :=
  ∫ z : ℝ × ℝ, exp (-z.1^2 - z.2^2) * (z.1*z.2)^(2*k) ∂(volume.prod volume)
noncomputable def gSummand (r : ℝ) (k : ℕ) :=
  ((2:ℝ)^(2*(k+1)) - 2) / (Nat.factorial (2*(k+1)):ℝ) * r^(2*k) * gaussMoment k

theorem moment_pos (k : ℕ) : 0 < gaussMoment k := by
  let f := fun s : ℝ => s^(2*k) * exp (-(1:ℝ)*s^2)
  have hi : Integrable f := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq zero_lt_one (s := ((2*k:ℕ):ℝ)) (lt_of_lt_of_le (neg_lt_zero.mpr one_pos) (by positivity))
  have hp : 0 < ∫ s, f s := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := 1) (by unfold f; fun_prop) hi
    · intro t
      change 0 ≤ t^(2*k)*exp _
      rw [pow_mul]
      positivity
    · simp [f]
  have he (z : ℝ × ℝ) : exp (-z.1^2 - z.2^2) * (z.1*z.2)^(2*k) = f z.1 * f z.2 := by
    rw [sub_eq_add_neg, Real.exp_add, mul_pow]
    unfold f
    ring_nf
  unfold gaussMoment
  simp_rw [he]
  rw [integral_prod_mul]
  positivity

theorem gmono {r s : ℝ} (h : |r| ≤ |s|) (k : ℕ) : gSummand r k ≤ gSummand s k := by
  have hm : 2 ≤ (2:ℝ)^(2*(k+1)) := by
    simpa using pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num)
      (show 1 ≤ 2*(k+1) by omega)
  have hk : r^(2*k) ≤ s^(2*k) := by
    rw [pow_mul, pow_mul, ← sq_abs r, ← sq_abs s]
    gcongr
  unfold gSummand
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (div_nonneg (sub_nonneg.mpr hm) (by positivity))) (moment_pos k).le

theorem abs_gmono {r s x y : ℝ} (h : |r| ≤ |s|) (hr : HasSum (gSummand r) x)
    (hs : HasSum (gSummand s) y) : x ≤ y := by
  rw [← hr.tsum_eq, ← hs.tsum_eq]
  exact hr.summable.tsum_le_tsum (gmono h) hs.summable

def claim_44 : Prop :=
  ∃ G : ℝ → ℝ, (∀ r ∈ Set.Icc (-1:ℝ) 1, HasSum (gSummand r) (G r)) ∧
    MonotoneOn G (Set.Icc (-1) 1) ∧ (∀ r ∈ Set.Icc (-1:ℝ) 1, G r ≤ G 1)

theorem refute_claim_44 : ¬ claim_44 := by
  rintro ⟨G,h,m,_⟩
  have h0 : (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hn : -1/2 ∈ Set.Icc (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have mm := m hn h0 (by norm_num)
  have gt : gSummand 0 1 < gSummand (-1/2) 1 := by
    norm_num [gSummand, Nat.factorial]
    linarith [moment_pos 1]
  have e : G 0 < G (-1/2) := by
    rw [← (h _ h0).tsum_eq, ← (h _ hn).tsum_eq]
    exact (h _ h0).summable.tsum_lt_tsum (gmono (by norm_num)) gt (h _ hn).summable
  exact (not_lt_of_ge mm) e

open Matrix

abbrev MM (p q : ℕ) := Matrix (Fin p) (Fin q) ℝ

def claim_45 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (A : MM p p) (B : MM p q) (C : MM q p) (D : MM q q),
  A.det ≠ 0 → D.det ≠ 0 →
    (Matrix.fromBlocks A B C D).det / (A.det*D.det) = (D-C*A⁻¹*B).det / D.det

theorem prove_claim_45 : claim_45 := by
  intro p q hp hq A B C D ha hd
  letI := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr ha)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, mul_div_mul_left _ _ ha]

open scoped Matrix
abbrev Rows (n p : ℕ) := Fin n → Fin p → ℝ
noncomputable def displacement (X : Rows n p) (i j : Fin n) := X i - X j
-- Pairwise representation of the usual sample covariance, divisor n-1.
noncomputable def sampleM (X : Rows n p) : MM p p :=
  (2 * (n:ℝ) * ((n:ℝ)-1))⁻¹ • ∑ i, ∑ j,
    vecMulVec (displacement X i j) (displacement X i j)
noncomputable def moved (X : Rows n p) (A : MM p p) (u : Fin p → ℝ) : Rows n p :=
  fun i => A *ᵥ X i + u
noncomputable def whiteD (X : Rows n p) : Tab n :=
  fun i j => √((displacement X i j) ⬝ᵥ ((sampleM X)⁻¹ *ᵥ displacement X i j))

theorem moveDiff (X : Rows n p) (A : MM p p) (u : Fin p → ℝ) (i j) :
    displacement (moved X A u) i j = A *ᵥ displacement X i j := by
  simp [displacement, moved, Matrix.mulVec_sub]

theorem moveS (X : Rows n p) (A : MM p p) (u : Fin p → ℝ) :
    sampleM (moved X A u) = A * sampleM X * Aᵀ := by
  simp only [sampleM, moveDiff, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum,
    Finset.sum_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

theorem white_eq (X : Rows n p) (A : MM p p) (u : Fin p → ℝ) (hA : A.det ≠ 0) :
    whiteD (moved X A u) = whiteD X := by
  funext i j
  have hu := isUnit_iff_ne_zero.mpr hA
  have hv : IsUnit (Aᵀ).det := by simpa using hu
  rw [whiteD, whiteD, moveDiff, moveS, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ A⁻¹ A,
    Matrix.nonsing_inv_mul A hu, Matrix.one_mulVec]
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec A, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hv,
    Matrix.one_mulVec]

noncomputable def whiten (X : Rows n p) (R : MM p p) : Rows n p :=
  fun i => R⁻¹ *ᵥ X i

-- For translations the covariance and its positive root are unchanged.
def claim_40 : Prop :=
  (∀ p n : ℕ, 0 < p → 1 < n → ∀ (X : Rows n p) (R : MM p p) (u : Fin p → ℝ),
    R * R = sampleM X → Rᵀ = R → R.det ≠ 0 →
    (∀ t : Fin p → ℝ, t ≠ 0 → 0 < t ⬝ᵥ (R *ᵥ t)) → u ≠ 0 →
    sampleM (moved X 1 u) = sampleM X ∧ whiten (moved X 1 u) R ≠ whiten X R) ∧
  ∀ p q n : ℕ, 0 < p → 0 < q → 1 < n →
    ∀ (X : Rows n p) (Y : Rows n q), (sampleM X).det ≠ 0 → (sampleM Y).det ≠ 0 →
    ∀ (A : MM p p) (B : MM q q) (u : Fin p → ℝ) (v : Fin q → ℝ),
    A.det ≠ 0 → B.det ≠ 0 →
    whiteD (moved X A u) = whiteD X ∧ whiteD (moved Y B v) = whiteD Y ∧
    sampleR (whiteD (moved X A u)) (whiteD (moved Y B v)) = sampleR (whiteD X) (whiteD Y)

theorem prove_claim_40 : claim_40 := by
  constructor
  · intro p n hp hn X R u hsq ht hr hpos hu
    refine ⟨by simp [moveS], ?_⟩
    intro he
    let i : Fin n := ⟨0,by omega⟩
    have e := congrArg (fun v => R *ᵥ v) (congrFun he i)
    simp [whiten, moved, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hr)] at e
    exact hu e
  intro p q n hp hq hn X Y hx hy A B u v ha hb
  rw [white_eq X A u ha, white_eq Y B v hb]
  exact ⟨rfl,rfl,rfl⟩

def covRoot (X : Rows n p) (A : MM p p) : Prop :=
  A * A = sampleM X ∧ Aᵀ = A ∧ (∀ t : Fin p → ℝ, t ≠ 0 → 0 < t ⬝ᵥ (A *ᵥ t))

noncomputable def wtNew (A : MM p p) (B : MM q q) (t : Fin p → ℝ) (s : Fin q → ℝ) :=
  1 / (cd p * cd q *
    (√((A *ᵥ t) ⬝ᵥ (A *ᵥ t)))^(p+1) * (√((B *ᵥ s) ⬝ᵥ (B *ᵥ s)))^(q+1))

-- Frequencies before substitution are A t and B s.  The density of
-- the transformed weighted Lebesgue element includes this block Jacobian.
def claim_41 : Prop :=
  ∀ p q n : ℕ, 0 < p → 0 < q → 1 < n →
    ∀ (X : Rows n p) (Y : Rows n q) (A : MM p p) (B : MM q q),
    covRoot X A → covRoot Y B → A.det ≠ 0 → B.det ≠ 0 →
    ∀ (t : Fin p → ℝ) (s : Fin q → ℝ), t ≠ 0 → s ≠ 0 →
    |A.det * B.det| * wtNew A B t s = wtNew A B t s

theorem refute_claim_41 : ¬ claim_41 := by
  intro h
  let X : Rows 3 1 := ![fun _ => -2, fun _ => 0, fun _ => 2]
  let A : MM 1 1 := !![2]
  have hd : A.det = 2 := by simp [A, Matrix.det_fin_one]
  have hx : covRoot X A := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i; fin_cases j
      norm_num [sampleM, A, X, Matrix.mul_apply, Fin.sum_univ_succ,
        displacement, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.sum_apply]
    · ext i j; fin_cases i; fin_cases j; rfl
    · intro t ht
      have hz : t 0 ≠ 0 := fun hw => ht (by funext i; fin_cases i; exact hw)
      simp [A, Matrix.mulVec, dotProduct]
      nlinarith [sq_pos_of_ne_zero hz]
  let z := fun _ : Fin 1 => (1:ℝ)
  have hz : z ≠ 0 := by intro he; have hv := congrFun he 0; norm_num [z] at hv
  have pos : 0 < wtNew A A z z := by
    have hp : 0 < (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by norm_num [A,z,Matrix.mulVec,dotProduct]
    have hc := posC 1
    unfold wtNew
    positivity
  have hn : A.det ≠ 0 := hd ▸ (by norm_num)
  have bad := h 1 1 3 (by decide) (by decide) (by decide) X X A A hx hx hn hn z z hz hz
  rw [hd, abs_of_pos (by norm_num)] at bad
  linarith

inductive Pass where
  | array (cells ops : ℕ)
  | loop (count ops : ℕ)
  | reserve (cells : ℕ)

def Pass.time : Pass → ℕ
  | .array m c => m*c
  | .loop n c => n*c
  | .reserve _ => 0
def Pass.space : Pass → ℕ
  | .array m _ => m
  | .loop _ _ => 0
  | .reserve m => m

-- Each coordinate costs subtraction, squaring, accumulation. One square root per pair.
-- Row and column sums, then the grand mean of the row means, then double centering.
def planOne (n p : ℕ) : List Pass :=
  [.array (n*n) (3*p+1), .array n (n+1), .array n (n+1),
   .array 1 (n+1), .array (n*n) 3]

def plan (n p q : ℕ) : List Pass :=
  [.reserve (n*(p+q)+8)] ++ planOne n p ++ planOne n q ++
  [.loop (n*n) 2, .loop 1 1]

noncomputable def rowsDC (a : Tab n) :=
  let row := fun i => avg (a i)
  let col := fun j => avg (fun k => a k j)
  let all := avg row
  fun i j => a i j - row i - col j + all

noncomputable def dense (X : Fin n → Vec p) (Y : Fin n → Vec q) :=
  let A := rowsDC (distTab X)
  let B := rowsDC (distTab Y)
  (∑ i, ∑ j, A i j * B i j) / (n:ℝ)

def claim_46 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∃ K N : ℕ, 0 < K ∧ 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ((plan n p q).map Pass.time).sum ≤ K * n^2 ∧
    ((plan n p q).map Pass.space).sum ≤ K * n^2 ∧
    ∀ X : Fin n → Vec p, ∀ Y : Fin n → Vec q, dense X Y = n*emp (distTab X) (distTab Y)

theorem prove_claim_46 : claim_46 := by
  intro p q hp hq
  refine ⟨3*p+3*q+40,1,by omega,by decide,?_⟩
  intro n hn
  have h1 : n ≤ n*n := Nat.le_mul_of_pos_right _ hn
  have h2 : n*p ≤ n*n*p := Nat.mul_le_mul_right p h1
  have h3 : n*q ≤ n*n*q := Nat.mul_le_mul_right q h1
  refine ⟨?_,?_,?_⟩
  · simp only [plan, planOne, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Pass.time]
    nlinarith
  · simp only [plan, planOne, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Pass.space]
    nlinarith
  · intro X Y
    have h : (n:ℝ) ≠ 0 := by positivity
    simp only [dense, rowsDC, emp, rawProd, dc, mean2, avg, ← Finset.sum_div]
    field_simp
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring

def repData : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(25,400,3148,1612,1220),(30,366,3097,1636,1224),(35,342,3102,1618,1213),
   (50,300,2904,1639,1166),(70,271,2662,1590,1200),(100,250,2433,1560,1176)]

def claim_47 : Prop :=
  ∀ row ∈ repData,
    row.2.1 = 200 + 5000 / row.1 ∧
    1000 < row.2.2.1 ∧ 1000 < row.2.2.2.1 ∧ 1000 < row.2.2.2.2

theorem prove_claim_47 : claim_47 := by
  intro row
  simp only [repData, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem truncBound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (h : Integrable f μ) (hf : ∀ x, 0 ≤ f x) {a b c d s : Set Ω}
    (ma : MeasurableSet a) (mb : MeasurableSet b) (mc : MeasurableSet c)
    (md : MeasurableSet d) (ms : MeasurableSet s)
    (cover : ∀ x, x ∈ s ∨ x ∈ a ∨ x ∈ b ∨ x ∈ c ∨ x ∈ d) :
    |(∫ x in s, f x ∂μ) - ∫ x, f x ∂μ| ≤
      (∫ x in a, f x ∂μ) + (∫ x in b, f x ∂μ) +
      (∫ x in c, f x ∂μ) + (∫ x in d, f x ∂μ) := by
  rw [abs_sub_comm, ← setIntegral_compl ms h,
    abs_of_nonneg (integral_nonneg hf), ← integral_indicator ms.compl,
    ← integral_indicator ma, ← integral_indicator mb, ← integral_indicator mc, ← integral_indicator md]
  have ha := h.indicator ma
  have hb := h.indicator mb
  have hc := h.indicator mc
  have hd := h.indicator md
  rw [← integral_add' ha hb, ← integral_add' (ha.add hb) hc, ← integral_add' ((ha.add hb).add hc) hd]
  apply integral_mono (h.indicator ms.compl) (((ha.add hb).add hc).add hd)
  intro x
  have hk (B : Set Ω) : 0 ≤ B.indicator f x := Set.indicator_nonneg (fun y _ => hf y) _
  have hk' (B : Set Ω) : B.indicator f x ≤ f x := by
    by_cases hw : x ∈ B
    · exact le_of_eq (Set.indicator_of_mem hw f)
    simpa [hw] using hf x
  simp only [Pi.add_apply]
  have A := hk a
  have B := hk b
  have C := hk c
  have D := hk d
  have E := hk' sᶜ
  rcases cover x with hs|hx|hx|hx|hx
  · rw [Set.indicator_of_notMem (show x ∉ sᶜ from fun h' => h' hs)]; linarith
  all_goals rw [Set.indicator_of_mem hx]; linarith

def claim_48 : Prop :=
  ∀ p q n : ℕ, 0 < p → 0 < q → 0 < n → ∀ X : Fin n → Vec p, ∀ Y : Fin n → Vec q,
  ∀ δ : ℝ, 0 < δ →
    let T := fun s : Set (Vec p × Vec q) => ∫ z in s, epower X Y z ∂(volume.prod volume)
    |T ((shell p δ) ×ˢ (shell q δ)) - emp (distTab X) (distTab Y)| ≤
      T {z | ‖z.1‖ < δ} + T {z | 1/δ < ‖z.1‖} + T {z | ‖z.2‖ < δ} + T {z | 1/δ < ‖z.2‖}

theorem prove_claim_48 : claim_48 := by
  intro p q n hp hq hn X Y δ hd T
  obtain ⟨hi,_,he,_⟩ := prove_claim_2 p q n hp hq hn X Y
  rw [he]
  unfold T empiricalNorm
  refine truncBound hi (fun z => div_nonneg
    (mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nn _) (inv_nn _)))
    (mul_nonneg (posC p).le (posC q).le)) (measurableSet_lt (by fun_prop) measurable_const)
    (measurableSet_lt measurable_const (by fun_prop)) (measurableSet_lt (by fun_prop) measurable_const)
    (measurableSet_lt measurable_const (by fun_prop)) ((shell_meas _).prod (shell_meas _)) ?_
  intro z
  simp only [Set.mem_prod, shell, Set.mem_setOf_eq]
  by_cases h : δ ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 1/δ
  · by_cases h' : δ ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ 1/δ
    · exact Or.inl ⟨h,h'⟩
    · push Not at h'
      exact .inr (.inr (.inr (or_iff_not_imp_left.mpr fun hh => h' (not_lt.mp hh))))
  push Not at h
  exact .inr (or_iff_not_imp_left.mpr fun hh => .inl (h (not_lt.mp hh)))

theorem boundedPhase (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Vec p}
    (hX : Measurable X) (t : Vec p) :
    MemLp (fun w => ph (X w) t) 2 μ := by
  exact MemLp.of_bound (by unfold ph; fun_prop) 1 (.of_forall fun w => (char_norm _).le)

noncomputable def rot (μ : Measure Ω) (X : Ω → Vec p) (t : Vec p) (w : Ω) :=
  ph (X w) t - fc μ X t

theorem rotLp (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Vec p}
    (hX : Measurable X) (t : Vec p) : MemLp (rot μ X t) 2 μ :=
  (boundedPhase μ hX t).sub (memLp_const _)

theorem rotV (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Vec p}
    (hX : Measurable X) (t : Vec p) :
    (∫ w, ‖rot μ X t w‖^2 ∂μ) = 1-‖fc μ X t‖^2 := by
  let f (w) := ph (X w) t
  let c := fc μ X t
  have hi : Integrable f μ := (boundedPhase μ hX t).integrable (by norm_num)
  have hv (w) : ‖rot μ X t w‖^2 =
      (1 + ‖c‖^2) - 2*RCLike.re (f w * conj c) := by
    change ‖f w - c‖^2 = _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, show ‖f w‖ = 1 from char_norm _, one_pow]
    rfl
  simp_rw [hv]
  have hg := (hi.mul_const (conj c))
  rw [integral_sub (integrable_const _) (hg.re.const_mul _), integral_const_mul,
    integral_re hg, integral_mul_const, show (∫ w, f w ∂μ) = c from rfl, Complex.mul_conj,
    show RCLike.re (↑(Complex.normSq c):ℂ) = Complex.normSq c by rfl, Complex.normSq_eq_norm_sq]
  simp [c]
  ring

theorem rotJoint (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Vec p} {Y : Ω → Vec q}
    (hX : Measurable X) (hY : Measurable Y) (t : Vec p) (s : Vec q) :
    (∫ w, rot μ X t w * rot μ Y s w ∂μ) = gap μ X Y (t,s) := by
  have ht := boundedPhase μ hX t
  have hs := boundedPhase μ hY s
  have hi := ht.integrable (by norm_num)
  have hj := hs.integrable (by norm_num)
  have hk : Integrable (fun w => ph (X w) t * ph (Y w) s) μ := ht.integrable_mul hs
  simp only [rot, sub_mul, mul_sub]
  have ha : Integrable (fun w => ph (X w) t * ph (Y w) s - fc μ X t * ph (Y w) s) μ :=
    hk.sub (hj.const_mul _)
  have hb : Integrable (fun w => ph (X w) t * fc μ Y s - fc μ X t * fc μ Y s) μ :=
    (hi.mul_const _).sub (integrable_const _)
  rw [integral_sub ha hb,
    integral_sub hk (hj.const_mul _), integral_sub (hi.mul_const _) (integrable_const _),
    integral_mul_const, integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul, gap, joint, fc]
  ring

theorem gapCS (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Vec p} {Y : Ω → Vec q}
    (hX : Measurable X) (hY : Measurable Y) (t : Vec p) (s : Vec q) :
    ‖gap μ X Y (t,s)‖^2 ≤ (1-‖fc μ X t‖^2)*(1-‖fc μ Y s‖^2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (μ := μ) (f := fun w => ‖rot μ X t w‖) (g := fun w => ‖rot μ Y s w‖)
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
    (by simpa using (rotLp μ hX t).norm) (by simpa using (rotLp μ hY s).norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  rw [← rotJoint μ hX hY, ← rotV μ hX, ← rotV μ hY]
  have b := norm_integral_le_integral_norm (μ := μ) (fun w => rot μ X t w * rot μ Y s w)
  simp only [norm_mul] at b
  refine (pow_le_pow_left₀ (norm_nonneg _) (b.trans h) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

theorem cosMean (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Vec p}
    (hX : Measurable X) (t : Vec p) :
    (∫ z, diffCos (X z.1 - X z.2) t ∂μ.prod μ) = 1 - ‖fc μ X t‖^2 := by
  let f := fun w => ph (X w) t
  let g := fun z : Ω × Ω => f z.1 * conj (f z.2)
  have hg : Integrable g (μ.prod μ) := by
    refine (integrable_const (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable; unfold g f ph; fun_prop) ?_
    filter_upwards with z
    simp only [g, norm_mul, RCLike.norm_conj, show ∀ w, ‖f w‖ = 1 from fun w => char_norm _,
      mul_one, le_refl]
  have e (z : Ω × Ω) : diffCos (X z.1 - X z.2) t = 1 - RCLike.re (g z) := by
    rw [diffCos, inner_sub_left, ← char_real, char_diff]; rfl
  simp_rw [e]
  rw [integral_sub (integrable_const _) hg.re, integral_re hg]
  unfold g
  rw [integral_prod_mul f (fun w => conj (f w)), integral_conj, Complex.mul_conj,
    show RCLike.re (↑(Complex.normSq (∫ w, f w ∂μ)):ℂ) = Complex.normSq (∫ w, f w ∂μ) by rfl,
    Complex.normSq_eq_norm_sq]
  simp [f, fc]

noncomputable def mg (μ : Measure Ω) (X : Ω → Vec p) (t : Vec p) :=
  (1 - ‖fc μ X t‖^2)*invK t / cd p

noncomputable def meanD (μ : Measure Ω) (X : Ω → Vec p) :=
  ∫ z, ‖X z.1 - X z.2‖ ∂μ.prod μ

noncomputable def hhD (X : Ω → Vec p) (z : Ω × Ω) (t : Vec p) :=
  sing 1 (X z.1-X z.2) t / cd p

noncomputable def meanH (μ : Measure Ω) (X : Ω → Vec p) :=
  ∫ z, (∫ t, hhD X z t) ∂μ.prod μ

theorem mgEval (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Vec p}
    (hp : 0 < p) (hX : Measurable X) (hi : Integrable X μ) :
    Integrable (mg μ X) ∧ (∫ t, mg μ X t) = meanH μ X ∧ meanH μ X = meanD μ X ∧
      Integrable (fun z => ‖X z.1 - X z.2‖) (μ.prod μ) := by
  have hd : Integrable (fun z => ‖X z.1 - X z.2‖) (μ.prod μ) :=
    ((hi.comp_fst μ).sub (hi.comp_snd μ)).norm
  have hx (z : Ω × Ω) : (∫ t, hhD X z t) = ‖X z.1 - X z.2‖ := by
    simp only [hhD, integral_div, (simpSing zero_lt_one (by norm_num) _).2,
      Real.rpow_one, prove_claim_17 p hp, mul_div_cancel_left₀ _ (posC p).ne']
  have pr : Integrable (Function.uncurry (hhD X)) ((μ.prod μ).prod volume) := by
    apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable; unfold Function.uncurry hhD sing diffCos; fun_prop)).mpr
    constructor
    · filter_upwards with z
      exact (simpSing zero_lt_one (by norm_num) (X z.1-X z.2)).1.div_const _
    · apply hd.congr
      filter_upwards with z
      change ‖X z.1 - X z.2‖ = ∫ t, ‖hhD X z t‖
      rw [← hx]
      apply integral_congr_ae
      filter_upwards with t
      rw [hhD, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (ss_nn _ _ _) (posC p).le)]
  have ht (t : Vec p) : (∫ z, hhD X z t ∂μ.prod μ) = mg μ X t := by
    have e (z : Ω × Ω) : hhD X z t = diffCos (X z.1 - X z.2) t * invK t / cd p := by
      simp [hhD, sing, invK, div_eq_mul_inv]
    simp_rw [e, integral_div, integral_mul_const, cosMean μ hX]
    rfl
  refine ⟨pr.integral_prod_right.congr (.of_forall ht), ?_, ?_, hd⟩
  · unfold meanH
    rw [integral_integral_swap pr]
    simp_rw [ht]
  · simp only [meanH, meanD, hx]

noncomputable def powerD (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q) (z : Pairs p q) :=
  ‖gap μ X Y z‖^2 * (invK z.1 * invK z.2) / (cd p * cd q)

noncomputable def popV2 (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q) :=
  ∫ z, powerD μ X Y z

def claim_18 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q),
    Measurable X → Measurable Y → Integrable X μ → Integrable Y μ →
    Integrable (powerD μ X Y) ∧ Integrable (mg μ X) ∧ Integrable (mg μ Y) ∧
    popV2 μ X Y ≤ (∫ t, mg μ X t) * (∫ s, mg μ Y s) ∧
    (∫ t, mg μ X t) * (∫ s, mg μ Y s) = meanH μ X * meanH μ Y ∧
    meanH μ X * meanH μ Y = meanD μ X * meanD μ Y ∧
    Integrable (fun z => ‖X z.1-X z.2‖) (μ.prod μ) ∧
    Integrable (fun z => ‖Y z.1-Y z.2‖) (μ.prod μ)

theorem prove_claim_18 : claim_18 := by
  intro p q hp hq Ω m μ pr X Y hX hY hi hj
  obtain ⟨ht,et,dt,it⟩ := mgEval μ hp hX hi
  obtain ⟨hs,es,ds,is'⟩ := mgEval μ hq hY hj
  have e (z : Pairs p q) : powerD μ X Y z ≤ mg μ X z.1 * mg μ Y z.2 := by
    unfold powerD mg
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (gapCS μ hX hY z.1 z.2)
        (mul_nonneg (inv_nn _) (inv_nn _))) (mul_pos (posC p) (posC q)).le).trans ?_
    exact le_of_eq (by rw [div_mul_div_comm]; ring)
  have hpw : Integrable (powerD μ X Y) := by
    refine (ht.mul_prod hs).mono' ?_ (.of_forall fun z => ?_)
    · have hc := gap_cont μ hX hY
      apply Measurable.aestronglyMeasurable
      unfold powerD invK
      fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ powerD μ X Y z from
        div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nn _) (inv_nn _)))
          (mul_pos (posC p) (posC q)).le)]
      exact e z
  refine ⟨hpw, ht, hs, ?_, by rw [et, es], by rw [dt, ds], it, is'⟩
  exact (integral_mono hpw (ht.mul_prod hs) e).trans_eq (integral_prod_mul _ _)

noncomputable def invA (a : ℝ) (t : Vec p) := 1 / ‖t‖ ^ ((p:ℝ) + a)
noncomputable def mgA (a : ℝ) (μ : Measure Ω) (X : Ω → Vec p) (t : Vec p) :=
  (1 - ‖fc μ X t‖^2)*invA a t / dalpha p a
noncomputable def hhA (a : ℝ) (X : Ω → Vec p) (z : Ω × Ω) (t : Vec p) :=
  sing a (X z.1-X z.2) t / dalpha p a

theorem mgAInt (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Vec p}
    {a : ℝ} (ha : 0 < a) (hb : a < 2)
    (hX : Measurable X) (hi : Integrable (fun w => ‖X w‖^a) μ) :
    Integrable (mgA a μ X) := by
  have hd : Integrable (fun z => ‖X z.1 - X z.2‖^a) (μ.prod μ) := by
    refine (((hi.comp_fst μ).add (hi.comp_snd μ)).const_mul ((2:ℝ)^a)).mono'
      (by apply Measurable.aestronglyMeasurable; fun_prop) (.of_forall fun z => ?_)
    change ‖‖X z.1-X z.2‖^a‖ ≤ (2:ℝ)^a * (‖X z.1‖^a + ‖X z.2‖^a)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖X z.1-X z.2‖^a)]
    have h := norm_sub_le (X z.1) (X z.2)
    rcases le_total ‖X z.1‖ ‖X z.2‖ with hz|hz
    · refine (Real.rpow_le_rpow (norm_nonneg _) (show ‖X z.1-X z.2‖ ≤ 2*‖X z.2‖ by linarith) ha.le).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · refine (Real.rpow_le_rpow (norm_nonneg _) (show ‖X z.1-X z.2‖ ≤ 2*‖X z.1‖ by linarith) ha.le).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hx (z : Ω × Ω) : (∫ t, hhA a X z t) = ‖X z.1 - X z.2‖^a := by
    simp only [hhA, integral_div, (simpSing ha hb _).2, mul_div_cancel_left₀ _ (posD ha hb p).ne']
  have pr : Integrable (Function.uncurry (hhA a X)) ((μ.prod μ).prod volume) := by
    apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable; unfold Function.uncurry hhA sing diffCos; fun_prop)).mpr
    constructor
    · filter_upwards with z
      exact (simpSing ha hb (X z.1-X z.2)).1.div_const _
    · apply hd.congr
      filter_upwards with z
      change ‖X z.1 - X z.2‖^a = ∫ t, ‖hhA a X z t‖
      rw [← hx]
      apply integral_congr_ae
      filter_upwards with t
      rw [hhA, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (ss_nn _ _ _) (posD ha hb p).le)]
  have ht (t : Vec p) : (∫ z, hhA a X z t ∂μ.prod μ) = mgA a μ X t := by
    have e (z : Ω × Ω) : hhA a X z t = diffCos (X z.1 - X z.2) t * invA a t / dalpha p a := by
      simp [hhA, sing, invA, div_eq_mul_inv]
    simp_rw [e, integral_div, integral_mul_const, cosMean μ hX]
    rfl
  exact pr.integral_prod_right.congr (.of_forall ht)

noncomputable def weightA (a : ℝ) (z : Pairs p q) :=
  invA a z.1 * invA a z.2 / (dalpha p a * dalpha q a)

noncomputable def powA (a : ℝ) (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q) (z : Pairs p q) :=
  ‖gap μ X Y z‖^2 * weightA a z

theorem powAInt (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Vec p} {Y : Ω → Vec q}
    {a : ℝ} (ha : 0 < a) (hb : a < 2)
    (hX : Measurable X) (hY : Measurable Y) (hi : Integrable (fun w => ‖X w‖^a) μ)
    (hj : Integrable (fun w => ‖Y w‖^a) μ) : Integrable (powA a μ X Y) := by
  have ht := mgAInt μ ha hb hX hi
  have hs := mgAInt μ ha hb hY hj
  have hn (d : ℕ) (t : Vec d) : 0 ≤ invA a t := by unfold invA; positivity
  have e (z : Pairs p q) : powA a μ X Y z ≤ mgA a μ X z.1 * mgA a μ Y z.2 := by
    unfold powA weightA mgA
    rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (gapCS μ hX hY z.1 z.2)
        (mul_nonneg (hn _ _) (hn _ _))) (mul_pos (posD ha hb p) (posD ha hb q)).le).trans ?_
    exact le_of_eq (by rw [div_mul_div_comm]; ring)
  have hpw : Integrable (powA a μ X Y) := by
    refine (ht.mul_prod hs).mono' ?_ (.of_forall fun z => ?_)
    · have hc := gap_cont μ hX hY
      apply Measurable.aestronglyMeasurable
      unfold powA weightA invA
      fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ powA a μ X Y z from
        mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (hn _ _) (hn _ _))
          (mul_pos (posD ha hb p) (posD ha hb q)).le))]
      exact e z
  exact hpw

open ProbabilityTheory
noncomputable def boundedMap (x : Vec d) := (1+‖x‖)⁻¹ • x
noncomputable def expandMap (x : Vec d) := (1-‖x‖)⁻¹ • x

theorem resize (x : Vec d) : ‖boundedMap x‖ < 1 ∧ expandMap (boundedMap x) = x := by
  have h : 0 < 1 + ‖x‖ := by positivity
  have e : ‖boundedMap x‖ = ‖x‖ / (1 + ‖x‖) := by
    rw [boundedMap, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_eq_div]
  constructor
  · rw [e, div_lt_iff₀ h]
    linarith
  rw [expandMap, e, boundedMap, smul_smul, show 1 - ‖x‖ / (1 + ‖x‖) = (1 + ‖x‖)⁻¹ by
    field_simp; ring, inv_inv, mul_inv_cancel₀ h.ne', one_smul]

def claim_19 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
  IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q), Measurable X → Measurable Y →
    (∀ a : ℝ, 0 < a → a < 1 → Integrable (fun w => ‖X w‖^a) μ →
     Integrable (fun w => ‖Y w‖^a) μ →
     Integrable (powA a μ X Y) ∧ Integrable (powA a μ X X) ∧ Integrable (powA a μ Y Y)) ∧
    ∃ (f : Vec p → Vec p) (g : Vec q → Vec q), Measurable f ∧ Measurable g ∧
      (∀ x, ‖f x‖ < 1) ∧ (∀ y, ‖g y‖ < 1) ∧ (IndepFun (f ∘ X) (g ∘ Y) μ ↔ IndepFun X Y μ)

theorem prove_claim_19 : claim_19 := by
  intro p q hp hq Ω m μ hμ X Y hX hY
  constructor
  · intro a ha h1 hx hy
    have h2 : a < 2 := by linarith
    exact ⟨powAInt μ ha h2 hX hY hx hy, powAInt μ ha h2 hX hX hx hx, powAInt μ ha h2 hY hY hy hy⟩
  have hb (d : ℕ) : Measurable (@boundedMap d) := by unfold boundedMap; fun_prop
  have he (d : ℕ) : Measurable (@expandMap d) := by unfold expandMap; fun_prop
  refine ⟨_, _, hb p, hb q, fun _ => (resize _).1, fun _ => (resize _).1, ?_, fun h => h.comp (hb _) (hb _)⟩
  intro h
  simpa only [Function.comp_def, (show ∀ d, ∀ u : Vec d, expandMap (boundedMap u) = u from
    fun _ u => (resize u).2)] using h.comp (he p) (he q)

variable {S : Type} [MeasurableSpace S]

noncomputable def popR2 (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q) :=
  if 0 < popV2 μ X X * popV2 μ Y Y then popV2 μ X Y / √(popV2 μ X X * popV2 μ Y Y) else 0

noncomputable def dv (μ : Measure Ω) (X : Ω → Vec p) := √(popV2 μ X X)

def paired (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q)
    (ν : Measure S) (Z : ℕ → S → Pairs p q) : Prop :=
  iIndepFun Z ν ∧ ∀ i, Measurable (Z i) ∧ ν.map (Z i) = μ.map (fun w => (X w,Y w))

def obsL (Z : ℕ → S → Pairs p q) (u : S) (n : ℕ) (i : Fin n) := (Z i.val u).1
def obsR (Z : ℕ → S → Pairs p q) (u : S) (n : ℕ) (i : Fin n) := (Z i.val u).2

noncomputable def vn2 (Z : ℕ → S → Pairs p q) (n : ℕ) (u : S) :=
  emp (distTab (obsL Z u n)) (distTab (obsR Z u n))
noncomputable def s2n (Z : ℕ → S → Pairs p q) (n : ℕ) (u : S) :=
  secondS (distTab (obsL Z u n)) (distTab (obsR Z u n))

def claim_3 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q),
    Measurable X → Measurable Y → Integrable X μ → Integrable Y μ →
    ∀ (S : Type) [MeasurableSpace S] (ν : Measure S), IsProbabilityMeasure ν →
    ∀ Z : ℕ → S → Pairs p q, paired μ X Y ν Z →
      ∀ᵐ u ∂ν, Tendsto (fun n => √(vn2 Z n u)) atTop (𝓝 (√(popV2 μ X Y)))

def claim_4 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q),
    Measurable X → Measurable Y → Integrable X μ → Integrable Y μ →
    ∀ (S : Type) [MeasurableSpace S] (ν : Measure S), IsProbabilityMeasure ν →
    ∀ Z : ℕ → S → Pairs p q, paired μ X Y ν Z →
      ∀ᵐ u ∂ν, Tendsto (fun n => scaled (distTab (obsL Z u n)) (distTab (obsR Z u n)))
        atTop (𝓝 (popR2 μ X Y))

abbrev JoinSpace (p q : ℕ) := WithLp 2 (Vec p × Vec q)

def claim_5 : Prop :=
  (
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q),
    Measurable X → Measurable Y → Integrable X μ → Integrable Y μ →
    let R := √(popR2 μ X Y)
    0 ≤ R ∧ R ≤ 1 ∧ (R = 0 ↔ IndepFun X Y μ)) ∧
  (∀ p q n : ℕ, 0 < p → 0 < q → 0 < n → ∀ (X : Fin n → Vec p) (Y : Fin n → Vec q),
    let R := sampleR (distTab X) (distTab Y)
    0 ≤ R ∧ R ≤ 1 ∧ (R = 1 →
      ∃ (a : JoinSpace p q) (b : ℝ) (C : JoinSpace p q ≃ₗᵢ[ℝ] JoinSpace p q), b ≠ 0 ∧
        ∀ i, WithLp.toLp 2 ((0:Vec p),Y i) = a + b • C (WithLp.toLp 2 (X i, (0:Vec q)))))

def claim_6 : Prop :=
  ∀ p : ℕ, 0 < p → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ X : Ω → Vec p, Measurable X → Integrable X μ →
    (dv μ X = 0 → ∀ᵐ w ∂μ, X w = ∫ v, X v ∂μ) ∧
    (∀ (a : Vec p) (b : ℝ) (C : Vec p ≃ₗᵢ[ℝ] Vec p),
      dv μ (fun w => a + b • C (X w)) = |b| * dv μ X) ∧
    (∀ Y : Ω → Vec p, Measurable Y → Integrable Y μ → IndepFun X Y μ →
      dv μ (X+Y) ≤ dv μ X + dv μ Y)

def claim_31 : Prop :=
  ∀ p : ℕ, 0 < p → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ X Y : Ω → Vec p, Measurable X → Measurable Y →
    Integrable X μ → Integrable Y μ → IndepFun X Y μ →
    let z := ∀ t s : Vec p, gap μ X X (t,s) * gap μ Y Y (t,s) = 0
    (dv μ (X+Y) = dv μ X + dv μ Y ↔ z) ∧
    (z ↔ (∃ a, ∀ᵐ w ∂μ, X w = a) ∨ (∃ b, ∀ᵐ w ∂μ, Y w = b))

variable {T : Type} [MeasurableSpace T]

def lawLim (ν : Measure S) (A : ℕ → S → ℝ) (τ : Measure T) (B : T → ℝ) : Prop :=
  (∀ n, 0 < n → AEMeasurable (A n) ν) ∧ AEMeasurable B τ ∧
  ∀ f : ℝ → ℝ, Continuous f → (∃ c : ℝ, ∀ x, |f x| ≤ c) →
    Tendsto (fun n => ∫ w, f (A n w) ∂ν) atTop (𝓝 (∫ w, f (B w) ∂τ))

noncomputable def procCov (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q)
    (z u : Pairs p q) :=
  (fc μ X (z.1-u.1) - fc μ X z.1 * conj (fc μ X u.1)) *
  (fc μ Y (z.2-u.2) - fc μ Y z.2 * conj (fc μ Y u.2))

noncomputable def obsProcess (Z : ℕ → S → Pairs p q) (n : ℕ) (z : Pairs p q) (w : S) :=
  (√(n:ℝ):ℂ) * eXi (obsL Z w n) (obsR Z w n) z

def claim_32 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q),
    Measurable X → Measurable Y → Integrable X μ → Integrable Y μ →
    IndepFun X Y μ →
    ∀ (S : Type) [MeasurableSpace S] (ν : Measure S), IsProbabilityMeasure ν →
    ∀ Z : ℕ → S → Pairs p q, paired μ X Y ν Z →
    ∀ n : ℕ, 0 < n → ∀ z u : Pairs p q,
    let H := obsProcess Z n
    let d := (((n:ℝ)-1)/n)*(1-‖fc μ X z.1‖^2)*(1-‖fc μ Y z.2‖^2)
    (∫ w, H z w ∂ν) = 0 ∧
    (∫ w, H z w * conj (H u w) ∂ν) = ((n:ℂ)-1)/n * procCov μ X Y z u ∧
    (∫ w, ‖H z w‖^2 ∂ν) = d ∧ d ≤ 1

def gaussLimit (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q)
    (ν : Measure S) (A : ℕ → S → ℝ) (wt : Pairs p q → ℝ) : Prop :=
  ∃ (T : Type) (_ : MeasurableSpace T) (τ : Measure T)
    (ζ : Pairs p q → T → ℂ), IsProbabilityMeasure τ ∧ IsGaussianProcess ζ τ ∧
    (∀ z, (∫ w, ζ z w ∂τ) = 0) ∧
    (∀ z u, (∫ w, ζ z w * conj (ζ u w) ∂τ) = procCov μ X Y z u) ∧
    (∀ᵐ w ∂τ, Integrable (fun z => ‖ζ z w‖^2 * wt z)) ∧
    lawLim ν A τ (fun w => ∫ z, ‖ζ z w‖^2 * wt z)

def claim_7 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q),
    Measurable X → Measurable Y → Integrable X μ → Integrable Y μ →
    IndepFun X Y μ →
    ∀ (S : Type) [MeasurableSpace S] (ν : Measure S), IsProbabilityMeasure ν →
    ∀ Z : ℕ → S → Pairs p q, paired μ X Y ν Z →
    gaussLimit μ X Y ν (fun n w => (n:ℝ) * vn2 Z n w)
      (fun z => invK z.1 * invK z.2 / (cd p * cd q))

noncomputable def ratioTest (Z : ℕ → S → Pairs p q) (n : ℕ) (w : S) :=
  (n:ℝ)*vn2 Z n w / s2n Z n w

def quadLimit (ν : Measure S) (A : ℕ → S → ℝ) : Prop :=
  ∃ (T : Type) (_ : MeasurableSpace T) (τ : Measure T)
    (Z : ℕ → T → ℝ) (l : ℕ → ℝ) (Q : T → ℝ), IsProbabilityMeasure τ ∧
    iIndepFun Z τ ∧ (∀ j, Measurable (Z j) ∧ τ.map (Z j) = gaussianReal 0 1 ∧ 0 ≤ l j) ∧
    (∀ᵐ w ∂τ, HasSum (fun j => l j * (Z j w)^2) (Q w)) ∧
    (∫ w, Q w ∂τ) = 1 ∧ lawLim ν A τ Q

def powerOne (ν : Measure S) (A : ℕ → S → ℝ) : Prop :=
  ∀ c : ℝ, Tendsto (fun n => ν.real {w | c < A n w}) atTop (𝓝 1)

def claim_8 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q),
    Measurable X → Measurable Y → Integrable X μ → Integrable Y μ →
    0 < meanD μ X * meanD μ Y →
    ∀ (S : Type) [MeasurableSpace S] (ν : Measure S), IsProbabilityMeasure ν →
    ∀ Z : ℕ → S → Pairs p q, paired μ X Y ν Z →
    Tendsto (fun n => ν.real {w | s2n Z n w = 0}) atTop (𝓝 0) ∧
    (IndepFun X Y μ → quadLimit ν (ratioTest Z)) ∧
    (¬ IndepFun X Y μ → powerOne ν (ratioTest Z))

noncomputable def levels (ν : Measure S) (Z : ℕ → S → Pairs p q) (t : ℝ) (n : ℕ) :=
  ν.real {w | t^2 < ratioTest Z n w}

def nullLimits (t : ℝ) : Set ℝ := {r |
  ∃ (p q : ℕ) (_ : 0 < p) (_ : 0 < q) (Ω : Type) (_ : MeasurableSpace Ω)
    (μ : Measure Ω) (X : Ω → Vec p) (Y : Ω → Vec q)
    (S : Type) (_ : MeasurableSpace S) (ν : Measure S) (Z : ℕ → S → Pairs p q),
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ Measurable X ∧ Measurable Y ∧
    Integrable X μ ∧ Integrable Y μ ∧ 0 < meanD μ X * meanD μ Y ∧
    √(popV2 μ X Y) = 0 ∧ paired μ X Y ν Z ∧ Tendsto (levels ν Z t) atTop (𝓝 r)}

def claim_9 : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 0.215 →
    ∃ t : ℝ, 0 ≤ t ∧ (gaussianReal 0 1).real (Set.Iic t) = 1-a/2 ∧
    (
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q),
    Measurable X → Measurable Y → Integrable X μ → Integrable Y μ →
    0 < meanD μ X * meanD μ Y → IndepFun X Y μ →
    ∀ (S : Type) [MeasurableSpace S] (ν : Measure S), IsProbabilityMeasure ν →
    ∀ Z : ℕ → S → Pairs p q, paired μ X Y ν Z →
    (∃ r ≤ a, Tendsto (levels ν Z t) atTop (𝓝 r)) ∧
    (∃ r ≤ a, Tendsto (fun n => ν.real {w | t ≤ √(ratioTest Z n w)}) atTop (𝓝 r))) ∧
    IsLUB (nullLimits t) a

def claim_34 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q),
    Measurable X → Measurable Y → MemLp X 2 μ → MemLp Y 2 μ →
    let L := fun z : Ω × Ω => dist (X z.1) (X z.2) * dist (Y z.1) (Y z.2)
    let M := fun z : Ω × Ω × Ω => dist (X z.1) (X z.2.1) * dist (Y z.1) (Y z.2.2)
    Integrable (fun w => ‖X w‖ * ‖Y w‖) μ ∧ Integrable L (μ.prod μ) ∧
    Integrable M (μ.prod (μ.prod μ)) ∧
    popV2 μ X Y = (∫ z, L z ∂μ.prod μ) + meanD μ X * meanD μ Y -
       2 * (∫ z, M z ∂μ.prod (μ.prod μ))

def claim_39 : Prop :=
  (
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q),
    Measurable X → Measurable Y → Integrable X μ → Integrable Y μ →
    ∀ (a : Vec p) (b : Vec q) (c d : ℝ)
      (C : Vec p ≃ₗᵢ[ℝ] Vec p) (D : Vec q ≃ₗᵢ[ℝ] Vec q),
      c ≠ 0 → d ≠ 0 →
      √(popR2 μ (fun w => a + c • C (X w)) (fun w => b + d • D (Y w))) = √(popR2 μ X Y)) ∧
  (∃ (p q : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (X : Ω → Vec p) (Y : Ω → Vec q) (a : Vec p) (b : Vec q)
      (C : Vec p ≃ₗ[ℝ] Vec p) (D : Vec q ≃ₗ[ℝ] Vec q),
      0 < p ∧ 0 < q ∧ IsProbabilityMeasure μ ∧ Measurable X ∧ Measurable Y ∧
      Integrable X μ ∧ Integrable Y μ ∧
      √(popR2 μ (fun w => a + C (X w)) (fun w => b + D (Y w))) ≠ √(popR2 μ X Y))

noncomputable def bivarF (r : ℝ) (z : ℝ × ℝ) :=
  (exp (-(z.1^2+z.2^2)/2 - r*z.1*z.2) - exp (-z.1^2/2)*exp (-z.2^2/2))^2 /
    (z.1^2*z.2^2)

noncomputable def corrGauss2 (r : ℝ) := (∫ z, bivarF r z) / (∫ z, bivarF 1 z)

def claim_10 : Prop :=
  let K := 1+π/3-√3
  let L := 1/(2*√K)
  let f := fun r : ℝ => √(corrGauss2 r) / |r|
  (∀ r : ℝ, |r| ≤ 1 → Integrable (bivarF r) ∧ 0 < (∫ z, bivarF 1 z) ∧
    √(corrGauss2 r) ≤ |r| ∧
    corrGauss2 r = (r*arcsin r + √(1-r^2) - r*arcsin (r/2) - √(4-r^2) + 1)/K) ∧
  IsGLB {u | ∃ r : ℝ, |r| ≤ 1 ∧ r ≠ 0 ∧ u = f r} L ∧
  Tendsto f (𝓝[≠] 0) (𝓝 L)

noncomputable def epsV (μ : Measure Ω) (X Y : Ω → ℝ) (w : ℝ × ℝ → ℝ) (e : ℝ) :=
  ∫ z, ‖(∫ u, char (z.1*(e*X u)+z.2*(e*Y u)) ∂μ) -
         (∫ u, char (z.1*(e*X u)) ∂μ) * (∫ u, char (z.2*(e*Y u)) ∂μ)‖^2 * w z

def claim_16 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ X Y : Ω → ℝ, Measurable X → Measurable Y → MemLp X 2 μ → MemLp Y 2 μ →
    ∀ w : ℝ × ℝ → ℝ, Measurable w → (∀ z, 0 < w z) → Integrable w →
    let a := ∫ u, cprod μ X X u ∂μ
    let b := ∫ u, cprod μ Y Y u ∂μ
    let c := ∫ u, cprod μ X Y u ∂μ
    let D := fun e => epsV μ X X w e * epsV μ Y Y w e
    let F := fun e => epsV μ X Y w e / √(D e)
    0 < a*b →
    (∀ e : ℝ, 0 < e → 0 < D e) ∧
    Tendsto F (𝓝[>] 0) (𝓝 ((c/√(a*b))^2)) ∧
    (c = 0 → ¬ IndepFun X Y μ → ∀ η : ℝ, 0 < η →
      ∃ e : ℝ, 0 < e ∧ e < η ∧ √(F e) < η)

noncomputable def vnA (a : ℝ) (Z : ℕ → S → Pairs p q) (n : ℕ) (w : S) :=
  emp (alphaTab a (obsL Z w n)) (alphaTab a (obsR Z w n))
noncomputable def s2A (a : ℝ) (Z : ℕ → S → Pairs p q) (n : ℕ) (w : S) :=
  secondS (alphaTab a (obsL Z w n)) (alphaTab a (obsR Z w n))

def claim_36 : Prop :=
  ∀ a : ℝ, 0 < a → a < 2 →
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ → ∀ (X : Ω → Vec p) (Y : Ω → Vec q),
    Measurable X → Measurable Y → Integrable (fun w => ‖X w‖^a) μ → Integrable (fun w => ‖Y w‖^a) μ →
    ∀ (S : Type) [MeasurableSpace S] (ν : Measure S), IsProbabilityMeasure ν →
    ∀ Z : ℕ → S → Pairs p q, paired μ X Y ν Z →
    let A := fun (n : ℕ) w => (n:ℝ)*vnA a Z n w
    let B := fun (n : ℕ) w => A n w / s2A a Z n w
    Integrable (powA a μ X Y) ∧
    (∀ᵐ w ∂ν, Tendsto (fun n => √(vnA a Z n w)) atTop (𝓝 (√(∫ z, powA a μ X Y z)))) ∧
    (IndepFun X Y μ → gaussLimit μ X Y ν A (weightA a)) ∧
    (IndepFun X Y μ → (¬ ∃ x, ∀ᵐ w ∂μ, X w = x) → (¬ ∃ y, ∀ᵐ w ∂μ, Y w = y) → quadLimit ν B) ∧
    (¬ IndepFun X Y μ → powerOne ν A ∧ powerOne ν B)

end Audit.A10234

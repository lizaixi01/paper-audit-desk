import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11440

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure B108 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℕ) where
  S : Set E
  b : Fin r → E
  obs : E ≃ₗ[ℝ] (Fin r → ℝ)
  best : E → E
  U : ℝ
  L : ℝ
  J : ℝ
  up : 0 < U
  lp : 0 < L
  jp : 0 ≤ J
  arms : ∀ i, b i ∈ S
  obs_eq : ∀ z i, obs z i = ⟪b i, z⟫_ℝ
  frame : ∀ z, L * ‖z‖^2 ≤ ∑ i, ⟪b i, z⟫_ℝ^2
  bound : ∀ u ∈ S, ‖u‖ ≤ U
  mem : ∀ z, best z ∈ S
  opt : ∀ z, ∀ u ∈ S, ⟪u, z⟫_ℝ ≤ ⟪best z, z⟫_ℝ
  uniq : ∀ z, z ≠ 0 → ∀ u ∈ S, ⟪u, z⟫_ℝ = ⟪best z, z⟫_ℝ → u = best z
  sbar : ∀ z y, ‖z‖ = 1 → ‖y‖ = 1 → ‖best z - best y‖ ≤ J * ‖z - y‖

structure N108 (μ : Measure Ω) (W : ℕ → Fin r → Ω → ℝ) (σ : ℝ) : Prop where
  sp : 0 < σ
  meas : ∀ j i, Measurable (W j i)
  center : ∀ j i, (∫ ω, W j i ω ∂μ) = 0
  pair : ∀ i, Pairwise (fun a b => IndepFun (W a i) (W b i) μ)
  expint : ∀ j i t, Integrable (fun ω => Real.exp (t * W j i ω)) μ
  mgf : ∀ j i (t : ℝ), (∫ ω, Real.exp (t * W j i ω) ∂μ) ≤ Real.exp (t^2 * σ^2 / 2)

noncomputable def b108var (σ : ℝ) := 8 * Real.exp (σ^2 / 2)
noncomputable def b108coef (σ U L J : ℝ) := 2 * U + 2 * (J + U) * b108var σ / L

noncomputable def B108.est (P : B108 E r) (W : ℕ → Fin r → Ω → ℝ)
    (c : ℕ) (z : E) (ω : Ω) : E :=
  P.obs.symm (fun i => (∑ j ∈ Finset.range c, (⟪P.b i, z⟫_ℝ + W j i ω)) / (c : ℝ))

noncomputable def B108.gap (P : B108 E r) (z u : E) := ⟪P.best z, z⟫_ℝ - ⟪u, z⟫_ℝ

noncomputable def B108.greedy (P : B108 E r) (μ : Measure Ω) (W : ℕ → Fin r → Ω → ℝ)
    (c : ℕ) (z : E) :=
  ∫ ω, P.gap z (P.best (P.est W c z ω)) ∂μ

def b108time (r c : ℕ) := r * c + c * (c + 1) / 2
noncomputable def b108cycles (T : ℕ) := ⌈Real.sqrt (2 * (T : ℝ))⌉₊

noncomputable def B108.cycle (P : B108 E r) (μ : Measure Ω) (W : ℕ → Fin r → Ω → ℝ)
    (T c : ℕ) (z : E) :=
  (∑ i : Fin r, if b108time r c + i.val < T then P.gap z (P.b i) else 0) +
    ((min (c+1) (T - (b108time r c + r)) : ℕ) : ℝ) * P.greedy μ W (c+1) z

noncomputable def B108.regret (P : B108 E r) (μ : Measure Ω) (W : ℕ → Fin r → Ω → ℝ)
    (T : ℕ) (z : E) :=
  ∑ c ∈ Finset.range (b108cycles T), P.cycle μ W T c z

-- [REPAIR] SAFE_GENERALIZATION: Only exploration noises are needed. Within each arm we keep pairwise independence but drop identical distributions across cycles. The noise law does not depend on the parameter.
-- [REPAIR] SAFE_GENERALIZATION: Retain existence of best arms and SBAR in place of compactness. Permit any fixed tie at zero. Invert the square observation map on arm means to obtain OLS.
-- [REPAIR] SAFE_GENERALIZATION: Include z = 0 with zero regret and the convention 0⁻¹ = 0. Both moment bounds still cover every prior allowed in the theorem.
-- [REPAIR] SAFE_GENERALIZATION: Also prove samplewise OLS optimality, exact T-period truncation, nonnegative regret and prior integrability. Exhibit both positive constants explicitly.
def claim_1 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : B108 E r) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℕ → Fin r → Ω → ℝ) (σ : ℝ), N108 μ W σ →
    ∀ (T : ℕ), r ≤ T →
    (∀ (c : ℕ), 0 < c → ∀ (z : E) (ω : Ω) (x : E),
      (∑ i : Fin r, ∑ j ∈ Finset.range c,
        (⟪P.b i, z⟫_ℝ + W j i ω - ⟪P.b i, P.est W c z ω⟫_ℝ)^2) ≤
      (∑ i : Fin r, ∑ j ∈ Finset.range c,
        (⟪P.b i, z⟫_ℝ + W j i ω - ⟪P.b i, x⟫_ℝ)^2)) ∧
    (∑ c ∈ Finset.range (b108cycles T),
      (min r (T - b108time r c) + min (c + 1) (T - (b108time r c + r)))) = T ∧
    0 < 3 * b108coef σ P.U P.L P.J ∧
    (∀ z : E, 0 ≤ P.regret μ W T z ∧ P.regret μ W T z ≤
      3 * b108coef σ P.U P.L P.J * (‖z‖ + ‖z‖⁻¹) * (r : ℝ) * Real.sqrt (T : ℝ)) ∧
    (∀ (ν : Measure E) [IsProbabilityMeasure ν] (M : ℝ), 0 < M →
      Integrable (fun z : E => ‖z‖) ν → Integrable (fun z : E => ‖z‖⁻¹) ν →
      (∫ z, ‖z‖ ∂ν) ≤ M → (∫ z, ‖z‖⁻¹ ∂ν) ≤ M →
      0 < 6 * b108coef σ P.U P.L P.J * M ∧ Integrable (P.regret μ W T) ν ∧
      (∫ z, P.regret μ W T z ∂ν) ≤
        6 * b108coef σ P.U P.L P.J * M * (r : ℝ) * Real.sqrt (T : ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem b108_gap (P : B108 E r) (z u : E) (hu : u ∈ P.S) :
    0 ≤ P.gap z u ∧ P.gap z u ≤ 2 * P.U * ‖z‖ := by
  refine ⟨sub_nonneg.mpr (P.opt z u hu), ?_⟩
  rw [B108.gap, ← inner_sub_left]
  refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z))
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (P.bound _ (P.mem z)) (P.bound u hu))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem b108sm_best (P : B108 E r) (z : E) (hz : z ≠ 0) :
    P.best (NormedSpace.normalize z) = P.best z := by
  apply P.uniq z hz _ (P.mem _)
  refine le_antisymm (P.opt z _ (P.mem _)) ?_
  have h := P.opt (NormedSpace.normalize z) (P.best z) (P.mem z)
  simpa only [← real_inner_smul_right, NormedSpace.norm_smul_normalize] using
    mul_le_mul_of_nonneg_left h (norm_nonneg z)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem b108sm_norm (z u : E) (hz : z ≠ 0) (hu : u ≠ 0) :
    ‖NormedSpace.normalize z - NormedSpace.normalize u‖ ≤ 2 * ‖u - z‖ / ‖z‖ := by
  apply (le_div_iff₀ (norm_pos_iff.mpr hz)).mpr
  have h : ‖u - ‖z‖ • NormedSpace.normalize u‖ ≤ ‖u - z‖ := by
    calc
      _ = ‖(‖u‖ - ‖z‖) • NormedSpace.normalize u‖ := by
        rw [sub_smul, NormedSpace.norm_smul_normalize]
      _ = |‖u‖ - ‖z‖| := by
        rw [norm_smul, Real.norm_eq_abs, NormedSpace.norm_normalize hu, mul_one]
      _ ≤ _ := abs_norm_sub_norm_le u z
  calc
    _ = ‖‖z‖ • (NormedSpace.normalize z - NormedSpace.normalize u)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), mul_comm]
    _ = ‖z - ‖z‖ • NormedSpace.normalize u‖ := by
      rw [smul_sub, NormedSpace.norm_smul_normalize]
    _ ≤ ‖z - u‖ + ‖u - ‖z‖ • NormedSpace.normalize u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [norm_sub_rev z u, two_mul]
      exact add_le_add le_rfl h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem b108_smooth (P : B108 E r) (z u : E) (hz : z ≠ 0) :
    P.gap z (P.best u) ≤ (2 * (P.J + P.U) / ‖z‖) * ‖u - z‖^2 := by
  by_cases hu : u = 0
  · subst u
    refine (b108_gap P z _ (P.mem 0)).2.trans ?_
    rw [zero_sub, norm_neg]
    calc
      _ ≤ 2 * (P.J + P.U) * ‖z‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left P.jp) (by positivity))
          (norm_nonneg z)
      _ = _ := by
        have hn := norm_pos_iff.mpr hz
        field_simp
  have hb := P.sbar _ _ (NormedSpace.norm_normalize hz) (NormedSpace.norm_normalize hu)
  rw [b108sm_best P z hz, b108sm_best P u hu] at hb
  have hd := hb.trans (mul_le_mul_of_nonneg_left (b108sm_norm z u hz hu) P.jp)
  calc
    P.gap z (P.best u) ≤ ⟪P.best z - P.best u, z - u⟫_ℝ := by
      rw [B108.gap, inner_sub_right, inner_sub_left, inner_sub_left]
      linarith only [P.opt u _ (P.mem z)]
    _ ≤ ‖P.best z - P.best u‖ * ‖z - u‖ := real_inner_le_norm _ _
    _ ≤ P.J * (2 * ‖u - z‖ / ‖z‖) * ‖u - z‖ := by
      rw [norm_sub_rev z u]
      exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ ≤ (P.J + P.U) * (2 * ‖u - z‖ / ‖z‖) * ‖u - z‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right P.up.le) (by positivity))
        (norm_nonneg _)
    _ = _ := by ring

theorem b108_clock (r c : ℕ) :
    b108time r (c + 1) = b108time r c + r + (c + 1) := by
  unfold b108time
  rw [show (c + 1) * (c + 1 + 1) = c * (c + 1) + 2 * (c + 1) by ring,
    Nat.mul_add r c 1, Nat.mul_one]
  omega

theorem b108_cover (r T : ℕ) (ht : 0 < T) :
    T ≤ b108time r (b108cycles T) ∧
    (b108cycles T : ℝ) ≤ 3 * Real.sqrt (T : ℝ) := by
  constructor
  · have hs : 2 * (T : ℝ) ≤ (b108cycles T : ℝ)^2 :=
      (Real.sqrt_le_left (by positivity)).mp (Nat.le_ceil _)
    have hn : 2 * T ≤ b108cycles T ^ 2 := by exact_mod_cast hs
    rw [sq] at hn
    have hm : 2 * T ≤ b108cycles T * (b108cycles T + 1) :=
      hn.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    unfold b108time
    omega
  · have h1 : 1 ≤ Real.sqrt (T : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_le_of_lt ht)
    have h2 : Real.sqrt (2 * (T : ℝ)) ≤ 2 * Real.sqrt (T : ℝ) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) T]
    unfold b108cycles
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 * (T : ℝ)))]

theorem b108time_count (r T : ℕ) :
    (∑ c ∈ Finset.range (b108cycles T),
      (min r (T - b108time r c) + min (c + 1) (T - (b108time r c + r)))) = T := by
  have hprefix (n : ℕ) :
      (∑ c ∈ Finset.range n,
        (min r (T - b108time r c) + min (c + 1) (T - (b108time r c + r)))) =
      min T (b108time r n) := by
    induction n with
    | zero => simp [b108time]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, b108_clock]
      omega
  rw [hprefix, min_eq_left]
  rcases Nat.eq_zero_or_pos T with h | h
  · rw [h]
    exact Nat.zero_le _
  · exact (b108_cover r T h).1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
theorem b108_ols (P : B108 E r) (W : ℕ → Fin r → Ω → ℝ) (c : ℕ) (hc : 0 < c)
    (z : E) (ω : Ω) (x : E) :
    (∑ i : Fin r, ∑ j ∈ Finset.range c,
      (⟪P.b i, z⟫_ℝ + W j i ω - ⟪P.b i, P.est W c z ω⟫_ℝ)^2) ≤
    (∑ i : Fin r, ∑ j ∈ Finset.range c,
      (⟪P.b i, z⟫_ℝ + W j i ω - ⟪P.b i, x⟫_ℝ)^2) := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← P.obs_eq (P.est W c z ω) i, B108.est, P.obs.apply_symm_apply]
  let y (j : ℕ) := ⟪P.b i, z⟫_ℝ + W j i ω
  let m := (∑ j ∈ Finset.range c, y j) / (c : ℝ)
  let a := ⟪P.b i, x⟫_ℝ
  have hzero : (∑ j ∈ Finset.range c, (y j - m)) = 0 := by
    have hc' : (c : ℝ) ≠ 0 := by positivity
    unfold m
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_comm (c : ℝ), div_mul_cancel₀ _ hc', sub_self]
  calc
    (∑ j ∈ Finset.range c, (y j - m)^2) =
        ∑ j ∈ Finset.range c, ((y j - m)^2 + (y j - m) * (2 * (m - a))) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hzero, zero_mul, add_zero]
    _ ≤ ∑ j ∈ Finset.range c, (y j - a)^2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      linarith only [sq_nonneg (m - a)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
theorem b108_est (P : B108 E r) (W : ℕ → Fin r → Ω → ℝ) (c : ℕ) (hc : 0 < c)
    (z : E) (ω : Ω) :
    P.L * ‖P.est W c z ω - z‖^2 ≤
      ∑ i : Fin r, ((∑ j ∈ Finset.range c, W j i ω) / (c : ℝ))^2 := by
  have hc' : (c : ℝ) ≠ 0 := by positivity
  refine (P.frame _).trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  apply congrArg (fun x : ℝ => x^2)
  rw [← P.obs_eq, map_sub, Pi.sub_apply, B108.est, P.obs.apply_symm_apply, P.obs_eq,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

theorem b108_est_meas (P : B108 E r) (W : ℕ → Fin r → Ω → ℝ)
    (hm : ∀ j i, Measurable (W j i)) (c : ℕ) :
    Measurable (fun p : E × Ω => P.est W c p.1 p.2) := by
  have ho : Measurable P.obs.symm :=
    P.obs.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  unfold B108.est
  refine ho.comp (f := fun p : E × Ω => fun i =>
    (∑ j ∈ Finset.range c, (⟪P.b i, p.1⟫_ℝ + W j i p.2)) / (c : ℝ)) ?_
  apply Measurable.of_eval
  intro i
  refine Measurable.div_const (Finset.measurable_sum _ ?_) _
  intro j _
  exact measurable_fst.const_inner.add ((hm j i).comp measurable_snd)

omit [FiniteDimensional ℝ E] in
theorem b108_meas (P : B108 E r) : Measurable P.best := by
  have hs : LipschitzOnWith ⟨P.J, P.jp⟩ P.best {x | ‖x‖ = 1} := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro x hx y hy
    exact P.sbar x y hx hy
  have hn : ContinuousOn (fun x : E => ‖x‖⁻¹ • x) {0}ᶜ := by
    intro x hx
    change x ≠ 0 at hx
    have hc : ContinuousAt (fun z : E => ‖z‖⁻¹) x :=
      continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)
    exact (hc.smul continuousAt_id).continuousWithinAt
  have hm : Set.MapsTo (fun x : E => ‖x‖⁻¹ • x) {0}ᶜ {x | ‖x‖ = 1} := by
    intro x hx
    change x ≠ 0 at hx
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  apply measurable_of_continuousOn_compl_singleton 0
  apply (hs.continuousOn.comp hn hm).congr
  intro x hx
  change x ≠ 0 at hx
  change P.best x = P.best (‖x‖⁻¹ • x)
  symm
  apply P.uniq x hx _ (P.mem _)
  refine le_antisymm (P.opt x _ (P.mem _)) ?_
  have h := P.opt (‖x‖⁻¹ • x) (P.best x) (P.mem x)
  rw [real_inner_smul_right, real_inner_smul_right] at h
  exact le_of_mul_le_mul_left h (inv_pos.mpr (norm_pos_iff.mpr hx))

theorem b108mom_bound (x : ℝ) : x ^ 2 ≤ 4 * (Real.exp x + Real.exp (-x)) := by
  have h : |x| / 2 ≤ Real.exp (|x| / 2) :=
    le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  calc
    x ^ 2 = 4 * (|x| / 2) ^ 2 := by rw [div_pow, sq_abs]; ring
    _ ≤ 4 * Real.exp (|x| / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by positivity)
    _ = 4 * Real.exp |x| := by rw [sq, ← Real.exp_add, add_halves]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos hx]
        exact le_add_of_nonneg_left (Real.exp_pos _).le

omit [IsProbabilityMeasure μ] in
theorem b108_moment (W : ℕ → Fin r → Ω → ℝ) (σ : ℝ) (h : N108 μ W σ)
    (j : ℕ) (i : Fin r) :
    Integrable (fun ω => (W j i ω)^2) μ ∧ (∫ ω, (W j i ω)^2 ∂μ) ≤ b108var σ := by
  have hp : Integrable (fun ω => Real.exp (W j i ω)) μ := by
    simpa only [one_mul] using h.expint j i 1
  have hn : Integrable (fun ω => Real.exp (-W j i ω)) μ := by
    simpa only [neg_one_mul] using h.expint j i (-1)
  have hb : Integrable (fun ω => 4 * (Real.exp (W j i ω) + Real.exp (-W j i ω))) μ :=
    (hp.add hn).const_mul 4
  have hs : Integrable (fun ω => (W j i ω)^2) μ := by
    apply hb.mono' ((h.meas j i).pow_const (2 : ℕ)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact b108mom_bound _
  refine ⟨hs, (integral_mono hs hb (fun ω => b108mom_bound (W j i ω))).trans ?_⟩
  rw [integral_const_mul, integral_add hp hn, b108var]
  have hp' := h.mgf j i 1
  have hn' := h.mgf j i (-1)
  simp only [one_pow, neg_one_sq, one_mul, neg_one_mul] at hp' hn'
  linarith only [hp', hn']

theorem b108_average (W : ℕ → Fin r → Ω → ℝ) (σ : ℝ) (h : N108 μ W σ)
    (hm : ∀ j i, Integrable (fun ω => (W j i ω)^2) μ ∧
      (∫ ω, (W j i ω)^2 ∂μ) ≤ b108var σ)
    (c : ℕ) (hc : 0 < c) (i : Fin r) :
    Integrable (fun ω => ((∑ j ∈ Finset.range c, W j i ω) / (c : ℝ))^2) μ ∧
      (∫ ω, ((∑ j ∈ Finset.range c, W j i ω) / (c : ℝ))^2 ∂μ) ≤ b108var σ / (c : ℝ) := by
  have hW (j : ℕ) : MemLp (W j i) 2 μ :=
    (memLp_two_iff_integrable_sq (h.meas j i).aestronglyMeasurable).2 (hm j i).1
  let S : Ω → ℝ := fun ω => ∑ j ∈ Finset.range c, W j i ω
  have hS : MemLp S 2 μ :=
    memLp_finsetSum (Finset.range c) (f := fun j => W j i) (fun j _ => hW j)
  have hzero : (∫ ω, S ω ∂μ) = 0 := by
    unfold S
    rw [integral_finsetSum _ (f := fun j => W j i) (fun j _ => (hW j).integrable (by simp))]
    exact Finset.sum_eq_zero (fun j _ => h.center j i)
  have hsum : S = ∑ j ∈ Finset.range c, W j i := by
    funext ω
    simp only [S, Finset.sum_apply]
  have hvar : variance S μ ≤ (c : ℝ) * b108var σ := by
    rw [hsum, IndepFun.variance_sum (X := fun j => W j i) (s := Finset.range c)
      (fun j _ => hW j) (fun _ _ _ _ hab => h.pair i hab)]
    calc
      _ ≤ ∑ _j ∈ Finset.range c, b108var σ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [variance_of_integral_eq_zero (hW j).aemeasurable (h.center j i)]
        exact (hm j i).2
      _ = _ := by simp
  have hc' : 0 < (c : ℝ) := by positivity
  simp only [div_pow]
  refine ⟨hS.integrable_sq.div_const _, ?_⟩
  rw [integral_div]
  change (∫ ω, (S ω)^2 ∂μ) / (c : ℝ)^2 ≤ _
  rw [← variance_of_integral_eq_zero hS.aemeasurable hzero]
  calc
    _ ≤ (c : ℝ) * b108var σ / (c : ℝ)^2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = _ := by field_simp

theorem b108_meas_regret (P : B108 E r) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℕ → Fin r → Ω → ℝ) (hb : Measurable P.best)
    (he : ∀ c : ℕ, Measurable (fun p : E × Ω => P.est W c p.1 p.2))
    (T : ℕ) : Measurable (P.regret μ W T) := by
  have hg (c : ℕ) : Measurable (P.greedy μ W c) := by
    have hi : Measurable (fun p : E × Ω => P.gap p.1 (P.best (P.est W c p.1 p.2))) := by
      unfold B108.gap
      exact ((hb.comp measurable_fst).inner (𝕜 := ℝ) measurable_fst).sub
        ((hb.comp (he c)).inner (𝕜 := ℝ) measurable_fst)
    exact (hi.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  unfold B108.regret
  apply Finset.measurable_sum
  intro c _
  unfold B108.cycle
  refine Measurable.add ?_ (measurable_const.mul (hg (c + 1)))
  refine Finset.measurable_sum (f := fun (i : Fin r) (z : E) =>
    if b108time r c + i.val < T then P.gap z (P.b i) else 0) Finset.univ ?_
  intro i _
  by_cases h : b108time r c + i.val < T
  · simp only [ite_eq_left h, B108.gap]
    exact (hb.inner (𝕜 := ℝ) measurable_id).sub
      (measurable_id.const_inner (𝕜 := ℝ) (c := P.b i))
  · simp only [ite_eq_right h]
    exact measurable_const

theorem b108_gap_meas (P : B108 E r) (W : ℕ → Fin r → Ω → ℝ)
    (hw : ∀ j i, Measurable (W j i)) (c : ℕ) (z : E) :
    Measurable (fun ω => P.gap z (P.best (P.est W c z ω))) := by
  have he := (b108_est_meas P W hw c).comp
    (show Measurable (fun ω : Ω => (z, ω)) from measurable_const.prodMk measurable_id)
  change Measurable (fun ω : Ω => P.est W c z ω) at he
  unfold B108.gap
  exact (measurable_const (a := ⟪P.best z, z⟫_ℝ)).sub
    (((b108_meas P).comp he).inner (𝕜 := ℝ) (measurable_const (a := z)))

theorem b108_greedy (P : B108 E r) (W : ℕ → Fin r → Ω → ℝ) (σ : ℝ)
    (h : N108 μ W σ) (c : ℕ) (hc : 0 < c) (z : E) :
    0 ≤ P.greedy μ W c z ∧ (c : ℝ) * P.greedy μ W c z ≤
      (2 * (P.J + P.U) * b108var σ / P.L) * ‖z‖⁻¹ * (r : ℝ) := by
  by_cases hz : z = 0
  · subst z
    simp [B108.greedy, B108.gap]
  let g := fun ω => P.gap z (P.best (P.est W c z ω))
  have hg (ω : Ω) : 0 ≤ g ω := (b108_gap P z _ (P.mem _)).1
  refine ⟨integral_nonneg hg, ?_⟩
  let F := fun (i : Fin r) (ω : Ω) => ((∑ j ∈ Finset.range c, W j i ω) / (c : ℝ))^2
  have ha := b108_average W σ h (b108_moment W σ h) c hc
  have hi : ∀ i ∈ Finset.univ, Integrable (F i) μ := fun i _ => (ha i).1
  let K := 2 * (P.J + P.U) / ‖z‖ / P.L
  have hk : 0 ≤ K := div_nonneg
    (div_nonneg (mul_nonneg (by positivity) (add_nonneg P.jp P.up.le)) (norm_nonneg z)) P.lp.le
  have hb (ω : Ω) : g ω ≤ K * ∑ i, F i ω := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b108_est P W c hc z ω) hk)
    rw [← mul_assoc, show K * P.L = 2 * (P.J + P.U) / ‖z‖ from div_mul_cancel₀ _ P.lp.ne']
    exact b108_smooth P z _ hz
  have hm : Measurable g := b108_gap_meas P W h.meas c z
  have hK : Integrable (fun ω => K * ∑ i, F i ω) μ := (integrable_finsetSum _ hi).const_mul K
  have hg' : Integrable g μ := by
    refine hK.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg ω)]
    exact hb ω
  have hsum : (∫ ω, K * ∑ i, F i ω ∂μ) ≤ K * ((r : ℝ) * (b108var σ / (c : ℝ))) := by
    rw [integral_const_mul, integral_finsetSum _ hi]
    apply mul_le_mul_of_nonneg_left _ hk
    calc
      _ ≤ ∑ _i : Fin r, b108var σ / (c : ℝ) := Finset.sum_le_sum fun i _ => (ha i).2
      _ = _ := by simp
  have hc' : 0 < (c : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left ((integral_mono hg' hK hb).trans hsum) hc'.le).trans_eq ?_
  rw [mul_left_comm (c : ℝ) K, mul_left_comm (c : ℝ) (r : ℝ), mul_div_cancel₀ _ hc'.ne']
  unfold K
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem b108_coef_pos (P : B108 E r) (σ : ℝ) : 0 < b108coef σ P.U P.L P.J := by
  have hu := P.up
  have hl := P.lp
  have hj := P.jp
  unfold b108coef b108var
  positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem b108_regret (P : B108 E r) (μ : Measure Ω) (W : ℕ → Fin r → Ω → ℝ)
    (σ : ℝ) (hg : ∀ c : ℕ, 0 < c → ∀ z : E,
      0 ≤ P.greedy μ W c z ∧
      (c : ℝ) * P.greedy μ W c z ≤
        (2 * (P.J + P.U) * b108var σ / P.L) * ‖z‖⁻¹ * (r : ℝ))
    (T : ℕ) (ht : 0 < T) (z : E) :
    0 ≤ P.regret μ W T z ∧
    P.regret μ W T z ≤ 3 * b108coef σ P.U P.L P.J * (‖z‖ + ‖z‖⁻¹) *
      (r : ℝ) * Real.sqrt (T : ℝ) := by
  let K := b108coef σ P.U P.L P.J
  have hk : 0 < K := b108_coef_pos P σ
  have hu := P.up
  have hl := P.lp
  have hj := P.jp
  have h₁ : 2 * P.U ≤ K := by
    unfold K b108coef b108var
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : 2 * (P.J + P.U) * b108var σ / P.L ≤ K :=
    le_add_of_nonneg_left (by positivity : 0 ≤ 2 * P.U)
  have hc (c : ℕ) : 0 ≤ P.cycle μ W T c z ∧
      P.cycle μ W T c z ≤ K * (‖z‖ + ‖z‖⁻¹) * (r : ℝ) := by
    have he (i : Fin r) :
        0 ≤ (if b108time r c + i.val < T then P.gap z (P.b i) else 0) ∧
        (if b108time r c + i.val < T then P.gap z (P.b i) else 0) ≤ K * ‖z‖ := by
      split
      · obtain ⟨hn, hb⟩ := b108_gap P z _ (P.arms i)
        exact ⟨hn, hb.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg z))⟩
      · exact ⟨le_rfl, by positivity⟩
    obtain ⟨hn, hb⟩ := hg (c + 1) (Nat.succ_pos c) z
    unfold B108.cycle
    refine ⟨add_nonneg (Finset.sum_nonneg fun i _ => (he i).1)
      (mul_nonneg (by positivity) hn), ?_⟩
    rw [mul_add K, add_mul]
    apply add_le_add
    · calc
        _ ≤ ∑ _i : Fin r, K * ‖z‖ := Finset.sum_le_sum fun i _ => (he i).2
        _ = _ := by simp [mul_comm]
    · have hm : ((min (c + 1) (T - (b108time r c + r)) : ℕ) : ℝ) ≤ ((c + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right hm hn).trans (hb.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity))
          (by positivity)))
  unfold B108.regret
  refine ⟨Finset.sum_nonneg fun c _ => (hc c).1, ?_⟩
  calc
    _ ≤ ∑ _c ∈ Finset.range (b108cycles T), K * (‖z‖ + ‖z‖⁻¹) * (r : ℝ) :=
      Finset.sum_le_sum fun c _ => (hc c).2
    _ = (b108cycles T : ℝ) * (K * (‖z‖ + ‖z‖⁻¹) * (r : ℝ)) := by simp
    _ ≤ 3 * Real.sqrt (T : ℝ) * (K * (‖z‖ + ‖z‖⁻¹) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_right (b108_cover r T ht).2 (by positivity)
    _ = _ := by unfold K; ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem b108_risk (f : E → ℝ) (D : ℝ) (hd : 0 ≤ D) (hf : Measurable f)
    (hb : ∀ z, 0 ≤ f z ∧ f z ≤ D * (‖z‖ + ‖z‖⁻¹))
    (ν : Measure E) [IsProbabilityMeasure ν] (M : ℝ)
    (hi : Integrable (fun z : E => ‖z‖) ν) (hj : Integrable (fun z : E => ‖z‖⁻¹) ν)
    (hm : (∫ z, ‖z‖ ∂ν) ≤ M) (hn : (∫ z, ‖z‖⁻¹ ∂ν) ≤ M) :
    Integrable f ν ∧ (∫ z, f z ∂ν) ≤ 2 * D * M := by
  have hg : Integrable (fun z : E => D * (‖z‖ + ‖z‖⁻¹)) ν :=
    (hi.add hj).const_mul D
  have hfi : Integrable f ν := by
    apply hg.mono' hf.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb z).1]
      exact (hb z).2
  refine ⟨hfi, ?_⟩
  calc
    (∫ z, f z ∂ν) ≤ ∫ z, D * (‖z‖ + ‖z‖⁻¹) ∂ν :=
      integral_mono hfi hg (fun z => (hb z).2)
    _ = D * ((∫ z, ‖z‖ ∂ν) + (∫ z, ‖z‖⁻¹ ∂ν)) := by
      rw [integral_const_mul, integral_add hi hj]
    _ ≤ D * (M + M) := mul_le_mul_of_nonneg_left (add_le_add hm hn) hd
    _ = 2 * D * M := by ring

theorem prove_claim_1 : claim_1 := by
  intro r hr E _ _ _ _ _ P Ω _ μ _ W σ h T ht
  have ht' : 0 < T := by omega
  have hp := b108_coef_pos P σ
  have hb := b108_regret P μ W σ (b108_greedy P W σ h) T ht'
  refine ⟨b108_ols P W, b108time_count r T, by positivity, hb, ?_⟩
  intro ν _ M hm hi hj hu hv
  let D : ℝ := 3 * b108coef σ P.U P.L P.J * (r : ℝ) * Real.sqrt (T : ℝ)
  have hd : 0 ≤ D := by unfold D; positivity
  have hf := b108_meas_regret P μ W (b108_meas P) (b108_est_meas P W h.meas) T
  have hD (z : E) : 0 ≤ P.regret μ W T z ∧
      P.regret μ W T z ≤ D * (‖z‖ + ‖z‖⁻¹) := by
    refine ⟨(hb z).1, (hb z).2.trans_eq ?_⟩
    unfold D
    ring
  obtain ⟨hint, bound⟩ := b108_risk _ D hd hf hD ν M hi hj hu hv
  refine ⟨by positivity, hint, bound.trans_eq ?_⟩
  unfold D
  ring

end Audit.A11440

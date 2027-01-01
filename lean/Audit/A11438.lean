import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Probability.StrongLaw

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11438

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def p108step (z b w : ℝ) : Prop :=
  (b = 1 ∧ w = z^2) ∨ (b = 0 ∧ z ≤ w ∧ w ≤ 2*z - z^2)

def p108path (z b : ℕ → ℝ) : Prop :=
  z 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ n, p108step (z n) (b n) (z (n+1))

noncomputable def p108cut (β : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((2 : ℝ) ^ (β * (n : ℝ))))

noncomputable def p108level (z : ℝ) : ℝ :=
  Real.log (-Real.log z / Real.log 2) / Real.log 2

structure P108 (μ : Measure Ω) (Z B : ℕ → Ω → ℝ) : Prop where
  mz : ∀ n, Measurable (Z n)
  mb : ∀ n, Measurable (B n)
  fair : ∀ n, (∫ ω, B n ω ∂μ) = 1/2
  iid : Pairwise (fun i j => IndepFun (B i) (B j) μ)
  same : ∀ i, IdentDistrib (B i) (B 0) μ μ
  fresh : ∀ n, IndepFun (B n) (Z n) μ
  path : ∀ᵐ ω ∂μ, p108path (fun n => Z n ω) (fun n => B n ω)

theorem p108_range (z b : ℕ → ℝ) (h : p108path z b) (n : ℕ) :
    z n ∈ Set.Ioo (0 : ℝ) 1 := by
  induction n with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih
    rcases h.2 n with ⟨_, he⟩ | ⟨_, hl, hu⟩
    · rw [he]
      exact ⟨by positivity, by nlinarith⟩
    · exact ⟨ha.trans_le hl, by nlinarith [sq_pos_of_pos (sub_pos.mpr hb)]⟩

-- [REPAIR] SAFE_GENERALIZATION: B n denotes the paper's bit n+1 as a real indicator. Pairwise independence and identical laws suffice. Adaptation to past bits is weakened to independence of B n from Z n.
-- [REPAIR] SAFE_GENERALIZATION: The initial point may vary in the open interval. Path hypotheses need only hold almost surely. We prove polarization, so the zero-limit event is the event used in the direct bound.
def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z B : ℕ → Ω → ℝ), P108 μ Z B →
    (∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 0) ∨
      Tendsto (fun n => Z n ω) atTop (𝓝 1)) ∧
    (∀ β : ℝ, β < 1/2 → μ {ω | Tendsto (fun n => Z n ω) atTop (𝓝 0)} ≤
      Filter.liminf (fun n => μ {ω | Z n ω ≤ p108cut β n}) atTop) ∧
    (∀ β : ℝ, 1/2 < β →
      Filter.liminf (fun n => μ {ω | p108cut β n ≤ Z n ω}) atTop = 1)

theorem p108lv_pos (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    0 < -Real.log a / Real.log 2 :=
  div_pos (neg_pos.mpr (Real.log_neg ha.1 ha.2)) (Real.log_pos one_lt_two)

theorem p108lv_iff (a w : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) : p108level w ≤ p108level a ↔ a ≤ w := by
  have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold p108level
  rw [div_le_div_iff_of_pos_right h₂,
      Real.log_le_log_iff (p108lv_pos w hw) (p108lv_pos a ha),
      div_le_div_iff_of_pos_right h₂, neg_le_neg_iff, Real.log_le_log_iff ha.1 hw.1]

theorem p108_compare (a β : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (a ≤ p108cut β n ↔ β * (n : ℝ) ≤ p108level a) ∧
    (p108cut β n ≤ a ↔ p108level a ≤ β * (n : ℝ)) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : p108cut β n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos zero_lt_two _,
     Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
       (neg_lt_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _))⟩
  have he : p108level (p108cut β n) = β * (n : ℝ) := by
    unfold p108level p108cut
    rw [Real.log_rpow zero_lt_two, neg_mul, neg_neg, mul_div_cancel_right₀ _ h₂.ne',
        Real.log_rpow zero_lt_two, mul_div_cancel_right₀ _ h₂.ne']
  rw [← p108lv_iff a _ ha hc, ← p108lv_iff _ a hc ha, he]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem p108_up (a b w : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) (h : p108step a b w) :
    p108level w ≤ p108level a + b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, haw, _⟩
  · have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
    apply le_of_eq
    unfold p108level
    rw [Real.log_pow, Nat.cast_two, ← mul_neg, mul_div_assoc,
        Real.log_mul two_ne_zero (p108lv_pos a ha).ne', add_div, div_self h₂.ne', add_comm]
  · rw [add_zero]
    exact (p108lv_iff a w ha hw).mpr haw

open Filter
open scoped Topology

theorem p108_down (z b : ℕ → ℝ) (h : p108path z b) (hz : Tendsto z atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, p108level (z n) + b n - ε ≤ p108level (z (n+1)) := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : Tendsto z atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall fun n => (p108_range z b h n).1⟩
  let x := fun n => -Real.log (z n) / Real.log 2
  have hx : Tendsto x atTop atTop :=
    (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hpos)).atTop_div_const hL
  let a := (2 : ℝ) ^ ε
  have ha : 1 < a := Real.one_lt_rpow one_lt_two he
  have ha0 : 0 < a := zero_lt_one.trans ha
  filter_upwards [hx.eventually (eventually_ge_atTop (a / (a - 1)))] with n hn
  obtain ⟨hz0, hz1⟩ := p108_range z b h n
  have hx0 : 0 < x n := div_pos (neg_pos.mpr (Real.log_neg hz0 hz1)) hL
  change Real.log (x n) / Real.log 2 + b n - ε ≤ Real.log (x (n+1)) / Real.log 2
  rcases h.2 n with ⟨hb, hw⟩ | ⟨hb, _, hw⟩
  · have hx2 : x (n+1) = 2 * x n := by
      unfold x
      rw [hw, Real.log_pow, Nat.cast_two]
      ring
    rw [hb, hx2, Real.log_mul zero_lt_two.ne' hx0.ne', add_div, div_self hL.ne']
    linarith only [he]
  · have hl := Real.log_le_log (p108_range z b h (n+1)).1
      (hw.trans (sub_le_self _ (sq_nonneg _)))
    rw [Real.log_mul zero_lt_two.ne' hz0.ne'] at hl
    have hratio : x n / a ≤ x (n+1) := by
      calc
        x n / a ≤ x n - 1 := by
          apply (div_le_iff₀ ha0).mpr
          linarith only [(div_le_iff₀ (sub_pos.mpr ha)).mp hn]
        _ = -(Real.log 2 + Real.log (z n)) / Real.log 2 := by
          unfold x
          rw [neg_add, add_div, neg_div (Real.log 2) (Real.log 2), div_self hL.ne']
          ring
        _ ≤ x (n+1) := div_le_div_of_nonneg_right (neg_le_neg hl) hL.le
    have hbound := div_le_div_of_nonneg_right (Real.log_le_log (div_pos hx0 ha0) hratio) hL.le
    have hloga : Real.log a = ε * Real.log 2 := Real.log_rpow zero_lt_two ε
    rw [Real.log_div hx0.ne' ha0.ne', hloga, sub_div, mul_div_cancel_right₀ _ hL.ne'] at hbound
    rw [hb, add_zero]
    exact hbound

open Filter
open scoped Topology

theorem p108dr_shift (b : ℕ → ℝ)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, b i) / (n : ℝ)) atTop (𝓝 (1/2)))
    (c : ℝ) :
    Tendsto (fun n : ℕ => ((∑ i ∈ Finset.range n, b i) + c) / (n : ℝ)) atTop (𝓝 (1/2)) := by
  simpa only [add_zero, add_div] using hs.add (tendsto_const_div_atTop_nhds_zero_nat c)

theorem p108_fast (a b : ℕ → ℝ)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, b i) / (n : ℝ)) atTop (𝓝 (1/2)))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, a n + b n - ε ≤ a (n+1))
    (β : ℝ) (hb : β < 1/2) : ∀ᶠ (n : ℕ) in atTop, β * (n : ℝ) ≤ a n := by
  let ε : ℝ := (1/2 - β) / 2
  have he : 0 < ε := by unfold ε; linarith
  have hgap : β + ε < 1/2 := by unfold ε; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε he)
  let c := a N - (∑ i ∈ Finset.range N, b i) + ε * (N : ℝ)
  have hbound (n : ℕ) (hn : N ≤ n) :
      (∑ i ∈ Finset.range n, b i) + c - ε * (n : ℝ) ≤ a n := by
    induction n, hn using Nat.le_induction with
    | base => unfold c; linarith
    | succ k hk ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih, hN k hk]
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ),
    (p108dr_shift b hs c).eventually (lt_mem_nhds hgap)] with n hn hpos havg
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hpos
  linarith only [hbound n hn, (lt_div_iff₀ hp).mp havg]

theorem p108_slow (a b : ℕ → ℝ)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, b i) / (n : ℝ)) atTop (𝓝 (1/2)))
    (h : ∀ n, a (n+1) ≤ a n + b n)
    (β : ℝ) (hb : 1/2 < β) : ∀ᶠ n in atTop, a n ≤ β * (n : ℝ) := by
  have hbound (n : ℕ) : a n ≤ (∑ i ∈ Finset.range n, b i) + a 0 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, h k]
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (p108dr_shift b hs (a 0)).eventually (gt_mem_nhds hb)] with n hpos havg
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hpos
  exact (hbound n).trans ((div_lt_iff₀ hp).mp havg).le

theorem p108_dichotomy (z b : ℕ → ℝ) (h : p108path z b)
    (hc : Tendsto (fun n => (z n * (1 - z n))^2) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) ∨ Tendsto z atTop (𝓝 1) := by
  have small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, z n * (1 - z n) < ε := by
    intro ε hε
    filter_upwards [hc.eventually (gt_mem_nhds (pow_pos hε 2))] with n hn
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (small (3/16) (by norm_num))
  have split_at : ∀ n ≥ N, z n < 1/4 ∨ 3/4 < z n := by
    intro n hn
    by_cases hl : z n < 1/4
    · exact Or.inl hl
    right
    by_contra! hu
    nlinarith only [hN n hn, mul_nonneg (sub_nonneg.mpr (le_of_not_gt hl)) (sub_nonneg.mpr hu)]
  rcases split_at N le_rfl with hlow | hhigh
  · have low : ∀ n ≥ N, z n < 1/4 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hlow
      | succ n hn ih =>
        refine (split_at (n+1) (Nat.le.step hn)).resolve_right ?_
        intro hu
        rcases h.2 n with ⟨_, he⟩ | ⟨_, _, hw⟩
        · nlinarith only [hu, he, ih, (p108_range z b h n).1]
        · nlinarith only [hu, hw, ih, sq_nonneg (z n)]
    left
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    filter_upwards [eventually_ge_atTop N, small (ε/2) (half_pos hε)] with n hn hs
    have hz := (p108_range z b h n).1
    rw [Real.dist_eq, sub_zero, abs_of_pos hz]
    nlinarith only [hs, mul_pos hz (sub_pos.mpr (low n hn)), hz]
  · have high : ∀ n ≥ N, 3/4 < z n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hhigh
      | succ n hn ih =>
        refine (split_at (n+1) (Nat.le.step hn)).resolve_left ?_
        intro hl
        rcases h.2 n with ⟨_, he⟩ | ⟨_, hw, _⟩
        · nlinarith only [hl, he, ih, sq_nonneg (z n - 3/4)]
        · linarith only [hl, hw, ih]
    right
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    filter_upwards [eventually_ge_atTop N, small (ε/2) (half_pos hε)] with n hn hs
    have hz := (p108_range z b h n).2
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz)]
    nlinarith only [hs, mul_pos (sub_pos.mpr (high n hn)) (sub_pos.mpr hz), hz]

omit [IsProbabilityMeasure μ] in
theorem p108_fatou (s : Set Ω) (A : ℕ → Set Ω)
    (h : ∀ᵐ ω ∂μ, ω ∈ s → ∀ᶠ n in atTop, ω ∈ A n) :
    μ s ≤ Filter.liminf (fun n => μ (A n)) atTop := by
  let tail : ℕ → Set Ω := fun k => {ω | ∀ n ≥ k, ω ∈ A n}
  have inc : Monotone tail := fun _ _ hkl _ hω n hn => hω n (hkl.trans hn)
  calc
    μ s ≤ μ (⋃ k, tail k) := by
      apply measure_mono_ae
      filter_upwards [h] with ω hω
      intro hs
      exact Set.mem_iUnion.mpr (eventually_atTop.mp (hω hs))
    _ = ⨆ k, μ (tail k) := inc.measure_iUnion
    _ ≤ _ := by
      apply iSup_le
      intro k
      apply le_liminf_of_le (by isBoundedDefault)
      filter_upwards [eventually_ge_atTop k] with n hn
      exact measure_mono fun _ hω => hω n hn

theorem p108var_step (z b w : ℝ) (hs : p108step z b w) :
    (z * (1 - z))^2 + (2 * w - w^2) ≤
      (2 * z - z^2) + (1 - 2 * b) * (2 * z * (1 - z)^2) := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, _, hu⟩
  · exact le_of_eq (by ring)
  · have hp : 0 ≤ 2 - (2 * z - z^2) - w := by
      linarith [sq_nonneg (1 - z)]
    apply sub_nonneg.mp
    exact (mul_nonneg (sub_nonneg.mpr hu) hp).trans_eq (by ring)

theorem p108var_integrable (Z B : ℕ → Ω → ℝ) (h : P108 μ Z B) (n : ℕ)
    (f : ℝ → ℝ) (hf : Continuous f) : Integrable (fun ω => f (Z n ω)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound (hf.measurable.comp (h.mz n)).aestronglyMeasurable C ?_
  filter_upwards [h.path] with ω hω
  exact hC _ (Set.Ioo_subset_Icc_self (p108_range _ _ hω n))

theorem p108_drop (Z B : ℕ → Ω → ℝ) (h : P108 μ Z B) (n : ℕ) :
    (∫ ω, (Z n ω * (1 - Z n ω))^2 ∂μ) +
      (∫ ω, (2 * Z (n+1) ω - (Z (n+1) ω)^2) ∂μ) ≤
      (∫ ω, (2 * Z n ω - (Z n ω)^2) ∂μ) := by
  have hd := p108var_integrable Z B h n (fun z => (z * (1 - z))^2) (by fun_prop)
  have hv := p108var_integrable Z B h n (fun z => 2 * z - z^2) (by fun_prop)
  have hw := p108var_integrable Z B h (n+1) (fun z => 2 * z - z^2) (by fun_prop)
  have hg := p108var_integrable Z B h n (fun z => 2 * z * (1 - z)^2) (by fun_prop)
  have hb : Integrable (B n) μ := by
    apply Integrable.of_integral_ne_zero
    rw [h.fair n]
    positivity
  have hf : Integrable (fun ω => 1 - 2 * B n ω) μ :=
    (integrable_const (1 : ℝ)).sub' (hb.const_mul 2)
  have hzero : (∫ ω, 1 - 2 * B n ω ∂μ) = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) (hb.const_mul 2),
      integral_const_mul, h.fair n, integral_const, probReal_univ, one_smul]
    ring
  have hind : IndepFun (fun ω => 1 - 2 * B n ω)
      (fun ω => 2 * Z n ω * (1 - Z n ω)^2) μ :=
    (h.fresh n).comp (φ := fun b : ℝ => 1 - 2 * b)
      (ψ := fun z : ℝ => 2 * z * (1 - z)^2) (by fun_prop) (by fun_prop)
  have hprod := hind.integrable_mul hf hg
  have hineq := integral_mono_ae (hd.add hw) (hv.add hprod) (by
    filter_upwards [h.path] with ω hω
    exact p108var_step _ _ _ (hω.2 n))
  rw [integral_add' hd hw, integral_add' hv hprod,
    hind.integral_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable,
    hzero, zero_mul, add_zero] at hineq
  exact hineq

theorem p108ae_telescoping (a v : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hv : ∀ n, 0 ≤ v n)
    (hd : ∀ n, a n + v (n+1) ≤ v n) : Summable a := by
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, a i) + v n ≤ v 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (add_le_add_right (hd n) _).trans ih
  exact summable_of_sum_range_le ha fun n => (le_add_of_nonneg_right (hv n)).trans (hsum n)

theorem p108ae_summable (ν : Measure Ω) (F : ℕ → Ω → ℝ) (hp : ∀ n ω, 0 ≤ F n ω)
    (hi : ∀ n, Integrable (F n) ν) (hs : Summable fun n => ∫ ω, F n ω ∂ν) :
    ∀ᵐ ω ∂ν, Summable (fun n => F n ω) := by
  have hm (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (F n ω)) ν :=
    (hi n).aemeasurable.ennreal_ofReal
  have he (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (F n ω) ∂ν) =
      ENNReal.ofReal (∫ ω, F n ω ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hp n))).symm
  have hf : (∫⁻ ω, ∑' n, ENNReal.ofReal (F n ω) ∂ν) ≠ ⊤ := by
    rw [lintegral_tsum hm, funext he,
        ← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hp n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hf] with ω hω
  exact (ENNReal.summable_toReal hω.ne).congr fun n => ENNReal.toReal_ofReal (hp n ω)

theorem p108_almost (Z B : ℕ → Ω → ℝ) (h : P108 μ Z B)
    (drop : ∀ n, (∫ ω, (Z n ω * (1 - Z n ω))^2 ∂μ) +
      (∫ ω, (2 * Z (n+1) ω - (Z (n+1) ω)^2) ∂μ) ≤
      (∫ ω, (2 * Z n ω - (Z n ω)^2) ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (Z n ω * (1 - Z n ω))^2) atTop (𝓝 0) := by
  let F (n : ℕ) (ω : Ω) := (Z n ω * (1 - Z n ω))^2
  have hp (n : ℕ) (ω : Ω) : 0 ≤ F n ω := sq_nonneg _
  have hi (n : ℕ) : Integrable (F n) μ := by
    have hm : Measurable (F n) :=
      ((h.mz n).mul (measurable_const.sub (h.mz n))).pow_const (2 : ℕ)
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [h.path] with ω hω
    obtain ⟨hl, hu⟩ := p108_range _ _ hω n
    rw [Real.norm_of_nonneg (hp n ω)]
    exact pow_le_one₀ (mul_nonneg hl.le (sub_nonneg.mpr hu.le))
      ((mul_le_of_le_one_left (sub_nonneg.mpr hu.le) hu.le).trans (sub_le_self _ hl.le))
  let v (n : ℕ) := ∫ ω, (2 * Z n ω - (Z n ω)^2) ∂μ
  have hv (n : ℕ) : 0 ≤ v n := by
    apply integral_nonneg_of_ae
    filter_upwards [h.path] with ω hω
    obtain ⟨hl, hu⟩ := p108_range _ _ hω n
    change 0 ≤ 2 * Z n ω - (Z n ω)^2
    rw [pow_two, ← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (hu.le.trans one_le_two)) hl.le
  have hs : Summable fun n => ∫ ω, F n ω ∂μ :=
    p108ae_telescoping _ v (fun n => integral_nonneg (hp n)) hv drop
  filter_upwards [p108ae_summable μ F hp hi hs] with ω hω
  exact hω.tendsto_atTop_zero

theorem prove_claim_1 : claim_1 := by
  intro Ω _ μ _ Z B h
  have hint : Integrable (B 0) μ := by
    apply (integrable_const (1 : ℝ)).mono' (h.mb 0).aestronglyMeasurable
    filter_upwards [h.path] with ω hw
    rcases hw.2 0 with ⟨h1, _⟩ | ⟨h0, _⟩
    · change B 0 ω = 1 at h1
      simp [h1]
    · change B 0 ω = 0 at h0
      simp [h0]
  have hs := ProbabilityTheory.strong_law_ae_real B hint h.iid h.same
  rw [h.fair] at hs
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h.path, p108_almost Z B h (p108_drop Z B h)] with ω p r
    exact p108_dichotomy _ _ p r
  · intro β hb
    apply p108_fatou _ (fun n => {ω | Z n ω ≤ p108cut β n})
    filter_upwards [h.path, hs] with ω p law
    intro hl
    have he := p108_fast (fun n => p108level (Z n ω)) (fun n => B n ω) law
      (p108_down _ _ p hl) β hb
    filter_upwards [he] with n hend
    exact (p108_compare _ β (p108_range _ _ p n) n).1.mpr hend
  · intro β hb
    refine le_antisymm (liminf_le_of_frequently_le'
      (Eventually.frequently (Eventually.of_forall fun n => prob_le_one))) ?_
    calc
      1 = μ Set.univ := measure_univ.symm
      _ ≤ _ := by
        apply p108_fatou _ (fun n => {ω | p108cut β n ≤ Z n ω})
        filter_upwards [h.path, hs] with ω p law
        intro _
        have he := p108_slow (fun n => p108level (Z n ω)) (fun n => B n ω) law
          (fun n => p108_up _ _ _ (p108_range _ _ p n)
            (p108_range _ _ p (n+1)) (p.2 n)) β hb
        filter_upwards [he] with n hend
        exact (p108_compare _ β (p108_range _ _ p n) n).2.mpr hend

end Audit.A11438

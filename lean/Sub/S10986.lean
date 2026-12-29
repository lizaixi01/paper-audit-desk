import Audit.A10907
import Audit.A10907s13
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10986

open Audit.A10907s13 Real Set

private theorem envelopeDiff {μ L x : ℝ} (h : 0 ≤ μ) (b : μ < 1)
    (l : 0 < L) (hx : x ∈ Icc 0 L) :
    0 < envelope μ L x ∧
    HasDerivAt (envelope μ L)
      (μ * L * (6 * μ * L * x - (2*L^2 - (1-μ^2))) /
        ((1-μ^2) * ((L-μ*x)*√(1+(4*μ*L/(1-μ^2))*x))^2 * √(1+(4*μ*L/(1-μ^2))*x))) x := by
  have hd : 0 < 1 - μ^2 := by nlinarith
  have hL : 0 < L - μ*x := by
    nlinarith only [mul_le_mul_of_nonneg_left hx.2 h,mul_lt_mul_of_pos_right b l]
  let d := 1-μ^2
  let k := 4*μ*L/d
  let s := √(1+k*x)
  have dx : 0 ≤ x := hx.1
  have hk : 0 ≤ k := by unfold k d; positivity
  have hr : 0 < 1+k*x := by positivity
  have hs : 0 < s := Real.sqrt_pos.2 hr
  have ht : 0 < (L-μ*x)*s := mul_pos hL hs
  refine ⟨div_pos l ht, ?_⟩
  have t : HasDerivAt (fun z : ℝ => 1+k*z) k x := by
    simpa using ((hasDerivAt_id' x).const_mul k).const_add 1
  have u : HasDerivAt (fun z : ℝ => L-μ*z) (-μ) x := by
    simpa using ((hasDerivAt_id' x).const_mul μ).const_sub L
  apply ((hasDerivAt_const x L).div (u.mul (t.sqrt hr.ne')) ht.ne').congr_deriv
  change (0*((L-μ*x)*s) - L * (-μ*s + (L-μ*x)*(k/(2*s)))) / ((L-μ*x)*s)^2 =
    μ * L * (6*μ*L*x - (2*L^2-d)) / (d*((L-μ*x)*s)^2*s)
  have hs2 : s^2 = 1+k*x := Real.sq_sqrt hr.le
  have hd' : 0 < d := hd
  have he : d*k = 4*μ*L := mul_div_cancel₀ _ hd'.ne'
  field_simp
  linear_combination 2 * d * μ * L * hs2 + (3 * μ * L * x - L^2) * he

private theorem shapeLemma {μ L : ℝ} (h : 0 < μ) (b : μ < 1)
    (hy : √((1-μ^2)/2) < L) :
    ∃ c ∈ Ioc 0 L, StrictAntiOn (envelope μ L) (Icc 0 c) ∧
      StrictMonoOn (envelope μ L) (Icc c L) := by
  have l := lt_of_le_of_lt (Real.sqrt_nonneg _) hy
  have hd : 0 < 1 - μ^2 := by nlinarith
  have hc : 0 < 2*L^2 - (1-μ^2) := by
    nlinarith only [Real.sq_sqrt (show 0 ≤ (1-μ^2)/2 by positivity),
      sq_lt_sq' (show -L < √((1-μ^2)/2) by linarith [Real.sqrt_nonneg ((1-μ^2)/2)]) hy]
  have hn : 0 < 6 * μ * L := by positivity
  let u := (2*L^2 - (1-μ^2))/(6*μ*L)
  let c := min u L
  have cp : 0 < c := lt_min (div_pos hc hn) l
  have cl : c ≤ L := min_le_right _ _
  have hf : ContinuousOn (envelope μ L) (Icc 0 L) :=
    fun x hx => (envelopeDiff h.le b l hx).2.continuousAt.continuousWithinAt
  have hl {x : ℝ} (hx : x ∈ Icc 0 L) :
      0 < (1-μ^2) * ((L-μ*x)*√(1+(4*μ*L/(1-μ^2))*x))^2 * √(1+(4*μ*L/(1-μ^2))*x) := by
    have hx0 := hx.1
    have hx1 : 0 < L-μ*x := by
      nlinarith only [mul_le_mul_of_nonneg_left hx.2 h.le,mul_lt_mul_of_pos_right b l]
    positivity
  refine ⟨c,⟨cp, cl⟩, ?_,?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hf.mono (Icc_subset_Icc le_rfl cl)) ?_
    rw [interior_Icc]
    intro x hx
    have xx : x ∈ Icc 0 L := ⟨hx.1.le,hx.2.le.trans cl⟩
    rw [(envelopeDiff h.le b l xx).2.deriv]
    refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) ?_) (hl xx)
    rw [sub_neg,mul_comm _ x]
    exact (lt_div_iff₀ hn).mp (hx.2.trans_le (min_le_left _ _))
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf.mono (Icc_subset_Icc cp.le le_rfl)) ?_
    rw [interior_Icc]
    intro x hx
    have xx : x ∈ Icc 0 L := ⟨cp.le.trans hx.1.le, hx.2.le⟩
    rw [(envelopeDiff h.le b l xx).2.deriv]
    refine div_pos (mul_pos (by positivity) ?_) (hl xx)
    rw [sub_pos,mul_comm _ x]
    exact (div_lt_iff₀ hn).mp ((min_lt_iff.mp hx.1).resolve_right hx.2.not_gt)

theorem solution : Audit.A10907.claim_13 ↔ Audit.A10907s13.claim_1 := by
  constructor
  · intro h m X hm hm' hx
    obtain ⟨hp,⟨c,hc,h₁,h₂,_⟩,he,h0,hX,hd⟩ := h m X hm hm' hx
    refine ⟨hp,⟨c,hc,h₁,h₂⟩,he,h0,hX,?_⟩
    rw [neg_div]
    exact hd.hasDerivWithinAt
  · intro h m X hm hm' hx
    obtain ⟨hp,⟨c,hc,h₁,h₂⟩,he,h0,hX,hd⟩ := h m X hm hm' hx
    have l := lt_of_le_of_lt (Real.sqrt_nonneg _) hx
    refine ⟨hp,?_,he,h0,hX,?_⟩
    · by_cases ht : 0 < m
      · obtain ⟨w, hw, a, b⟩ := shapeLemma ht hm' hx
        exact ⟨w,hw,a.antitoneOn,b.monotoneOn,fun _ => ⟨a,b⟩⟩
      · exact ⟨c,hc,h₁,h₂,fun hk => (ht hk).elim⟩
    · have u := (envelopeDiff hm hm' l (show (0:ℝ) ∈ Icc 0 X from ⟨le_rfl,l.le⟩)).2
      have pd : UniqueDiffWithinAt ℝ (Icc 0 X) 0 := uniqueDiffOn_Icc l 0 ⟨le_rfl,l.le⟩
      have z := (hd.derivWithin pd).symm.trans (u.hasDerivWithinAt.derivWithin pd)
      rw [← neg_div, z]
      exact u

end Sub.S10986

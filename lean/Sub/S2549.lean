import Mathlib.Tactic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import Audit.A2540

set_option autoImplicit false

namespace Sub.S2549

open Audit.A2540
/-
Zero-free-region certificate adapted for version 4.36 from Yin-Kai Yu et al., record-96308-v26/Solution.lean.
https://github.com/YinkaiYu/riemann-hypothesis-zero-free-region-lean4

MIT License

Copyright (c) 2026 Yin-Kai Yu (余荫铠) and the DeepSeek Harness RH-Core1 research track

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
open Filter
open scoped Topology
theorem zt_mero (s : ℂ) : MeromorphicAt riemannZeta s := by
  by_cases h : s = 1
  · subst s
    have H : MeromorphicAt (fun s : ℂ => (s - 1)⁻¹ * riemannZeta₁ s) 1 := by
      apply MeromorphicAt.mul
      · exact (show AnalyticAt ℂ (fun s : ℂ => s - 1) 1 by fun_prop).meromorphicAt.inv
      · exact (differentiable_riemannZeta₁.analyticAt 1).meromorphicAt
    apply H.congr
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (riemannZeta_eq_inv_sub_mul hz).symm
  · exact (analyticOn_riemannZeta s (by simpa using h)).meromorphicAt
theorem zt_order : meromorphicOrderAt riemannZeta 1 = (-1 : ℤ) := by
  refine (meromorphicOrderAt_eq_int_iff (zt_mero 1)).2 ⟨riemannZeta₁,
    differentiable_riemannZeta₁.analyticAt 1, by simp, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  simpa only [zpow_neg, zpow_one, smul_eq_mul] using riemannZeta_eq_inv_sub_mul hz
set_option maxHeartbeats 1000000 in
theorem zt_compact_data (T : ℝ) (_hT : 0 ≤ T) :
    ∃ β₁ C : ℝ, 0 < β₁ ∧ 0 < C ∧ ∀ β : ℝ, 0 < β → β ≤ β₁ →
      ∀ s ∈ gtZeroFreeRegion β, s ≠ 1 → |s.im| ≤ T → riemannZeta s ≠ 0 ∧
      ‖riemannZeta s - 1 / (s - 1)‖ ≤ C * Real.log (|s.im| + 2) ∧
      ‖(riemannZeta s)⁻¹‖ ≤ C * Real.log (|s.im| + 2) := by
  let conv : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let K := conv '' (Set.Icc (1 : ℝ) 10 ×ˢ Set.Icc (-T) T)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by dsimp [conv]; fun_prop)
  let U : Set ℂ := {s | riemannZeta₁ s ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const
  have hin : K ⊆ U := by
    rintro _ ⟨⟨r,t⟩, ⟨⟨hr₁, _⟩, _⟩, rfl⟩
    change riemannZeta₁ (conv (r,t)) ≠ 0
    by_cases hs : conv (r,t) = 1
    · simp [hs]
    · have hf : riemannZeta (conv (r,t)) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by
        simpa [conv, Complex.mul_re] using hr₁)
      rw [riemannZeta_eq_inv_sub_mul hs] at hf
      exact right_ne_zero_of_mul hf
  obtain ⟨ε, hε, hε'⟩ := hK.exists_cthickening_subset_open hU hin
  let K' := Metric.cthickening ε K
  have hK' : IsCompact K' := hK.cthickening
  have hne (s : ℂ) (hs : s ∈ K') : riemannZeta₁ s ≠ 0 := hε' hs
  let F : ℂ → ℂ := fun s => (s - 1) * (riemannZeta₁ s)⁻¹
  have hF : ContinuousOn F K' := (continuous_id.sub continuous_const).continuousOn.mul
    (differentiable_riemannZeta₁.continuous.continuousOn.inv₀ hne)
  have hζ₀ : ContinuousOn (fun s => ‖riemannZeta₀ s‖) K' := differentiable_riemannZeta₀.continuous.norm.continuousOn
  obtain ⟨M₀, hM₀⟩ := hK'.bddAbove_image hζ₀
  obtain ⟨M₁, hM₁⟩ := hK'.bddAbove_image hF.norm
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M := max 1 (max M₀ M₁)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨ε * Real.log 2, M / Real.log 2, mul_pos hε hl, div_pos hM hl, ?_⟩
  intro β hβ hβ₁ s hs hs₁ ht
  let z := conv (max 1 s.re, s.im)
  have hz : z ∈ K := by
    refine ⟨(max 1 s.re, s.im), ⟨⟨le_max_left _ _, max_le (by norm_num) hs.1⟩, abs_le.mp ht⟩, rfl⟩
  have hlog : 0 < Real.log (|s.im| + 2) := Real.log_pos (by linarith [abs_nonneg s.im])
  have hlog₂ : Real.log 2 ≤ Real.log (|s.im| + 2) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hbnd : β / Real.log (|s.im| + 2) ≤ ε := (div_le_iff₀ hlog).2
    (hβ₁.trans (mul_le_mul_of_nonneg_left hlog₂ hε.le))
  have hdist : dist s z ≤ ε := by
    have H : s - z = ((s.re - max 1 s.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [conv, z, Complex.mul_re, Complex.mul_im]
    rw [Complex.dist_eq, H, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (le_max_right _ _))]
    have hleft := hs.2
    have hm : max 1 s.re ≤ s.re + ε := max_le (by linarith) (by linarith)
    linarith
  have hsk : s ∈ K' := Metric.cthickening_subset_of_subset ε (Set.singleton_subset_iff.mpr hz)
    (by rw [Metric.cthickening_singleton z hε.le]; exact hdist)
  have hζne := hne s hsk
  have hζeq := riemannZeta_eq_inv_sub_mul hs₁
  have hg : (riemannZeta s)⁻¹ = F s := by
    dsimp [F]
    rw [hζeq, mul_inv_rev, inv_inv, mul_comm]
  have hrem := riemannZeta_eq_inv_sub_add hs₁
  have hM' : M ≤ M / Real.log 2 * Real.log (|s.im| + 2) := by
    have H : M / Real.log 2 * Real.log 2 ≤ M / Real.log 2 * Real.log (|s.im| + 2) :=
      mul_le_mul_of_nonneg_left hlog₂ (div_nonneg hM.le hl.le)
    simpa [div_mul_cancel₀ _ hl.ne'] using H
  refine ⟨hζeq ▸ mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hs₁)) hζne, ?_, ?_⟩
  · rw [hrem, one_div, add_sub_cancel_left]
    exact (hM₀ (Set.mem_image_of_mem _ hsk)).trans ((le_max_left M₀ M₁).trans ((le_max_right _ _).trans hM'))
  · rw [hg]
    exact (hM₁ (Set.mem_image_of_mem _ hsk)).trans ((le_max_right M₀ M₁).trans ((le_max_right _ _).trans hM'))
set_option maxHeartbeats 1000000 in
theorem zt_from_tail
    (h : ∃ β₁ T C : ℝ, 0 < β₁ ∧ 0 ≤ T ∧ 0 < C ∧
      ∀ s ∈ gtZeroFreeRegion β₁, s ≠ 1 → T ≤ |s.im| → riemannZeta s ≠ 0 ∧
      ‖riemannZeta s - 1 / (s - 1)‖ ≤ C * Real.log (|s.im| + 2) ∧
      ‖(riemannZeta s)⁻¹‖ ≤ C * Real.log (|s.im| + 2)) : claim_25 := by
  obtain ⟨β₁,T,C₁,hβ₁,hT,hC₁,h₁⟩ := h
  obtain ⟨β₂,C₂,hβ₂,hC₂,h₂⟩ := zt_compact_data T hT
  let β₀ := min (1 / 2) (min β₁ β₂)
  refine ⟨β₀, lt_min (by norm_num) (lt_min hβ₁ hβ₂),
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro β hβ hβ₀
  have hle₁ := hβ₀.le.trans ((min_le_right _ _).trans (min_le_left β₁ β₂))
  have hle₂ := hβ₀.le.trans ((min_le_right _ _).trans (min_le_right β₁ β₂))
  have hset : gtZeroFreeRegion β ⊆ gtZeroFreeRegion β₁ := by
    intro s hs
    have H : β / Real.log (|s.im| + 2) ≤ β₁ / Real.log (|s.im| + 2) :=
      div_le_div_of_nonneg_right hle₁ (Real.log_nonneg (by linarith [abs_nonneg s.im]))
    exact ⟨hs.1, by linarith [hs.2]⟩
  have result (s : ℂ) (hs : s ∈ gtZeroFreeRegion β) (hs₁ : s ≠ 1) : riemannZeta s ≠ 0 ∧
      ‖riemannZeta s - 1 / (s - 1)‖ ≤ max C₁ C₂ * Real.log (|s.im| + 2) ∧
      ‖(riemannZeta s)⁻¹‖ ≤ max C₁ C₂ * Real.log (|s.im| + 2) := by
    have hlog := Real.log_nonneg (show 1 ≤ |s.im| + 2 by linarith [abs_nonneg s.im])
    rcases le_total T |s.im| with ht | ht
    · obtain ⟨h₁s,h₁a,h₁b⟩ := h₁ s (hset hs) hs₁ ht
      exact ⟨h₁s, h₁a.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog),
        h₁b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)⟩
    · obtain ⟨h₂s,h₂a,h₂b⟩ := h₂ β hβ hle₂ s hs hs₁ ht
      exact ⟨h₂s, h₂a.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog),
        h₂b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog)⟩
  refine ⟨fun s _ => zt_mero s, zt_order, fun s hs hs₁ =>
    ⟨analyticOn_riemannZeta s (by simpa using hs₁), (result s hs hs₁).1⟩,
    max C₁ C₂, hC₁.trans_le (le_max_left _ _), fun s hs hs₁ => (result s hs hs₁).2⟩
open scoped ComplexConjugate
noncomputable def zL (x t : ℝ) : ℂ :=
  (x : ℂ) + (t : ℂ) * Complex.I
@[simp] theorem zL_re (x t : ℝ) : (zL x t).re = x := by
  simp [zL, Complex.mul_re]
@[simp] theorem zL_im (x t : ℝ) : (zL x t).im = t := by
  simp [zL, Complex.mul_im]
theorem zL_eta (z : ℂ) : zL z.re z.im = z := by
  apply Complex.ext <;> simp
theorem zt_gap_compare (a b y : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2*a) :
    a/(a^2+y^2) ≤ 2*(b/(b^2+y^2)) := by
  have hb' : 0 < b := ha.trans_le hab
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg (mul_nonneg ha.le hb'.le) (sub_nonneg.mpr hb),
    mul_nonneg (show 0 ≤ 2*b-a by linarith) (sq_nonneg y)]
theorem zt_inv_re_compare (x v t : ℝ) (ρ : ℂ) (hx : x ≤ v) (hρ : ρ.re < x)
    (hv : v-ρ.re ≤ 2*(x-ρ.re)) :
    ((zL x t - ρ)⁻¹).re ≤ 2*((zL v t - ρ)⁻¹).re := by
  simpa [Complex.inv_re, Complex.normSq_apply, pow_two] using
    zt_gap_compare (x-ρ.re) (v-ρ.re) (t-ρ.im) (sub_pos.mpr hρ) (by linarith) hv
theorem zt_window_re_le (S : Finset ℂ) (m : ℂ → ℕ) (f : ℂ → ℂ)
    (x v t H : ℝ) (hx : x ≤ v)
    (hgap : ∀ ρ ∈ S, ρ.re < x ∧ v-ρ.re ≤ 2*(x-ρ.re))
    (hex : ‖f (zL x t) -
      ∑ ρ ∈ S, (m ρ : ℂ)/(zL x t - ρ)‖ ≤ H)
    (hev : ‖f (zL v t) -
      ∑ ρ ∈ S, (m ρ : ℂ)/(zL v t - ρ)‖ ≤ H) :
    (f (zL x t)).re ≤ 2*(f (zL v t)).re + 3*H := by
  classical
  let b (u : ℝ) (ρ : ℂ) := ((m ρ : ℂ)/(zL u t - ρ)).re
  have hb (u : ℝ) (ρ : ℂ) : b u ρ = (m ρ : ℝ)*((zL u t - ρ)⁻¹).re := by
    simp [b, div_eq_mul_inv, Complex.mul_re]
  have hb' : ∑ ρ ∈ S, b x ρ ≤ 2*(∑ ρ ∈ S, b v ρ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ hmem
    rw [hb, hb]
    have hp := zt_inv_re_compare x v t ρ hx (hgap ρ hmem).1 (hgap ρ hmem).2
    nlinarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (m ρ) : (0:ℝ) ≤ m ρ)]
  have h1 := (Complex.abs_re_le_norm _).trans hex
  have h2 := (Complex.abs_re_le_norm _).trans hev
  simp only [Complex.sub_re, Complex.re_sum] at h1 h2
  linarith only [(abs_le.mp h1).2, (abs_le.mp h2).1, hb']
set_option maxHeartbeats 1000000 in
theorem zt_inverse_transport (f : ℂ → ℂ) (t u v B : ℝ) (huv : u ≤ v)
    (hd : ∀ x ∈ Set.Icc u v, DifferentiableAt ℂ f (zL x t))
    (hne : ∀ x ∈ Set.Icc u v, f (zL x t) ≠ 0)
    (hB : ∀ x ∈ Set.Icc u v,
      (deriv f (zL x t)/f (zL x t)).re ≤ B) :
    ‖(f (zL u t))⁻¹‖ ≤
      Real.exp (B*(v-u))*‖(f (zL v t))⁻¹‖ := by
  let F := fun x => f (zL x t)
  let G := fun x => Real.log ‖F x‖ - B*x
  have hc (x : ℝ) (hx : x ∈ Set.Icc u v) :
      HasDerivAt F (deriv f (zL x t)) x := by
    have hx' : HasDerivAt (fun z : ℂ => z + (t:ℂ)*Complex.I) 1 (x:ℂ) :=
      (hasDerivAt_id (x:ℂ)).add_const _
    have hz : HasDerivAt (fun z : ℂ => f (z + (t:ℂ)*Complex.I))
        (deriv f (zL x t)) (x:ℂ) := by
      simpa only [Function.comp_def, mul_one] using (hd x hx).hasDerivAt.comp (x:ℂ) hx'
    simpa only [F, zL] using hz.comp_ofReal
  have hG (x : ℝ) (hx : x ∈ Set.Icc u v) : HasDerivAt G
      ((deriv f (zL x t)/F x).re - B) x := by
    have hs := (hc x hx).norm_sq
    have hz : 0 < ‖F x‖ := norm_pos_iff.mpr (hne x hx)
    have hn : ‖F x‖^2 ≠ 0 := (sq_pos_of_pos hz).ne'
    have hlog := ((hs.log hn).const_mul (1/2 : ℝ)).sub ((hasDerivAt_id x).const_mul B)
    convert hlog using 1
    · funext y
      simp only [G, Real.log_pow, Nat.cast_ofNat, id_eq, Pi.sub_apply]
      ring
    · rw [Complex.div_re, ← Complex.sq_norm, Complex.inner]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
  have hm : AntitoneOn G (Set.Icc u v) :=
    antitoneOn_of_deriv_nonpos (convex_Icc u v) (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hG x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        rw [(hG x hx').deriv]
        exact sub_nonpos.mpr (hB x hx'))
  have h := hm (by exact ⟨le_rfl, huv⟩) (by exact ⟨huv, le_rfl⟩) huv
  have hvpos : 0 < ‖F v‖ := norm_pos_iff.mpr (hne v ⟨huv, le_rfl⟩)
  have hupos : 0 < ‖F u‖ := norm_pos_iff.mpr (hne u ⟨le_rfl, huv⟩)
  have hh : Real.log ‖F v‖ ≤ B*(v-u)+Real.log ‖F u‖ := by dsimp [G] at h; linarith
  have hh' := Real.exp_le_exp.mpr hh
  rw [Real.exp_log hvpos, Real.exp_add, Real.exp_log hupos] at hh'
  rw [norm_inv, norm_inv, ← one_div ‖F u‖, ← one_div ‖F v‖, mul_one_div]
  exact (div_le_div_iff₀ hupos hvpos).mpr (by rw [one_mul]; exact hh')
open scoped ArithmeticFunction.Moebius ComplexOrder
open ArithmeticFunction
theorem zt_LSeries_major (F G : ℕ → ℂ) (a : ℝ) (z : ℂ)
    (ha : a ≤ z.re) (hF : LSeriesSummable F z) (hG : LSeriesSummable G (a : ℂ))
    (hFG : ∀ n, ‖F n‖ ≤ ‖G n‖) (hg : ∀ n, 0 ≤ G n) :
    ‖LSeries F z‖ ≤ ‖LSeries G (a : ℂ)‖ := by
  have hterm (n : ℕ) :
      ‖LSeries.term F z n‖ ≤ ‖LSeries.term G (a : ℂ) n‖ :=
    (LSeries.norm_term_le z (hFG n)).trans
      (LSeries.norm_term_le_of_re_le_re G (by simpa using ha) n)
  calc
    _ ≤ ∑' n, ‖LSeries.term F z n‖ := norm_tsum_le_tsum_norm hF.norm
    _ ≤ ∑' n, ‖LSeries.term G (a : ℂ) n‖ := Summable.tsum_le_tsum hterm hF.norm hG.norm
    _ = (LSeries G (a : ℂ)).re := by
      unfold LSeries
      rw [Complex.re_tsum hG]
      congr 1
      funext n
      have ht := Complex.eq_coe_norm_of_nonneg (LSeries.term_nonneg (hg n) a)
      exact (congrArg Complex.re ht).symm
    _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
theorem zt_anchor_comparison (a : ℝ) (ha : 1 < a) (z : ℂ) (hz : a ≤ z.re) :
    ‖riemannZeta z‖ ≤ ‖riemannZeta (a:ℂ)‖ ∧
    ‖(riemannZeta z)⁻¹‖ ≤ ‖riemannZeta (a:ℂ)‖ ∧
    ‖deriv riemannZeta z / riemannZeta z‖ ≤
      ‖deriv riemannZeta (a:ℂ) / riemannZeta (a:ℂ)‖ := by
  have hz1 : 1 < z.re := ha.trans_le hz
  have ha1 : 1 < (a:ℂ).re := by simpa
  have hg : ∀ _n : ℕ, (0:ℂ) ≤ (1:ℂ) := fun _ => zero_le_one
  have hza := (LSeries_one_eq_riemannZeta ha1).symm
  have hzz := (LSeries_one_eq_riemannZeta hz1).symm
  have hSumA := LSeriesSummable_one_iff.mpr ha1
  refine ⟨?_, ?_, ?_⟩
  · rw [hza, hzz]
    exact zt_LSeries_major 1 1 a z hz (LSeriesSummable_one_iff.mpr hz1)
      hSumA (fun _ => le_rfl) hg
  · rw [hza, hzz]
    let U : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
    have hx : LSeries 1 z ≠ 0 := by
      rw [LSeries_one_eq_riemannZeta hz1]
      exact riemannZeta_ne_zero_of_one_lt_re hz1
    have hmu' : LSeries 1 z * LSeries U z = 1 := LSeries_one_mul_Lseries_moebius hz1
    have hmu : LSeries U z = (LSeries 1 z)⁻¹ := by
      have h := congrArg (fun w : ℂ => (LSeries 1 z)⁻¹*w) hmu'
      simpa only [← mul_assoc, inv_mul_cancel₀ hx, one_mul, mul_one] using h
    rw [← hmu]
    apply zt_LSeries_major _ _ a z hz
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hz1) hSumA _ hg
    intro n
    change ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ ‖(1:ℂ)‖
    rw [norm_one, Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  · have hΛ (s : ℂ) (hs : 1 < s.re) :
        ‖deriv riemannZeta s / riemannZeta s‖ =
          ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖ := by
      rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div, norm_neg]
    rw [hΛ z hz1, hΛ _ ha1]
    apply zt_LSeries_major _ _ a z hz
      (LSeriesSummable_vonMangoldt hz1) (LSeriesSummable_vonMangoldt ha1) (fun _ => le_rfl)
    intro n
    exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
theorem zt_anchor_growth (b : ℝ) (hb : 0 < b) :
    ∃ C L₀ : ℝ, 0 < C ∧ ∀ L ≥ L₀, ∀ z : ℂ, 1+b/L ≤ z.re →
      ‖riemannZeta z‖ ≤ C*L ∧ ‖(riemannZeta z)⁻¹‖ ≤ C*L ∧
      ‖deriv riemannZeta z / riemannZeta z‖ ≤ C*L := by
  let a (L : ℝ) : ℝ := 1+b/L
  have ha (L : ℝ) (hL : 0 < L) : 1 < a L := by
    dsimp [a]
    linarith only [div_pos hb hL]
  have hLim : Tendsto (fun L : ℝ => (a L : ℂ)) atTop (𝓝 (1:ℂ)) := by
    have hR : Tendsto a atTop (𝓝 (1:ℝ)) := by
      simpa [a, div_eq_mul_inv] using
        ((tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)).const_mul b).const_add 1
    simpa using hR.ofReal
  have hLim' : Tendsto (fun L : ℝ => (a L : ℂ)) atTop (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hLim, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simpa using (ha L hL).ne'
  obtain ⟨C₀, hC₀, hO₀⟩ := (isBigO_riemannZeta_sub_one_div (F := ℂ)).exists_pos
  obtain ⟨C₁, hC₁, hO₁⟩ := log_deriv_riemannZeta_add_inv_sub_bounded.exists_pos
  let C := max C₀ C₁+b⁻¹
  have hC : 0 < C := add_pos_of_pos_of_nonneg (hC₀.trans_le (le_max_left _ _)) (inv_nonneg.mpr hb.le)
  refine ⟨C, ?_⟩
  suffices h : ∀ᶠ L : ℝ in atTop, ∀ z : ℂ, 1+b/L ≤ z.re →
      ‖riemannZeta z‖ ≤ C*L ∧ ‖(riemannZeta z)⁻¹‖ ≤ C*L ∧
      ‖deriv riemannZeta z / riemannZeta z‖ ≤ C*L by
    obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp h
    exact ⟨L₀,hC,hL₀⟩
  filter_upwards [hLim.eventually hO₀.bound, hLim'.eventually hO₁.bound, eventually_ge_atTop (1:ℝ)]
    with L h0 h1 hL
  intro z hz
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hs : (a L : ℂ) - 1 = ((b/L:ℝ) : ℂ) := by
    push_cast
    simp [a]
  have hInv : ‖((a L : ℂ)-1)⁻¹‖ = b⁻¹*L := by
    rw [hs, norm_inv, Complex.norm_of_nonneg (div_nonneg hb.le hLpos.le)]
    rw [inv_div, div_eq_mul_inv, mul_comm]
  have h0' : ‖riemannZeta (a L:ℂ) - ((a L:ℂ)-1)⁻¹‖ ≤ C₀ := by simpa [one_div] using h0
  have h1' : ‖deriv riemannZeta (a L:ℂ)/riemannZeta (a L:ℂ) + ((a L:ℂ)-1)⁻¹‖ ≤ C₁ := by
    simpa using h1
  have g0 : ‖riemannZeta (a L:ℂ)‖ ≤ C*L := by
    have h0tri := norm_add_le (riemannZeta (a L:ℂ)-((a L:ℂ)-1)⁻¹) (((a L:ℂ)-1)⁻¹)
    rw [sub_add_cancel, hInv] at h0tri
    dsimp [C]
    nlinarith only [h0', h0tri, mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) hLpos.le,
      mul_le_mul_of_nonneg_left hL hC₀.le]
  have g1 : ‖deriv riemannZeta (a L:ℂ)/riemannZeta (a L:ℂ)‖ ≤ C*L := by
    have h1tri := norm_sub_le (deriv riemannZeta (a L:ℂ)/riemannZeta (a L:ℂ) +
      ((a L:ℂ)-1)⁻¹) (((a L:ℂ)-1)⁻¹)
    rw [add_sub_cancel_right, hInv] at h1tri
    dsimp [C]
    nlinarith only [h1', h1tri, mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) hLpos.le,
      mul_le_mul_of_nonneg_left hL hC₁.le]
  obtain ⟨gza,gzi,gzl⟩ := zt_anchor_comparison (a L) (ha L hLpos) z hz
  exact ⟨gza.trans g0,gzi.trans g0,gzl.trans g1⟩
noncomputable def zW (t : ℝ) : ℝ := Real.log (|t|+2)
def ztWindow (b T H : ℝ) : Prop :=
  ∀ t : ℝ, T ≤ |t| → ∃ (S : Finset ℂ) (m : ℂ → ℕ),
    (∀ ρ ∈ S, ρ.re ≤ 1-3*b/zW t) ∧
    ∀ x ∈ Set.Icc (1-b/zW t) (1+b/zW t),
      ‖deriv riemannZeta (zL x t) / riemannZeta (zL x t) -
        ∑ ρ ∈ S, (m ρ : ℂ)/(zL x t-ρ)‖ ≤ H*zW t
set_option maxHeartbeats 1000000 in
theorem zt_finish (b T H M : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) (hH : 0 < H) (hM : 0 < M)
    (hWindow : ztWindow b T H)
    (hZero : ∀ s ∈ gtZeroFreeRegion b, T ≤ |s.im| → s ≠ 1 → riemannZeta s ≠ 0)
    (hUpper : ∀ s ∈ gtZeroFreeRegion b, T ≤ |s.im| → ‖riemannZeta s‖ ≤ M*zW s.im) :
    ∃ β₁ T' C : ℝ, 0 < β₁ ∧ 0 ≤ T' ∧ 0 < C ∧
      ∀ s ∈ gtZeroFreeRegion β₁, s ≠ 1 → T' ≤ |s.im| → riemannZeta s ≠ 0 ∧
      ‖riemannZeta s - 1/(s-1)‖ ≤ C*Real.log (|s.im|+2) ∧
      ‖(riemannZeta s)⁻¹‖ ≤ C*Real.log (|s.im|+2) := by
  obtain ⟨C₀,L₀,hC₀,hAnchor⟩ := zt_anchor_growth b hb
  let P := 2*C₀+3*H
  let C₁ := Real.exp (P*(2*b))*C₀
  let T' := max T (Real.exp (max 1 L₀))
  let C := max (M+1) C₁
  have hP : 0 < P := by dsimp [P]; positivity
  have hC₁ : C₀ ≤ C₁ := by
    dsimp [C₁]
    exact le_mul_of_one_le_left hC₀.le
      (Real.one_le_exp_iff.mpr (mul_nonneg hP.le (mul_nonneg (by norm_num) hb.le)))
  have hT' : 1 ≤ T' := (Real.one_le_exp_iff.mpr (zero_le_one.trans (le_max_left _ _))).trans
    (le_max_right _ _)
  refine ⟨b,T',C,hb,zero_le_one.trans hT', (show 0<M+1 by linarith).trans_le (le_max_left _ _), ?_⟩
  intro s hs hs₁ hheight
  let t := s.im
  let W := zW t
  let u := s.re
  let v := 1+b/W
  have ht : T ≤ |t| := (le_max_left _ _).trans hheight
  have ht1 : 1 ≤ |t| := hT'.trans hheight
  have hWbig : max 1 L₀ ≤ W := by
    have h := Real.log_le_log (Real.exp_pos (max 1 L₀)) (show Real.exp (max 1 L₀) ≤ |t|+2 by
      linarith only [((le_max_right T (Real.exp (max 1 L₀))).trans hheight)])
    simpa [W, zW] using h
  have hW1 : 1 ≤ W := (le_max_left _ _).trans hWbig
  have hW0 : 0 < W := zero_lt_one.trans_le hW1
  have hWb : 0 < b/W := div_pos hb hW0
  have hL₀ : L₀ ≤ W := (le_max_right _ _).trans hWbig
  have h1v : 1 < v := by dsimp [v]; linarith only [hWb]
  have hv10 : v ≤ 10 := by
    have H' : b/W ≤ 1 := (div_le_iff₀ hW0).mpr (by linarith only [hW1,hb1])
    dsimp [v]
    linarith only [H']
  have hn : riemannZeta s ≠ 0 := hZero s hs ht hs₁
  have hUpper' : ‖riemannZeta s - 1/(s-1)‖ ≤ C*W := by
    have hnorm : 1 ≤ ‖s-1‖ := ht1.trans (by simpa [t] using Complex.abs_im_le_norm (s-1))
    have hinv : ‖1/(s-1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      exact (div_le_iff₀ (zero_lt_one.trans_le hnorm)).mpr (by simpa using hnorm)
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add (hUpper s hs ht) hinv).trans
      ((show M*W+1 ≤ (M+1)*W by linarith only [hW1]).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hW0.le))
  refine ⟨hn,hUpper',?_⟩
  by_cases hright : v ≤ u
  · exact ((hAnchor W hL₀ s hright).2.1).trans
      (mul_le_mul_of_nonneg_right (hC₁.trans (le_max_right _ _)) hW0.le)
  have huv : u ≤ v := le_of_not_ge hright
  have hxlow : 1-b/W ≤ u := hs.2
  have hh (x : ℝ) (hx : x ∈ Set.Icc u v) : zL x t ∈ gtZeroFreeRegion b :=
    ⟨by simpa using hx.2.trans hv10, by simpa [W,zW] using hxlow.trans hx.1⟩
  have hn1 (x : ℝ) : zL x t ≠ 1 := fun h => by
    have hz : t = 0 := by simpa using congrArg Complex.im h
    norm_num [hz] at ht1
  obtain ⟨S,m,hLeft,hError⟩ := hWindow t ht
  have hLv : (deriv riemannZeta (zL v t)/riemannZeta (zL v t)).re ≤ C₀*W :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      (hAnchor W hL₀ (zL v t) (by simp [v])).2.2)
  have hDer (x : ℝ) (hx : x ∈ Set.Icc u v) :
      (deriv riemannZeta (zL x t)/riemannZeta (zL x t)).re ≤ P*W := by
    have hg (ρ : ℂ) (hρ : ρ ∈ S) : ρ.re < x ∧ v-ρ.re ≤ 2*(x-ρ.re) := by
      have hm := hLeft ρ hρ
      rw [mul_div_assoc] at hm
      exact ⟨by linarith only [hm,hWb,hxlow,hx.1], by dsimp [v]; linarith only [hm,hxlow,hx.1]⟩
    have hxE := hError x ⟨hxlow.trans hx.1,hx.2⟩
    have hvE := hError v ⟨hxlow.trans huv,le_rfl⟩
    have h := zt_window_re_le S m (fun z => deriv riemannZeta z/riemannZeta z)
      x v t (H*W) hx.2 hg hxE hvE
    dsimp [P]
    linarith only [h,hLv]
  have hTransport := zt_inverse_transport riemannZeta t u v (P*W) huv
    (fun x _ => (analyticOn_riemannZeta _ (by simpa using hn1 x)).differentiableAt)
    (fun x hx => hZero _ (hh x hx) (by simpa using ht) (hn1 x)) hDer
  have hA := (hAnchor W hL₀ (zL v t) (by simp [v])).2.1
  have hWidth : (P*W)*(v-u) ≤ P*(2*b) := by
    have hw : v-u ≤ 2*(b/W) := by dsimp [v]; linarith only [hxlow]
    have hj := mul_le_mul_of_nonneg_left hw (mul_nonneg hP.le hW0.le)
    convert hj using 1
    field_simp
  have hE := Real.exp_le_exp.mpr hWidth
  have hS : zL u t = s := zL_eta s
  rw [hS] at hTransport
  have H' := mul_le_mul hE hA (norm_nonneg _) (Real.exp_pos _).le
  change ‖(riemannZeta s)⁻¹‖ ≤ C*W
  exact hTransport.trans (H'.trans_eq (by simp [C₁, mul_assoc])) |>.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hW0.le)
open scoped Topology
open Filter
private theorem zt_gauss_comp (x : ℝ) :
    (|x|+1)^2 * Real.exp (-(x^2)) ≤ 2 := by
  have h : (|x|+1)^2 ≤ 2*Real.exp (x^2) := by
    nlinarith only [Real.add_one_le_exp (x^2), sq_abs x, sq_nonneg (|x|-1)]
  rw [Real.exp_neg]
  exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr h
set_option maxHeartbeats 1000000 in
theorem zt_upper_from_polynomial
    (hPoly : ∀ z : ℂ, 1/2 ≤ z.re → ‖riemannZeta₁ z‖ ≤ (2*‖z‖+2)^2) :
    ∃ T M : ℝ, 1 ≤ T ∧ 0 < M ∧ ∀ s ∈ gtZeroFreeRegion 1, T ≤ |s.im| →
      ‖riemannZeta s‖ ≤ M*zW s.im := by
  obtain ⟨A,L₀,hA,hAnchor⟩ := zt_anchor_growth 1 zero_lt_one
  let R₀ := Real.exp (max 2 L₀)
  let D := max (32*Real.exp 4) (2*Real.exp 4*A)
  have hD : 0 < D := (by positivity : (0:ℝ) < 32*Real.exp 4).trans_le (le_max_left _ _)
  have hR₀ : 1 ≤ R₀ := Real.one_le_exp_iff.mpr ((by norm_num : (0:ℝ)≤2).trans (le_max_left _ _))
  refine ⟨R₀, max A (3*D*Real.exp 4), hR₀, hA.trans_le (le_max_left _ _), ?_⟩
  intro s hs ht
  let t := s.im
  let R := |t|+2
  let W := zW t
  have hR : 2 ≤ R := by dsimp [R]; linarith only [abs_nonneg t]
  have hRp : 0 < R := (by norm_num : (0:ℝ)<2).trans_le hR
  have hT : 1 ≤ |t| := hR₀.trans ht
  have hRT : R ≤ 3*|t| := by dsimp [R]; linarith
  have hW : max 2 L₀ ≤ W := by
    have h := Real.log_le_log (Real.exp_pos (max 2 L₀)) (show R₀ ≤ R by
      dsimp [R]; linarith only [ht])
    simpa [R₀, W, R, zW] using h
  have hW₂ : 2 ≤ W := (le_max_left _ _).trans hW
  have hW₁ : 1 ≤ W := (by norm_num : (1:ℝ)≤2).trans hW₂
  have hW₀ : 0 < W := zero_lt_one.trans_le hW₁
  have hLW : L₀ ≤ W := (le_max_right _ _).trans hW
  let v := 1+1/W
  have hv : 1 < v := by dsimp [v]; linarith [div_pos zero_lt_one hW₀]
  have hv₂ : v ≤ 2 := by dsimp [v]; have := (div_le_iff₀ hW₀).mpr (by simpa using hW₁ : (1:ℝ)≤1*W); linarith
  by_cases hvs : v ≤ s.re
  · exact (hAnchor W hLW s hvs).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW₀.le)
  have hsl : 1-1/W ≤ s.re := hs.2
  have hsL : 1/2 ≤ s.re := by
    have h : 1/W ≤ (1/2:ℝ) := (div_le_iff₀ hW₀).mpr (by linarith only [hW₂])
    linarith only [h,hsl]
  have hsR : s.re ≤ v := le_of_not_ge hvs
  have hvh : 1/2 < v := (by norm_num : (1/2:ℝ)<1).trans hv
  let G : ℂ → ℂ := fun z => riemannZeta₁ z * Complex.exp ((z-(t:ℂ)*Complex.I)^2)
  have hGd : Differentiable ℂ G := by
    dsimp [G]
    exact differentiable_riemannZeta₁.mul (by fun_prop)
  have hG (z : ℂ) (hz₁ : 1/2 ≤ z.re) (hz₂ : z.re ≤ v) :
      ‖G z‖ ≤ ‖riemannZeta₁ z‖ * (Real.exp 4 * Real.exp (-((z.im-t)^2))) := by
    have hz0 : 0 ≤ z.re := by linarith
    have hz2 : z.re ≤ 2 := hz₂.trans hv₂
    have hpow : ((z-(t:ℂ)*Complex.I)^2).re ≤ 4-(z.im-t)^2 := by
      simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, mul_one, add_zero]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz2) (by linarith : 0 ≤ 2+z.re)]
    dsimp [G]
    rw [norm_mul, Complex.norm_exp, ← Real.exp_add, ← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow) (norm_nonneg _)
  have hGglob (z : ℂ) (hz₁ : 1/2 ≤ z.re) (hz₂ : z.re ≤ v) : ‖G z‖ ≤ D*R^2 := by
    let x := z.im-t
    have hz0 : 0 ≤ z.re := by linarith
    have hz2 : z.re ≤ 2 := hz₂.trans hv₂
    have hi : |z.im| ≤ |x|+|t| := by
      simpa [x] using abs_add_le (z.im-t) t
    have hn := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hz0] at hn
    have hP : 2*‖z‖+2 ≤ 4*R*(|x|+1) := by
      dsimp [R] at *
      nlinarith only [hn,hz2,hi,abs_nonneg x,abs_nonneg t,
        mul_nonneg (abs_nonneg x) (abs_nonneg t)]
    have hP' := (hPoly z hz₁).trans (pow_le_pow_left₀ (by positivity) hP 2)
    have hC := zt_gauss_comp x
    calc
      _ ≤ ‖riemannZeta₁ z‖ * (Real.exp 4 * Real.exp (-(x^2))) := hG z hz₁ hz₂
      _ ≤ (4*R*(|x|+1))^2 * (Real.exp 4 * Real.exp (-(x^2))) :=
        mul_le_mul_of_nonneg_right hP' (by positivity)
      _ = (16*Real.exp 4*R^2) * ((|x|+1)^2 * Real.exp (-(x^2))) := by ring
      _ ≤ (16*Real.exp 4*R^2) * 2 := mul_le_mul_of_nonneg_left hC (by positivity)
      _ = (32*Real.exp 4)*R^2 := by ring
      _ ≤ D*R^2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hGright (z : ℂ) (hz : z.re = v) : ‖G z‖ ≤ D*R*W := by
    let x := z.im-t
    have hi : |z.im| ≤ |x|+|t| := by simpa [x] using abs_add_le (z.im-t) t
    have hreal : 0 ≤ z.re-1 := by linarith
    have hNorm := Complex.norm_le_abs_re_add_abs_im (z-1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      abs_of_nonneg hreal] at hNorm
    have hNz : ‖z-1‖ ≤ R*(|x|+1)^2 := by
      have hS : |x|+1 ≤ (|x|+1)^2 := by nlinarith only [sq_nonneg |x|,abs_nonneg x]
      have hZ : ‖z-1‖ ≤ R*(|x|+1) := by
        dsimp [R]
        nlinarith only [hNorm,hi,hz,hv₂,abs_nonneg x,abs_nonneg t,
          mul_nonneg (abs_nonneg x) (abs_nonneg t)]
      exact hZ.trans (mul_le_mul_of_nonneg_left hS hRp.le)
    have hzne : z ≠ 1 := fun he => by
      have h := congrArg Complex.re he
      simp [hz] at h
      linarith
    have hzζ := (hAnchor W hLW z hz.ge).1
    have heq : riemannZeta₁ z = (z-1)*riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hzne, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hzne), one_mul]
    have hC := zt_gauss_comp x
    calc
      _ ≤ ‖riemannZeta₁ z‖ * (Real.exp 4 * Real.exp (-(x^2))) := hG z (hz.symm ▸ hvh.le) hz.le
      _ ≤ (R*(|x|+1)^2*(A*W)) * (Real.exp 4 * Real.exp (-(x^2))) := by
        rw [heq, norm_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hNz hzζ (norm_nonneg _) (by positivity)) (by positivity)
      _ = (Real.exp 4*A*R*W) * ((|x|+1)^2 * Real.exp (-(x^2))) := by ring
      _ ≤ (Real.exp 4*A*R*W)*2 := mul_le_mul_of_nonneg_left hC (by positivity)
      _ = (2*Real.exp 4*A)*R*W := by ring
      _ ≤ D*R*W := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hRp.le) hW₀.le
  let B := D*R*W
  have hBp : 0 < B := by dsimp [B]; positivity
  have hLBound (z : ℂ) (hz : z.re = 1/2) : ‖G z‖ ≤ B*R := by
    refine (hGglob z hz.ge (hz.trans_le hvh.le)).trans ?_
    dsimp [B]
    nlinarith only [mul_le_mul_of_nonneg_left hW₁ (show 0 ≤ D*R^2 by positivity)]
  have hSup : BddAbove ((norm ∘ G) '' Complex.HadamardThreeLines.verticalClosedStrip (1/2) v) := by
    refine ⟨D*R^2, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hGglob z hz.1 hz.2
  have hint := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := G) (z := s) hvh ⟨hsL,hsR⟩ hGd.diffContOnCl hSup hLBound hGright
  let p := (s.re-(1/2:ℝ))/(v-1/2)
  have hp' : 1-p = (v-s.re)/(v-1/2) := by
    dsimp [p]
    apply (eq_div_iff (sub_ne_zero.mpr hvh.ne')).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hvh.ne')]
    ring
  have hα : (1-p)*W ≤ 4 := by
    rw [hp', div_mul_eq_mul_div]
    apply (div_le_iff₀ (sub_pos.mpr hvh)).mpr
    have hh : v-s.re ≤ 2/W := by
      calc
        _ ≤ 1/W+1/W := by dsimp [v]; linarith only [hsl]
        _ = _ := by rw [← add_div]; norm_num
    have hhs := (le_div_iff₀ hW₀).mp hh
    linarith only [hv, hhs]
  have hRpow : R^(1-p) ≤ Real.exp 4 := by
    rw [Real.rpow_def_of_pos hRp]
    exact Real.exp_le_exp.mpr (by simpa [W,zW,R,mul_comm] using hα)
  have hG' : ‖G s‖ ≤ B*Real.exp 4 := by
    change ‖G s‖ ≤ (B*R)^(1-p)*B^p at hint
    rw [Real.mul_rpow hBp.le hRp.le, mul_right_comm, ← Real.rpow_add hBp, sub_add_cancel, Real.rpow_one] at hint
    exact hint.trans (mul_le_mul_of_nonneg_left hRpow hBp.le)
  have hsNorm : |t| ≤ ‖s-1‖ := by simpa [t] using Complex.abs_im_le_norm (s-1)
  have hsne : s ≠ 1 := fun he => by
    norm_num [t,he] at hT
  have h1ζ : riemannZeta₁ s = (s-1)*riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hsne, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hsne), one_mul]
  have hGs : ‖riemannZeta₁ s‖ ≤ ‖G s‖ := by
    have hexp : 1 ≤ ‖Complex.exp ((s-(t:ℂ)*Complex.I)^2)‖ := by
      rw [Complex.norm_exp]
      apply Real.one_le_exp_iff.mpr
      simp [t, pow_two, Complex.mul_re, Complex.mul_im]
      exact mul_self_nonneg _
    rw [show ‖G s‖ = ‖riemannZeta₁ s‖ * ‖Complex.exp ((s-(t:ℂ)*Complex.I)^2)‖ by exact norm_mul ..]
    exact le_mul_of_one_le_right (norm_nonneg _) hexp
  have hLast : ‖riemannZeta s‖ ≤ (3*D*Real.exp 4)*W := by
    have hZ := hGs.trans hG'
    rw [h1ζ, norm_mul] at hZ
    have hN : 0 < ‖s-1‖ := (zero_lt_one.trans_le hT).trans_le hsNorm
    have hK : B*Real.exp 4 ≤ ((3*D*Real.exp 4)*W)*‖s-1‖ := by
      dsimp [B]
      nlinarith only [mul_le_mul_of_nonneg_left (hRT.trans (mul_le_mul_of_nonneg_left hsNorm (by norm_num)))
        (show 0 ≤ D*W*Real.exp 4 by positivity)]
    exact le_of_mul_le_mul_left (hZ.trans (by simpa only [mul_comm ((3*D*Real.exp 4)*W) _] using hK)) hN
  exact hLast.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hW₀.le)
open Filter Set Metric
open scoped Topology
set_option maxHeartbeats 1000000 in
theorem zt_zero_multiset (f : ℂ → ℂ) (B : ℝ) (hd : Differentiable ℂ f)
    (h0 : f 0 ≠ 0) (hb : ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖f z‖ ≤ B*‖f 0‖) :
    ∃ S : Multiset ℂ, (∀ ρ ∈ S, ‖ρ‖ ≤ 1/6 ∧ f ρ = 0) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1/24 → f z ≠ 0 →
        ‖logDeriv f z - (S.map (fun ρ => (z-ρ)⁻¹)).sum‖ ≤ 48*(Real.log B+1) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*B)
  induction n generalizing f B with
  | zero =>
    have hB : 1 ≤ B := one_le_of_le_mul_right₀ (norm_pos_iff.mpr h0) (hb 0 (by simp))
    norm_cast at hn
    linarith
  | succ n ih =>
    have hB : 1 ≤ B := one_le_of_le_mul_right₀ (norm_pos_iff.mpr h0) (hb 0 (by simp))
    by_cases hroot : ∃ ρ : ℂ, ‖ρ‖ ≤ 1/6 ∧ f ρ = 0
    · obtain ⟨ρ,hρ,hfr⟩ := hroot
      let g := dslope f ρ
      have hgd : Differentiable ℂ g :=
        differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hd.differentiableOn)
      have heq (z : ℂ) : (z-ρ)*g z = f z := sub_smul_dslope_of_zero hfr z
      have hg0 : g 0 ≠ 0 := right_ne_zero_of_mul ((heq 0).symm ▸ h0)
      have hr0 : ‖f 0‖ = ‖ρ‖*‖g 0‖ := by rw [← heq, norm_mul, zero_sub, norm_neg]
      have hBg : ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖g z‖ ≤ (B/2)*‖g 0‖ := by
        intro z hz
        apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 (1/2 : ℝ))
          isBounded_ball hgd.diffContOnCl ?_
          (by rw [closure_ball (0:ℂ) (by norm_num : (1/2:ℝ) ≠ 0)]; exact mem_closedBall_zero_iff.mpr hz)
        intro w hw
        have hw' : ‖w‖ = 1/2 := by
          exact mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw)
        have hR : (1/3:ℝ) ≤ ‖w-ρ‖ := by linarith only [norm_sub_norm_le w ρ,hw',hρ]
        have hZ := hb w hw'.le
        rw [← heq, norm_mul, hr0] at hZ
        have h₁ := mul_le_mul_of_nonneg_right hR (norm_nonneg (g w))
        have h₂ := mul_le_mul_of_nonneg_right hρ (show 0 ≤ B*‖g 0‖ by positivity)
        nlinarith only [hZ,h₁,h₂]
      have hn' : 2*(B/2) < (n:ℝ) := by
        push_cast at hn
        nlinarith
      obtain ⟨S,hS,hLog⟩ := ih g (B/2) hgd hg0 hBg hn'
      refine ⟨ρ ::ₘ S, ?_, ?_⟩
      · intro a ha
        rcases Multiset.mem_cons.mp ha with rfl | ha
        · exact ⟨hρ,hfr⟩
        · exact ⟨(hS a ha).1, by rw [← heq, (hS a ha).2, mul_zero]⟩
      intro z hz hzf
      have hne : (z-ρ)*g z ≠ 0 := (heq z).symm ▸ hzf
      have hf0 := left_ne_zero_of_mul hne
      have hg0 := right_ne_zero_of_mul hne
      have hl : logDeriv f z = (z-ρ)⁻¹ + logDeriv g z := by
        have hEq : f = ((·-ρ) : ℂ → ℂ)*g := funext fun z => (heq z).symm
        have hd₀ : DifferentiableAt ℂ (fun x : ℂ => x-ρ) z := by fun_prop
        rw [hEq, logDeriv_mul z hf0 hg0 hd₀ (hgd z)]
        simp [logDeriv_apply, one_div]
      rw [hl, Multiset.map_cons, Multiset.sum_cons, add_sub_add_left_eq_sub]
      have hLogMono : Real.log (B/2) ≤ Real.log B := Real.log_le_log (by positivity)
        (half_le_self (zero_le_one.trans hB))
      exact (hLog z hz hg0).trans (by linarith)
    · let U := ball (0:ℂ) (1/6)
      have hne z (hz : z ∈ U) : f z ≠ 0 := fun h =>
        hroot ⟨z, (mem_ball_zero_iff.mp hz).le, h⟩
      have hdiff := hd.differentiableOn (s := U)
      obtain ⟨g,hg0,hg⟩ := ((hdiff.deriv isOpen_ball).div hdiff hne).isExactOn_ball.with_val_at 0 0
      have hgd : DifferentiableOn ℂ g U := fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
      have hU0 : (0:ℂ) ∈ U := by simp [U]
      have hgz : ∀ z ∈ U, deriv g z = logDeriv f z := by
        intro z hz
        exact (hg z hz).deriv
      obtain ⟨c,hc,hfg⟩ := (logDeriv_eqOn_iff hdiff hgd.cexp isOpen_ball isPreconnected_ball
        (fun z _ => Complex.exp_ne_zero _) hne).mp (fun z hz => by simp [logDeriv_apply, (hg z hz).cexp.deriv])
      let A := Real.log B + 1
      have hA : 0 < A := add_pos_of_nonneg_of_pos (Real.log_nonneg hB) zero_lt_one
      have hr(z : ℂ) (hz : z ∈ U) : (g z).re ≤ A := by
        have hh := hb z (by linarith only [(mem_ball_zero_iff.mp hz)] )
        simp [hfg hz, hfg hU0, hg0, Complex.norm_exp, mul_comm B, norm_pos_iff.mpr hc] at hh
        have hw := (Real.le_log_iff_exp_le (by linarith : 0 < B)).2 hh
        linarith [show A = Real.log B+1 from rfl]
      refine ⟨0, by simp, ?_⟩
      intro z hz _hzf
      have hBall : closedBall z (1/24) ⊆ U := by
        intro w hw
        have hww : ‖w‖ ≤ 1/12 := by
          have h1 := norm_add_le (w-z) z
          rw [sub_add_cancel] at h1
          have h2 : ‖w-z‖ ≤ 1/24 := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hw
          linarith only [h1, h2, hz]
        exact mem_ball_zero_iff.mpr (hww.trans_lt (by norm_num))
      have hzU : z ∈ U := hBall (by simp)
      have hS (w : ℂ) (hw : w ∈ sphere z (1/24)) : ‖g w‖ ≤ 2*A := by
        have hwB := sphere_subset_closedBall hw
        have hwN : ‖w‖ ≤ 1/12 := by
          have hh := norm_add_le (w-z) z
          rw [sub_add_cancel] at hh
          have hwD : ‖w-z‖ ≤ 1/24 := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hwB
          linarith only [hh, hwD, hz]
        have hBC := Complex.borelCaratheodory_zero hA hgd hr (by norm_num : (0:ℝ)<1/6) (hBall hwB) hg0
        have hq : 0 < (1/6:ℝ)-‖w‖ := by linarith
        apply hBC.trans
        apply (div_le_iff₀ hq).2
        nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr hwN)]
      have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := 1/24) (C := 2*A)
        (by norm_num) (hgd.diffContOnCl_ball hBall) hS
      simp [hgz z hzU, A, div_eq_mul_inv] at hh ⊢
      linarith only [hh]
private theorem zt_regularized_mul {z : ℂ} (hz : z ≠ 1) :
    riemannZeta₁ z = (z-1)*riemannZeta z := by
  rw [riemannZeta_eq_inv_sub_mul hz, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]
private theorem zt_log_deriv_regularized {z : ℂ} (hz : z ≠ 1)
    (hZ : riemannZeta z ≠ 0) :
    logDeriv riemannZeta₁ z = (z-1)⁻¹ + deriv riemannZeta z/riemannZeta z := by
  have he : riemannZeta₁ =ᶠ[𝓝 z] (fun w => (w-1)*riemannZeta w) := by
    filter_upwards [compl_singleton_mem_nhds hz] with w hw
    exact zt_regularized_mul hw
  rw [logDeriv_apply, he.deriv_eq, zt_regularized_mul hz]
  have hd : DifferentiableAt ℂ (fun w : ℂ => w-1) z := by fun_prop
  rw [deriv_fun_mul hd (differentiableAt_riemannZeta hz),
    deriv_sub_const, deriv_id'', one_mul]
  field_simp [sub_ne_zero.mpr hz, hZ]
set_option maxHeartbeats 1000000 in
theorem zt_window_from_poly_zero (b : ℝ) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hZero : ∀ z : ℂ, z ≠ 1 → 1-6*b/zW z.im ≤ z.re → riemannZeta z ≠ 0)
    (hPoly : ∀ z : ℂ, 1/2 ≤ z.re → ‖riemannZeta₁ z‖ ≤ (2*‖z‖+2)^2) :
    ∃ T H : ℝ, 1 ≤ T ∧ 0 < H ∧ ztWindow b T H := by
  classical
  obtain ⟨A,L₀,hA,hAnchor⟩ := zt_anchor_growth 1 zero_lt_one
  let T := Real.exp (max 48 L₀)
  let K := max 1 (16*A)
  let H := 48*(Real.log K+4)+1
  have hK : 1 ≤ K := le_max_left _ _
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hHp : 0 < H := by dsimp [H]; linarith only [Real.log_nonneg hK]
  have hT₁ : 1 ≤ T := Real.one_le_exp_iff.mpr ((by norm_num : (0:ℝ)≤48).trans (le_max_left _ _))
  refine ⟨T,H,hT₁,hHp,?_⟩
  intro t hT
  let R := |t|+2
  let W := zW t
  have hR : 2 ≤ R := by dsimp [R]; linarith only [abs_nonneg t]
  have hRp : 0 < R := (by norm_num : (0:ℝ)<2).trans_le hR
  have ht₁ : 1 ≤ |t| := hT₁.trans hT
  have hLog : max 48 L₀ ≤ W := by
    have h := Real.log_le_log (Real.exp_pos (max 48 L₀)) (show T ≤ R by dsimp [R]; linarith)
    simpa [T, W, R, zW] using h
  have hW₄₈ : 48 ≤ W := (le_max_left _ _).trans hLog
  have hW₁ : 1 ≤ W := (by norm_num : (1:ℝ)≤48).trans hW₄₈
  have hW₀ : 0 < W := zero_lt_one.trans_le hW₁
  have hLW : L₀ ≤ W := (le_max_right _ _).trans hLog
  have hWR : W ≤ R := Real.log_le_self hRp.le
  let v := 1+1/W
  let c := zL v t
  have hv₁ : 1 < v := by dsimp [v]; linarith [div_pos zero_lt_one hW₀]
  have hv₂ : v ≤ 2 := by
    have h := (div_le_iff₀ hW₀).mpr (by simpa using hW₁ : (1:ℝ)≤1*W)
    dsimp [v]; linarith
  let f : ℂ → ℂ := fun w => riemannZeta₁ (c+w)
  let B := K*R^3
  have hf : Differentiable ℂ f := differentiable_riemannZeta₁.comp (by fun_prop)
  have hc : 1 < c.re := by simpa [c] using hv₁
  have hcζ : riemannZeta c ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hc
  have hc₁ : c ≠ 1 := fun he => by rw [he, Complex.one_re] at hc; exact (lt_irrefl _) hc
  have hZ₁ : riemannZeta₁ c ≠ 0 := by
    rw [zt_regularized_mul hc₁]
    exact mul_ne_zero (sub_ne_zero.mpr hc₁) hcζ
  have hf0 : f 0 ≠ 0 := by simpa [f] using hZ₁
  have hInv₀ : ‖(f 0)⁻¹‖ ≤ A*W := by
    have hi : 1 ≤ ‖c-1‖ := ht₁.trans (by simpa [c] using Complex.abs_im_le_norm (c-1))
    have hj : ‖c-1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hi
    have ha := (hAnchor W hLW c (by simp [c,v])).2.1
    simp only [f, add_zero, zt_regularized_mul hc₁, mul_inv, norm_mul, norm_inv (c-1)]
    exact (mul_le_mul_of_nonneg_right hj (norm_nonneg _)).trans (by simpa only [one_mul] using ha)
  have hFB (w : ℂ) (hw : ‖w‖ ≤ 1/2) : ‖f w‖ ≤ B*‖f 0‖ := by
    have hwL : -(1/2:ℝ) ≤ w.re := (abs_le.mp ((Complex.abs_re_le_norm w).trans hw)).1
    have hzL : 1/2 ≤ (c+w).re := by simp only [Complex.add_re, c, zL_re]; linarith
    have hcN : ‖c‖ ≤ R := by
      have hj := Complex.norm_le_abs_re_add_abs_im c
      simp only [c, zL_re, zL_im, abs_of_nonneg (zero_le_one.trans hv₁.le)] at hj
      dsimp [R]
      linarith
    have hzN := (norm_add_le c w).trans (add_le_add hcN hw)
    have hB0 : ‖f w‖ ≤ 16*R^2 := by
      calc
        _ ≤ (2*‖c+w‖+2)^2 := hPoly _ hzL
        _ ≤ (4*R)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hzN,hR]) _
        _ = _ := by ring
    have hB1 := mul_le_mul hB0 hInv₀ (norm_nonneg _) (by positivity : 0 ≤ 16*R^2)
    have hB2 : (16*R^2)*(A*W) ≤ B := by
      dsimp [B]
      have hj := mul_le_mul_of_nonneg_left hWR (show 0 ≤ 16*R^2*A by positivity)
      have hk := mul_le_mul_of_nonneg_right (le_max_right 1 (16*A)) (show 0 ≤ R^3 by positivity)
      nlinarith only [hj,hk]
    rw [norm_inv] at hB1
    rw [← div_eq_mul_inv] at hB1
    exact (div_le_iff₀ (norm_pos_iff.mpr hf0)).mp (hB1.trans hB2)
  obtain ⟨S,hS,hE⟩ := zt_zero_multiset f B hf hf0 hFB
  let S' := S.map (fun q => c+q)
  refine ⟨S'.toFinset,(fun q => S'.count q),?_,?_⟩
  · intro y hy
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
    have hqD := (hS q hq).1
    have hqZ : riemannZeta₁ (c+q) = 0 := (hS q hq).2
    have hq₁ : c+q ≠ 1 := fun h => by simp [h] at hqZ
    have hqζ : riemannZeta (c+q) = 0 := by
      rw [zt_regularized_mul hq₁] at hqZ
      exact (mul_eq_zero.mp hqZ).resolve_left (sub_ne_zero.mpr hq₁)
    have hz : (c+q).re < 1-6*b/zW (c+q).im := by
      by_contra! hh
      exact hZero (c+q) hq₁ hh hqζ
    have htq : |(c+q).im|+2 ≤ R^2 := by
      have hh := (abs_add_le t q.im).trans (add_le_add_right ((Complex.abs_im_le_norm q).trans hqD) (|t|))
      simp only [Complex.add_im,c,zL_im]
      dsimp [R] at *
      nlinarith only [hh,hR,abs_nonneg t]
    have hpos : 0 < zW (c+q).im := Real.log_pos (by linarith [abs_nonneg (c+q).im])
    have hL : zW (c+q).im ≤ 2*W := by
      have hh := Real.log_le_log (by positivity : 0 < |(c+q).im|+2) htq
      rw [Real.log_pow] at hh
      simpa [zW,W,R] using hh
    have hd : 3*b/W ≤ 6*b/zW (c+q).im := by
      apply (div_le_div_iff₀ hW₀ hpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ 3*b by positivity)]
    change (c+q).re ≤ 1-3*b/W
    linarith only [hz,hd]
  intro x hx
  let z := zL x t
  let w := z-c
  have hz₁ : z ≠ 1 := fun h => by
    have hv := congrArg Complex.im h
    simp [z] at hv
    norm_num [hv] at ht₁
  have hz0 : riemannZeta z ≠ 0 := hZero z hz₁ (by
    simp only [z,zL_re,zL_im]
    refine le_trans ?_ hx.1
    rw [mul_div_assoc]
    linarith only [div_pos hb hW₀])
  have hzR : riemannZeta₁ z ≠ 0 := by
    rw [zt_regularized_mul hz₁]
    exact mul_ne_zero (sub_ne_zero.mpr hz₁) hz0
  have hwEq : c+w = z := by dsimp [w]; ring
  have hw0 : f w ≠ 0 := by rwa [show f w = riemannZeta₁ z from congrArg riemannZeta₁ hwEq]
  have hl : logDeriv f w = logDeriv riemannZeta₁ z := by
    have h := logDeriv_fun_comp (f := riemannZeta₁) (g := fun u : ℂ => c+u)
      (x := w) (differentiable_riemannZeta₁ _) (by fun_prop)
    simpa [f,hwEq,deriv_const_add,deriv_id''] using h
  have hw : ‖w‖ ≤ 1/24 := by
    have hvx : x ≤ v := hx.2.trans (by dsimp [v]; gcongr)
    have hw' : w = ((x-v : ℝ):ℂ) := by
      dsimp [w,z,c,zL]
      push_cast
      ring
    have hu : v-x ≤ 2/W := by
      calc
        _ ≤ 1/W+b/W := by dsimp [v]; linarith only [hx.1]
        _ = _ / W := (add_div _ _ _).symm
        _ ≤ _ := by gcongr; linarith
    rw [hw', Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hvx)]
    have h := (div_le_iff₀ hW₀).mpr (show (2:ℝ) ≤ (1/24)*W by linarith only [hW₄₈])
    exact (neg_sub x v ▸ hu).trans h
  have hTerm :
      ∑ ρ ∈ S'.toFinset, (S'.count ρ : ℂ)/(z-ρ) = (S.map (fun q => (w-q)⁻¹)).sum := by
    calc
      _ = (S'.map (fun ρ => (z-ρ)⁻¹)).sum := by
        simpa only [nsmul_eq_mul, div_eq_mul_inv] using
          (Finset.sum_multiset_map_count S' (fun ρ => (z-ρ)⁻¹)).symm
      _ = _ := by
        rw [show S' = S.map (fun q => c+q) from rfl, Multiset.map_map]
        congr 2
        funext q
        dsimp [Function.comp_def,w]
        congr 1
        ring
  have hA₀ := hE w hw hw0
  rw [hl, ← hTerm, zt_log_deriv_regularized hz₁ hz0] at hA₀
  have hPole : ‖(z-1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (ht₁.trans (by simpa [z] using Complex.abs_im_le_norm (z-1)))
  change ‖deriv riemannZeta z / riemannZeta z - ∑ ρ ∈ S'.toFinset, (S'.count ρ : ℂ)/(z-ρ)‖ ≤ H*W
  have hTri := norm_sub_le ((z-1)⁻¹+deriv riemannZeta z/riemannZeta z-
    ∑ ρ ∈ S'.toFinset, (S'.count ρ : ℂ)/(z-ρ)) ((z-1)⁻¹)
  rw [show (z-1)⁻¹+deriv riemannZeta z/riemannZeta z-
    ∑ ρ ∈ S'.toFinset, (S'.count ρ : ℂ)/(z-ρ) - (z-1)⁻¹ =
    deriv riemannZeta z/riemannZeta z - ∑ ρ ∈ S'.toFinset, (S'.count ρ : ℂ)/(z-ρ) by ring] at hTri
  have hBLog : Real.log B+1 ≤ (Real.log K+4)*W := by
    dsimp [B]
    rw [Real.log_mul hKp.ne' (pow_ne_zero _ hRp.ne'), Real.log_pow]
    change Real.log K + 3*W+1 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hW₁ (Real.log_nonneg hK),hW₁]
  dsimp only [H]
  linarith only [hTri,hPole,hA₀,hBLog,hW₁]
set_option maxHeartbeats 1000000 in
theorem zt_full_of_poly_zero
    (hPoly : ∀ z : ℂ, 1/2 ≤ z.re → ‖riemannZeta₁ z‖ ≤ (2*‖z‖+2)^2)
    (hZ : ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, z ≠ 1 →
      1-c/Real.log (|z.im|+2) ≤ z.re → riemannZeta z ≠ 0) :
    claim_25 := by
  obtain ⟨c,hc,hZero⟩ := hZ
  let b := min 1 (c/6)
  have hb : 0 < b := lt_min zero_lt_one (by positivity)
  have hb₁ : b ≤ 1 := min_le_left _ _
  have hbc : 6*b ≤ c := by
    have h : b ≤ c/6 := min_le_right _ _
    linarith
  have h6 (z : ℂ) (hz : z ≠ 1) (hr : 1-6*b/zW z.im ≤ z.re) :
      riemannZeta z ≠ 0 := by
    have h := div_le_div_of_nonneg_right hbc
      (Real.log_nonneg (show 1 ≤ |z.im|+2 by linarith only [abs_nonneg z.im]))
    change 1-6*b/Real.log (|z.im|+2) ≤ z.re at hr
    exact hZero z hz (by linarith only [h,hr])
  obtain ⟨T,H,_hT,hH,hWin⟩ := zt_window_from_poly_zero b hb hb₁ h6 hPoly
  obtain ⟨U,M,_hU,hM,hUpper⟩ := zt_upper_from_polynomial hPoly
  refine zt_from_tail (zt_finish b (max T U) H M hb hb₁ hH hM ?_ ?_ ?_)
  · intro t ht
    exact hWin t ((le_max_left _ _).trans ht)
  · intro z hz _ hne
    apply h6 z hne
    have hlog : 0 ≤ zW z.im :=
      Real.log_nonneg (by linarith only [abs_nonneg z.im])
    have h := div_le_div_of_nonneg_right (show b ≤ 6*b by linarith) hlog
    have hB : 1-b/zW z.im ≤ z.re := hz.2
    linarith only [h,hB]
  · intro z hz ht
    apply hUpper z ?_ ((le_max_right _ _).trans ht)
    refine ⟨hz.1,?_⟩
    have h := div_le_div_of_nonneg_right hb₁
      (Real.log_nonneg (show 1 ≤ |z.im|+2 by linarith only [abs_nonneg z.im]))
    linarith only [h,hz.2]
open Complex Metric Set Filter MeasureTheory Asymptotics Topology ArithmeticFunction
variable {s z : ℂ} {x : ℝ}
noncomputable abbrev zf_frac : ℝ → ℂ := ofReal ∘ Int.fract
noncomputable abbrev zf_tail := (Ioi 1).indicator zf_frac
lemma zf_frac_bound x : ‖zf_frac x‖ ≤ 1 := by
  simpa [zf_frac,Int.abs_fract] using (Int.fract_lt_one x).le
noncomputable abbrev zf_remainder (z:ℂ) := ∫ x in Ioi (1:ℝ), (x:ℂ)^(-z-1)*zf_frac x
set_option maxRecDepth 2400 in
set_option maxHeartbeats 2500000 in
lemma zf_tail_smooth (hs : s.re<0) : DifferentiableAt ℂ (mellin zf_tail) s := by
  have hb x : ‖zf_tail x‖ ≤ 1 := (norm_indicator_le_norm_self zf_frac x).trans (zf_frac_bound x)
  apply mellin_differentiableAt_of_isBigO_rpow (a:=0) (b:=s.re-1)
  · exact (locallyIntegrableOn_const (1:ℂ)).mono (by measurability) (by simpa using Eventually.of_forall hb)
  · exact isBigO_of_le _ (by simpa using hb)
  · assumption
  · apply IsBigO.of_bound'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with x (hx:x<1)
    simp [zf_tail,hx.not_gt]
  · linarith
lemma zf_remainder_eq : zf_remainder = fun z => mellin zf_tail (-z) := by
  funext z; rw [mellin,zf_tail,←indicator_smul,setIntegral_indicator measurableSet_Ioi];simp;rfl
set_option maxRecDepth 2400 in
set_option maxHeartbeats 2500000 in
lemma zf_entireFormula (hs : 0 < s.re) : riemannZeta₁ s = s * (1-(s-1)*zf_remainder s) := by
  apply (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd (isOpen_re_gt 0)).eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd (by intro z hz; have := zf_tail_smooth (s:=-z) (by simpa using hz); rw [zf_remainder_eq]; fun_prop) (isOpen_re_gt 0))
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by norm_num) _ hs
  filter_upwards [(isOpen_re_gt 1).mem_nhds (x:=2) (by norm_num)] with z hz
  have h := LSeries_eq_mul_integral' 1 zero_le_one hz (by simp; rfl)
  simp [LSeries_one_eq_riemannZeta hz] at h
  have hi := integral_Ioi_cpow_of_lt (a := -z) (by simpa) zero_lt_one
  simp [← neg_sub z 1,neg_add_eq_sub,-neg_sub] at hi
  suffices riemannZeta z = z*((z-1)⁻¹-zf_remainder z) by
    have hn : z≠1 := by grind [one_re]
    grind [riemannZeta_eq_inv_sub_mul hn]
  rw [h, ← hi, ← integral_sub
    (integrableOn_Ioi_cpow_of_lt (by simpa) zero_lt_one)
    ((integrableOn_Ioi_cpow_of_lt (by simp;linarith) zero_lt_one).mul_bdd
      (by fun_prop : Measurable zf_frac).aestronglyMeasurable (.of_forall zf_frac_bound))]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0<x := zero_lt_one.trans hx
  have hxC := ofReal_ne_zero.mpr hx0.ne'
  simp [zf_frac, Int.fract, ← Int.natCast_floor_eq_floor hx0.le,
    neg_add_eq_sub,cpow_neg, cpow_sub _ _ hxC]; field [hxC]
lemma zf_mellin_bound (hs : 0 < s.re) : ‖zf_remainder s‖ ≤ 1 / s.re := by
  have he : -s.re - 1 < -1 := by linarith
  refine (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt he zero_lt_one) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    grw [norm_mul,zf_frac_bound]
    simp [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx)]
  · simp [integral_Ioi_rpow_of_lt he zero_lt_one]
lemma zf_growth (h : 1/2≤z.re) : ‖riemannZeta₁ z‖≤(2*‖z‖+2)^2 := by
  have hp : 0<z.re := by linarith
  grw [zf_entireFormula hp,norm_mul,norm_sub_le,norm_mul,norm_sub_le,zf_mellin_bound hp,←h];norm_num
  nlinarith [norm_nonneg z]
noncomputable abbrev zf_U := ball (0:ℂ) 6⁻¹
noncomputable abbrev zf_witness (f : ℂ → ℂ) x := ∃ ρ, ‖ρ‖ ≤ 6⁻¹ ∧ f ρ = 0 ∧ x ≤ -(ρ⁻¹).re
set_option maxRecDepth 2400 in
set_option maxHeartbeats 2500000 in
theorem zf_landau {f : ℂ → ℂ} {B : ℝ}
    (hd : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    (hb : ∀ w, ‖w‖ ≤ 2⁻¹ → ‖f w‖ ≤ B * ‖f 0‖)
    (hz : ∀ ρ, f ρ = 0 → ρ.re ≤ 0)
    (hx : x = 0 ∨ zf_witness f x) :
    x - (logDeriv f 0).re ≤ 24 * (Real.log B + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2*B)
  induction n generalizing f B x <;> have hB := one_le_of_le_mul_right₀ (norm_pos_iff.mpr h0) (hb 0 (by simp))
  case zero => grind
  case succ n ih =>
    rcases em (zf_witness f x) with ⟨ρ, hr, hzero, hxρ⟩ | has
    · obtain ⟨g,hg,rfl⟩ : ∃ g, Differentiable ℂ g ∧ (·-ρ)*g=f :=
        ⟨_,differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr hd.differentiableOn),
        funext (sub_smul_dslope_of_zero hzero)⟩
      simp at h0 hz
      have ih0 := ih (B:=B/2) hg h0.2 (fun w hw => norm_le_of_forall_mem_frontier_norm_le (U :=ball 0 2⁻¹) isBounded_ball hg.diffContOnCl (fun u hu => by
        simp [frontier_ball] at hu hb
        nlinarith [hb u hu.le,norm_sub_norm_le u ρ, norm_nonneg (g u), norm_pos_iff.mpr h0.1]) (by simpa [closure_ball]))
        (by grind) (.inl rfl) (by grind)
      rw [logDeriv_mul] <;> first | fun_prop | simp_all [logDeriv_apply (·-ρ),-inv_re]
      grw [half_le_self (zero_le_one.trans hB)] at ih0
      linarith
    · obtain rfl := hx.resolve_right has
      have nonzero z (hz' : z ∈ zf_U) hf := has ⟨z,(mem_ball_zero_iff.mp hz').le,hf,by
        simpa [inv_re] using div_nonpos_of_nonpos_of_nonneg (hz z hf) (normSq_nonneg z)⟩
      have diff := hd.differentiableOn (s:=zf_U)
      grw [zero_sub, neg_le_abs, abs_re_le_norm]
      obtain ⟨g,hgz,hg⟩ := ((diff.deriv isOpen_ball).div diff nonzero).isExactOn_ball.with_val_at 0 0
      have hgd : DifferentiableOn ℂ g zf_U := fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
      let A := Real.log B + 1
      have hm : 0 < A := add_pos_of_nonneg_of_pos (Real.log_nonneg hB) zero_lt_one
      obtain ⟨c, hc, hfg⟩ := (logDeriv_eqOn_iff diff hgd.cexp isOpen_ball isPreconnected_ball
        (by simp) nonzero).mp (fun z hz' => by simp [logDeriv_apply,(hg z hz').cexp.deriv])
      have hr z (hz' : z ∈ zf_U) : (g z).re ≤ A := by
        have h := hb z (by linarith [mem_ball_zero_iff.mp hz'])
        simp [hfg hz', hfg (by simp : 0 ∈ zf_U), hgz,norm_exp,mul_comm B,norm_pos_iff.mpr hc] at h
        linarith [(Real.le_log_iff_exp_le (by linarith)).2 h]
      have h := norm_deriv_le_of_forall_mem_sphere_norm_le (R:=12⁻¹) (C:=2*A) (by norm_num)
        (hgd.diffContOnCl_ball (closedBall_subset_ball (by norm_num))) ?_
      · simp [(hg 0 (by simp)).deriv,A,logDeriv_apply] at h ⊢;linarith
      · intro z hz
        have H := borelCaratheodory_zero hm hgd hr (by norm_num) (sphere_subset_ball (by norm_num) hz) hgz
        simp at hz
        norm_num [hz] at H;linarith
set_option maxRecDepth 2400 in
set_option maxHeartbeats 2500000 in
lemma zf_good (ha : 1 < z.re) : riemannZeta₁ z ≠ 0 ∧ deriv riemannZeta₁ z / riemannZeta₁ z =
    (z-1)⁻¹ - LSeries (fun n => (Λ n : ℂ)) z := by
  have := riemannZeta_ne_zero_of_one_lt_re ha
  have hn : z ≠ 1 := by grind [one_re]
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div ha]
  grind [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add,riemannZeta_eq_inv_sub_mul]
set_option maxRecDepth 2400 in
set_option maxHeartbeats 2500000 in
theorem zf_strip :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 → 1-c/Real.log (|s.im|+2) ≤ s.re → riemannZeta s ≠ 0 := by
  refine ⟨(2^20)⁻¹,by positivity,fun s hn hs hz => ?_⟩
  let R := |s.im|+2
  have hR : 2 ≤ R := by simp [R]
  have hL := Real.log_two_gt_d9.trans_le (Real.log_le_log zero_lt_two hR)
  have hpos : 0<Real.log R := by linarith
  let d := (2^20:ℝ)⁻¹ / Real.log R
  have hd : 0<d := by positivity
  have tiny : d≤1/100 := (div_le_iff₀ hpos).2 (by linarith)
  change 1-d≤s.re at hs
  have hs1 : s.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
  have bad : riemannZeta₁ s=0 := by
    have h := riemannZeta_eq_inv_sub_mul hn
    rw [hz] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hn))
  have hht : 1/2≤|s.im| := by
    have hp : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := fun e => by rw [e,zero_re] at hp; exact (lt_irrefl _) hp
    have hmul := zf_entireFormula hp
    rw [bad] at hmul
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hmul.symm).resolve_left hs0)
    have eq : zf_remainder s = (s-1)⁻¹ := by
      calc
        _ = (s-1)⁻¹ * ((s-1)*zf_remainder s) := by rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hn), one_mul]
        _ = _ := by rw [← he,mul_one]
    have h := zf_mellin_bound hp
    rw [eq,norm_inv,one_div] at h
    have h' := (inv_le_inv₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) hp).mp h
    have hb := norm_le_abs_re_add_abs_im (s-1)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero, abs_of_nonpos (sub_nonpos.mpr hs1.le)] at hb
    linarith only [h',hb,hs,tiny]
  let a := s.re+5*d
  have hgap : 2^2*d≤a-1 := by dsimp [a]; linarith only [hs]
  have ha : 1<a := by linarith
  have ha2 : a ≤ 2 := by dsimp [a]; linarith only [hs1,tiny]
  have K v := zf_good (z:=⟨a,v⟩) ha
  have W v x (hv:|v|≤2*|s.im|) := zf_landau (f:=fun w => riemannZeta₁ (⟨a,v⟩+w)) (B:=(2^4*R)^2/‖riemannZeta₁ ⟨a,v⟩‖) (x:=x)
    (by fun_prop) (by simpa using (K v).1) (fun w hw => by
      simp [(K v).1]
      have hw' := (abs_le.mp ((abs_re_le_norm w).trans hw)).1
      have h1 : 1/2 ≤ ((⟨a,v⟩:ℂ)+w).re := by
        simp only [add_re]
        linarith only [hw',ha]
      have h2 := norm_le_abs_re_add_abs_im (⟨a,v⟩:ℂ)
      change ‖(⟨a,v⟩:ℂ)‖ ≤ |a| + |v| at h2
      rw [abs_of_pos (zero_lt_one.trans ha)] at h2
      have h3 := norm_add_le (⟨a,v⟩:ℂ) w
      refine (zf_growth h1).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      dsimp [R]
      linarith only [h2,h3,hw,ha2,hv,abs_nonneg s.im])
    (fun w he => by
      by_contra! h
      have h' : 1 < ((⟨a,v⟩:ℂ)+w).re := by
        simp only [add_re]
        linarith only [ha,h]
      exact (zf_good h').1 he)
  have r := W 0 0 (by simp) (.inl rfl)
  have t := W s.im (5*d)⁻¹ (by linarith) (.inr ⟨(-(5*d):ℝ),by
    simp [abs_of_pos hd];linarith,by
      have ht : (⟨a,s.im⟩:ℂ) + ((-(5*d):ℝ):ℂ) = s := by
        apply Complex.ext <;> simp [a]
      change riemannZeta₁ ((⟨a,s.im⟩:ℂ) + ((-(5*d):ℝ):ℂ)) = 0
      rw [ht]
      exact bad,by simp⟩)
  have u := W (2*s.im) 0 (by simp [abs_mul]) (.inl rfl)
  have hp := (1:DirichletCharacter ℂ 1).norm_LFunction_product_ge_one (sub_pos.mpr ha) s.im
  have gap v := hgap.trans (re_le_norm ((⟨a,v⟩:ℂ)-1))
  simp (disch := grind [one_re]) [DirichletCharacter.LFunctionTrivChar,show ∀ x y:ℂ, x+y=⟨_,_⟩ from fun _ _ => rfl,ofReal_def,riemannZeta_eq_inv_sub_mul] at hp
  repeat grw [←gap] at hp
  apply Real.log_nonneg at hp
  simp (disch:=first | positivity | simp [hpos.ne',(K _).1]) [-inv_re,logDeriv_apply,deriv_comp_const_add,(K _).2,Real.log_div,Real.log_mul,Real.log_pow,d] at hp r t u
  simp [inv_re,normSq_apply] at r
  have pole := inv_anti₀ (by positivity) hgap
  have negt := inv_anti₀ (by positivity) hht
  grw [re_le_norm,norm_inv,←abs_im_le_norm ((⟨a,_⟩:ℂ)-1)] at t u <;> try (simp;grind)
  simp [d,abs_mul,div_eq_mul_inv,mul_inv_rev] at t u pole negt
  have S v := hasSum_re (LSeriesSummable_vonMangoldt (s:=⟨a,v⟩) ha).LSeriesHasSum
  have M := HasSum.nonneg (fun n => by
    simp [LSeries.term_def₀,cpow_def]
    split_ifs <;> simp_all [exp_re,mul_re,mul_im,log_re,log_im,mul_comm (Real.log _),mul_assoc,Real.cos_two_mul]
    linear_combination (2*Λ n*Real.exp _) * sq_nonneg (1+Real.cos _)) (((S 0).mul_left 3).add ((S s.im).mul_left 4) |>.add (S (2*s.im)))
  linarith [Real.log_le_self hpos.le,Real.log_two_lt_d9]
theorem solution : Audit.A2540.claim_25 := zt_full_of_poly_zero (fun _ hz => zf_growth hz) zf_strip

end Sub.S2549

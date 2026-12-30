import Mathlib
import Audit.A2540
import Audit.A2540s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2540s25

open Audit.A2540 Audit.A2540s25 Filter Topology

private theorem regions (β : ℝ) : ClassicalZeroFreeRegion β = gtZeroFreeRegion β := by
  ext s
  exact and_comm

private theorem recoverLimit (hm : MeromorphicAt riemannZeta 1)
    (ho : meromorphicOrderAt riemannZeta 1 = (-1 : ℤ)) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s : ℂ => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 c) := by
  obtain ⟨g,hg,hn,he⟩ := (meromorphicOrderAt_eq_int_iff hm).mp ho
  refine ⟨g 1,hn,(hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with z hz hne
  have h : z - 1 ≠ 0 := sub_ne_zero.mpr hne
  rw [hz,zpow_neg_one,smul_eq_mul,mul_inv_cancel_left₀ h]

private theorem recoverPole (c : ℂ) (hn : c ≠ 0)
    (hc : Tendsto (fun s : ℂ => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 c)) :
    MeromorphicAt riemannZeta 1 ∧ meromorphicOrderAt riemannZeta 1 = (-1 : ℤ) := by
  let g := Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 c
  have hg : AnalyticAt ℂ g 1 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have ne : z ≠ 1 := hz
      refine DifferentiableAt.congr_of_eventuallyEq
        (((differentiableAt_id (𝕜 := ℂ)).sub_const (1:ℂ)).mul (differentiableAt_riemannZeta ne)) ?_
      filter_upwards [eventually_ne_nhds ne] with w hw
      exact Function.update_of_ne hw _ _
    · simpa only [g,continuousAt_update_same] using hc
  have he : ∀ᶠ z in 𝓝[≠] (1 : ℂ), riemannZeta z = (z - 1) ^ (-1 : ℤ) • g z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have ne : z ≠ 1 := hz
    simp [g,Function.update_of_ne ne,inv_mul_cancel_left₀ (sub_ne_zero.mpr ne)]
  have hm : MeromorphicAt riemannZeta 1 :=
    MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-1,g,hg,he⟩
  exact ⟨hm,(meromorphicOrderAt_eq_int_iff hm).mpr ⟨g,hg,by simpa [g] using hn,he⟩⟩
theorem solution : Audit.A2540.claim_25 ↔ Audit.A2540s25.claim_1 := by
  constructor
  · rintro ⟨b,hb,hu,h⟩
    refine ⟨b,hb,hu.le,?_⟩
    intro β hβ hb'
    obtain ⟨hm,ho,ha,C,hC,hg⟩ := h β hβ hb'
    have h1 : (1 : ℂ) ∈ gtZeroFreeRegion β := by
      change (1 : ℂ).re ≤ 10 ∧ 1 - β / Real.log (|(1 : ℂ).im| + 2) ≤ (1 : ℂ).re
      norm_num
      exact div_nonneg hβ.le (Real.log_nonneg (by norm_num))
    rw [regions]
    refine ⟨fun s hs ne => (ha s hs ne).2,
      fun s hs ne => (ha s hs ne).1.differentiableAt,
      recoverLimit (hm 1 h1) ho,⟨C,?_⟩,⟨C,fun s hs ne => (hg s hs ne).2⟩⟩
    intro s hs ne
    simpa only [one_div] using (hg s hs ne).1
  · rintro ⟨b,hb,hu,h⟩
    refine ⟨b/2,by positivity,by linarith,?_⟩
    intro β hβ hb'
    have aux := h β hβ (by linarith)
    rw [regions] at aux
    obtain ⟨hn,_,⟨c,hc,ht⟩,⟨C,hC⟩,⟨D,hD⟩⟩ := aux
    obtain ⟨hm,ho⟩ := recoverPole c hc ht
    have ha (s : ℂ) (ne : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
      analyticOn_riemannZeta s ne
    refine ⟨?_,ho,fun s hs ne => ⟨ha s ne,hn s hs ne⟩,
      max 1 (max C D),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    · intro s hs
      rcases eq_or_ne s 1 with rfl | ne
      · exact hm
      exact (ha s ne).meromorphicAt
    intro s hs ne
    have hl : 0 ≤ Real.log (|s.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg s.im])
    rw [one_div]
    exact ⟨(hC s hs ne).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hl),
      (hD s hs ne).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hl)⟩

end Sub.S2540s25

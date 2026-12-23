import Mathlib
import Audit.A7552

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9254

open Set Filter Topology MeasureTheory
open Audit.A7552

theorem prove_claim_3 : Audit.A7552.claim_3 := by
  intro κ hκ
  obtain ⟨hcont, hmono, hκ0, hmaps, hlim⟩ := hκ

  have hbij : BijOn κ (Ici 0) (Ico 0 1) := by
    refine ⟨hmaps, hmono.injOn, ?_⟩
    intro y hy
    obtain ⟨hy0, hy1⟩ := hy
    rcases eq_or_lt_of_le hy0 with rfl | hypos
    · exact ⟨0, mem_Ici.mpr le_rfl, hκ0⟩
    · have hev : ∀ᶠ X : ℝ in atTop, y < κ X := hlim.eventually (Ioi_mem_nhds hy1)
      obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
      set X : ℝ := max X₀ 0 with hX
      have hXnn : 0 ≤ X := le_max_right _ _
      have hκX : y < κ X := hX₀ X (le_max_left _ _)
      have hcontX : ContinuousOn κ (Icc 0 X) :=
        hcont.mono (fun z hz => mem_Ici.mpr hz.1)
      have hyIcc : y ∈ Icc (κ 0) (κ X) := ⟨by rw [hκ0]; exact hy0, hκX.le⟩
      obtain ⟨x, hxIcc, hκx⟩ := intermediate_value_Icc hXnn hcontX hyIcc
      exact ⟨x, mem_Ici.mpr hxIcc.1, hκx⟩
  set g := Function.invFunOn κ (Ici 0) with hgdef
  have hgmem : ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ g y ∧ κ (g y) = y := by
    intro y hy
    obtain ⟨x, hx, hκx⟩ := hbij.surjOn hy
    exact ⟨Function.invFunOn_mem ⟨x, hx, hκx⟩, Function.invFunOn_eq ⟨x, hx, hκx⟩⟩
  have hgκ : ∀ x : ℝ, 0 ≤ x → g (κ x) = x := by
    intro x hx
    obtain ⟨hg0, hgg⟩ := hgmem (κ x) (hmaps hx)
    exact hmono.injOn hg0 hx hgg
  have hg0 : g 0 = 0 := by
    have h := hgκ 0 le_rfl
    rwa [hκ0] at h
  have hgmono : StrictMonoOn g (Ico 0 1) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    obtain ⟨hg₁, hκg₁⟩ := hgmem y₁ hy₁
    obtain ⟨hg₂, hκg₂⟩ := hgmem y₂ hy₂
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt'
    · have hyy : y₂ = y₁ := by rw [← hκg₂, ← hκg₁, heq]
      linarith
    · have h := hmono hg₂ hg₁ hlt'
      rw [hκg₂, hκg₁] at h
      linarith
  have hgcont : ContinuousOn g (Ico 0 1) := by
    intro y₀ hy₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨hx₀, hκx₀⟩ := hgmem y₀ hy₀
    have hup : y₀ < κ (g y₀ + (ε / 2)) := by
      have h := hmono hx₀ (by linarith : (0 : ℝ) ≤ g y₀ + (ε / 2)) (by linarith)
      rwa [hκx₀] at h
    have hupper : ∀ y ∈ Ico (0 : ℝ) 1, y < κ (g y₀ + (ε / 2)) → g y < g y₀ + (ε / 2) := by
      intro y hy hy'
      obtain ⟨hgy, hκgy⟩ := hgmem y hy
      by_contra hle
      push Not at hle
      have hle2 : κ (g y₀ + (ε / 2)) ≤ κ (g y) :=
        hmono.monotoneOn (mem_Ici.mpr (by linarith)) hgy hle
      rw [hκgy] at hle2
      linarith
    have hlower : ∀ y ∈ Ico (0 : ℝ) 1, κ (max (g y₀ - (ε / 2)) 0) < y →
        g y₀ - (ε / 2) < g y := by
      intro y hy hy'
      obtain ⟨hgy, hκgy⟩ := hgmem y hy
      by_contra hle
      push Not at hle
      have hle2 : κ (g y) ≤ κ (max (g y₀ - (ε / 2)) 0) :=
        hmono.monotoneOn hgy (mem_Ici.mpr (le_max_right _ _)) (le_trans hle (le_max_left _ _))
      rw [hκgy] at hle2
      linarith
    rcases le_or_gt (g y₀) (ε / 2) with hcase | hcase
    · refine ⟨κ (g y₀ + (ε / 2)) - y₀, sub_pos.mpr hup, ?_⟩
      intro y hy hdist
      rw [Real.dist_eq, abs_lt] at hdist
      have h1 := hupper y hy (by linarith [hdist.2])
      obtain ⟨hgy, -⟩ := hgmem y hy
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · have hmax : max (g y₀ - (ε / 2)) 0 = g y₀ - (ε / 2) := max_eq_left (by linarith)
      have hlow : κ (g y₀ - (ε / 2)) < y₀ := by
        have h := hmono (by linarith : (0 : ℝ) ≤ g y₀ - (ε / 2)) hx₀ (by linarith)
        rwa [hκx₀] at h
      refine ⟨min (κ (g y₀ + (ε / 2)) - y₀) (y₀ - κ (g y₀ - (ε / 2))),
        lt_min (sub_pos.mpr hup) (sub_pos.mpr hlow), ?_⟩
      intro y hy hdist
      rw [Real.dist_eq, abs_lt] at hdist
      have h1 := hupper y hy (by
        have h := min_le_left (κ (g y₀ + (ε / 2)) - y₀) (y₀ - κ (g y₀ - (ε / 2)))
        linarith [hdist.2])
      have h2 := hlower y hy (by
        rw [hmax]
        have h := min_le_right (κ (g y₀ + (ε / 2)) - y₀) (y₀ - κ (g y₀ - (ε / 2)))
        linarith [hdist.1])
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  have hgtend : Tendsto g (𝓝[<] 1) atTop := by
    rw [tendsto_atTop]
    intro M
    have hc : κ (max M 0) ∈ Ico (0 : ℝ) 1 := hmaps (mem_Ici.mpr (le_max_right _ _))
    have hev : ∀ᶠ y : ℝ in 𝓝[<] 1, κ (max M 0) < y :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hc.2)
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hy1
    have hyIco : y ∈ Ico (0 : ℝ) 1 := ⟨le_trans hc.1 hy.le, hy1⟩
    obtain ⟨hgy, hκgy⟩ := hgmem y hyIco
    by_contra hlt
    push Not at hlt
    have h := hmono hgy (mem_Ici.mpr (le_max_right _ _))
      (lt_of_lt_of_le hlt (le_max_left _ _))
    rw [hκgy] at h
    linarith
  exact ⟨hg0, hgcont, hgmono, hgtend⟩

end Sub.S9254

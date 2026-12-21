import Mathlib
import Audit.A7552

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9255

open Set Filter Topology MeasureTheory
open Audit.A7552

theorem prove_claim_4 : Audit.A7552.claim_4 := by
  intro a k₁ k₂ ha hk₁ hk₂
  obtain ⟨hacont, hamono, ha0, hamaps, halim⟩ := ha
  obtain ⟨hk₁cont, hk₁mono, hk₁0, hk₁maps, hk₁lim⟩ := hk₁
  obtain ⟨hk₂cont, hk₂mono, hk₂0, hk₂maps, hk₂lim⟩ := hk₂

  have hbij : BijOn k₁ (Ici 0) (Ico 0 1) := by
    refine ⟨hk₁maps, hk₁mono.injOn, ?_⟩
    intro y hy
    obtain ⟨hy0, hy1⟩ := hy
    rcases eq_or_lt_of_le hy0 with rfl | hypos
    · exact ⟨0, mem_Ici.mpr le_rfl, hk₁0⟩
    · have hev : ∀ᶠ X : ℝ in atTop, y < k₁ X := hk₁lim.eventually (Ioi_mem_nhds hy1)
      obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
      set X : ℝ := max X₀ 0 with hX
      have hXnn : 0 ≤ X := le_max_right _ _
      have hk₁X : y < k₁ X := hX₀ X (le_max_left _ _)
      have hk₁contX : ContinuousOn k₁ (Icc 0 X) :=
        hk₁cont.mono (fun z hz => mem_Ici.mpr hz.1)
      have hyIcc : y ∈ Icc (k₁ 0) (k₁ X) := ⟨by rw [hk₁0]; exact hy0, hk₁X.le⟩
      obtain ⟨x, hxIcc, hk₁x⟩ := intermediate_value_Icc hXnn hk₁contX hyIcc
      exact ⟨x, mem_Ici.mpr hxIcc.1, hk₁x⟩
  set g := Function.invFunOn k₁ (Ici 0) with hgdef
  have hgmem : ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ g y ∧ k₁ (g y) = y := by
    intro y hy
    obtain ⟨x, hx, hk₁x⟩ := hbij.surjOn hy
    exact ⟨Function.invFunOn_mem ⟨x, hx, hk₁x⟩, Function.invFunOn_eq ⟨x, hx, hk₁x⟩⟩
  have hgk₁ : ∀ x : ℝ, 0 ≤ x → g (k₁ x) = x := by
    intro x hx
    obtain ⟨hg0, hgg⟩ := hgmem (k₁ x) (hk₁maps hx)
    exact hk₁mono.injOn hg0 hx hgg
  have hg0 : g 0 = 0 := by
    have h := hgk₁ 0 le_rfl
    rwa [hk₁0] at h
  have hgmono : StrictMonoOn g (Ico 0 1) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    obtain ⟨hg₁, hk₁g₁⟩ := hgmem y₁ hy₁
    obtain ⟨hg₂, hk₁g₂⟩ := hgmem y₂ hy₂
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt'
    · have hyy : y₂ = y₁ := by rw [← hk₁g₂, ← hk₁g₁, heq]
      linarith
    · have h := hk₁mono hg₂ hg₁ hlt'
      rw [hk₁g₂, hk₁g₁] at h
      linarith
  have hgcont : ContinuousOn g (Ico 0 1) := by
    intro y₀ hy₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨hx₀, hk₁x₀⟩ := hgmem y₀ hy₀
    have hup : y₀ < k₁ (g y₀ + (ε / 2)) := by
      have h := hk₁mono hx₀ (by linarith : (0 : ℝ) ≤ g y₀ + (ε / 2)) (by linarith)
      rwa [hk₁x₀] at h
    have hupper : ∀ y ∈ Ico (0 : ℝ) 1, y < k₁ (g y₀ + (ε / 2)) → g y < g y₀ + (ε / 2) := by
      intro y hy hy'
      obtain ⟨hgy, hk₁gy⟩ := hgmem y hy
      by_contra hle
      push Not at hle
      have hle2 : k₁ (g y₀ + (ε / 2)) ≤ k₁ (g y) :=
        hk₁mono.monotoneOn (mem_Ici.mpr (by linarith)) hgy hle
      rw [hk₁gy] at hle2
      linarith
    have hlower : ∀ y ∈ Ico (0 : ℝ) 1, k₁ (max (g y₀ - (ε / 2)) 0) < y →
        g y₀ - (ε / 2) < g y := by
      intro y hy hy'
      obtain ⟨hgy, hk₁gy⟩ := hgmem y hy
      by_contra hle
      push Not at hle
      have hle2 : k₁ (g y) ≤ k₁ (max (g y₀ - (ε / 2)) 0) :=
        hk₁mono.monotoneOn hgy (mem_Ici.mpr (le_max_right _ _)) (le_trans hle (le_max_left _ _))
      rw [hk₁gy] at hle2
      linarith
    rcases le_or_gt (g y₀) (ε / 2) with hcase | hcase
    · refine ⟨k₁ (g y₀ + (ε / 2)) - y₀, sub_pos.mpr hup, ?_⟩
      intro y hy hdist
      rw [Real.dist_eq, abs_lt] at hdist
      have h1 := hupper y hy (by linarith [hdist.2])
      obtain ⟨hgy, -⟩ := hgmem y hy
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · have hmax : max (g y₀ - (ε / 2)) 0 = g y₀ - (ε / 2) := max_eq_left (by linarith)
      have hlow : k₁ (g y₀ - (ε / 2)) < y₀ := by
        have h := hk₁mono (by linarith : (0 : ℝ) ≤ g y₀ - (ε / 2)) hx₀ (by linarith)
        rwa [hk₁x₀] at h
      refine ⟨min (k₁ (g y₀ + (ε / 2)) - y₀) (y₀ - k₁ (g y₀ - (ε / 2))),
        lt_min (sub_pos.mpr hup) (sub_pos.mpr hlow), ?_⟩
      intro y hy hdist
      rw [Real.dist_eq, abs_lt] at hdist
      have h1 := hupper y hy (by
        have h := min_le_left (k₁ (g y₀ + (ε / 2)) - y₀) (y₀ - k₁ (g y₀ - (ε / 2)))
        linarith [hdist.2])
      have h2 := hlower y hy (by
        rw [hmax]
        have h := min_le_right (k₁ (g y₀ + (ε / 2)) - y₀) (y₀ - k₁ (g y₀ - (ε / 2)))
        linarith [hdist.1])
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  have hgtend : Tendsto g (𝓝[<] 1) atTop := by
    rw [tendsto_atTop]
    intro M
    have hc : k₁ (max M 0) ∈ Ico (0 : ℝ) 1 := hk₁maps (mem_Ici.mpr (le_max_right _ _))
    have hev : ∀ᶠ y : ℝ in 𝓝[<] 1, k₁ (max M 0) < y :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hc.2)
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hy1
    have hyIco : y ∈ Ico (0 : ℝ) 1 := ⟨le_trans hc.1 hy.le, hy1⟩
    obtain ⟨hgy, hk₁gy⟩ := hgmem y hyIco
    by_contra hlt
    push Not at hlt
    have h := hk₁mono hgy (mem_Ici.mpr (le_max_right _ _))
      (lt_of_lt_of_le hlt (le_max_left _ _))
    rw [hk₁gy] at h
    linarith
  have hgmaps : MapsTo g (Ico 0 1) (Ici 0) :=
    fun y hy => mem_Ici.mpr (hgmem y hy).1
  have hk₂lim' : Tendsto k₂ atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hk₂lim, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (hk₂maps (mem_Ici.mpr hx)).2
  constructor
  · refine ⟨hk₁cont.comp hacont hamaps, hk₁mono.comp hamono hamaps, ?_,
      hk₁maps.comp hamaps, hk₁lim.comp halim⟩
    show k₁ (a 0) = 0
    rw [ha0, hk₁0]
  · refine ⟨hgcont.comp hk₂cont hk₂maps, hgmono.comp hk₂mono hk₂maps, ?_,
      hgmaps.comp hk₂maps, hgtend.comp hk₂lim'⟩
    show g (k₂ 0) = 0
    rw [hk₂0]
    exact hg0

end Sub.S9255

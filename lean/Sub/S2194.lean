import Mathlib
import Audit.A1652

set_option autoImplicit false

namespace Sub.S2194

open Filter Topology

theorem solution : Audit.A1652.claim_2 := by
  intro T F hG
  unfold Audit.A1652.GenPseudoHomog at hG
  obtain ⟨hT, hFmap, hHom⟩ := hG
  unfold Audit.A1652.IsTNorm at hT
  obtain ⟨hTmap, hTcomm, hTassoc, hTmono, hTid⟩ := hT
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨le_refl 0, by norm_num⟩
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨by norm_num, le_refl 1⟩
  have hmem_mul : ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      x * y ∈ Set.Icc 0 1 := by
    intro x y hx hy
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    refine Set.mem_Icc.mpr ⟨mul_nonneg hx0 hy0, ?_⟩
    calc x * y ≤ x * 1 := mul_le_mul_of_nonneg_left hy1 hx0
    _ = x := mul_one x
    _ ≤ 1 := hx1
  -- Forward formula: F λ z = T (λ*z) λ, from homogeneity with (z,1).
  have hFormulaF : ∀ lam z : ℝ, lam ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
      F lam z = T (lam * z) lam := by
    intro lam z hlam hz
    have h := hHom z 1 lam hz h11 hlam
    rw [hTid z hz, mul_one] at h
    exact h.symm
  -- Bounds for a t-norm: 0 ≤ T x y ≤ min x y.
  have hTle : ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      0 ≤ T x y ∧ T x y ≤ min x y := by
    intro x y hx hy
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    have hle1 : T x y ≤ x := by
      calc T x y ≤ T x 1 := hTmono x y 1 hx hy h11 hy1
      _ = x := hTid x hx
    have hle2 : T x y ≤ y := by
      calc T x y = T y x := hTcomm x y hx hy
      _ ≤ T y 1 := hTmono y x 1 hy hx h11 hx1
      _ = y := hTid y hy
    exact ⟨(Set.mem_Icc.mp (hTmap x y hx hy)).1, le_min hle1 hle2⟩
  have hT00 : T 0 0 = 0 := by
    have h := hTle 0 0 h01 h01
    simp at h ⊢
    exact le_antisymm h.2 h.1
  -- Ratio min/max lies in [0,1].
  have hratio : ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      min x y / max x y ∈ Set.Icc 0 1 := by
    intro x y hx hy
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    by_cases hm : max x y = 0
    · have hmin : min x y = 0 :=
        le_antisymm (by rw [← hm]; exact min_le_max) (le_min hx0 hy0)
      rw [hmin, hm]
      simp [h01]
    · have hm0 : (0 : ℝ) ≤ max x y := le_max_of_le_left hx0
      refine Set.mem_Icc.mpr ⟨div_nonneg (le_min hx0 hy0) hm0, ?_⟩
      exact div_le_one_of_le₀ min_le_max hm0
  -- Backward formula away from the origin:
  -- T x y = F (max x y) (min x y / max x y).
  have hFormulaT : ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      max x y ≠ 0 → T x y = F (max x y) (min x y / max x y) := by
    intro x y hx hy hmne
    have hms : max x y * (min x y / max x y) = min x y := by
      field_simp
    have h := hHom (min x y / max x y) 1 (max x y) (hratio x y hx hy) h11
      (Set.mem_Icc.mpr ⟨le_max_of_le_left (Set.mem_Icc.mp hx).1,
        max_le (Set.mem_Icc.mp hx).2 (Set.mem_Icc.mp hy).2⟩)
    rw [hTid _ (hratio x y hx hy), mul_one, hms] at h
    have hxy : T x y = T (min x y) (max x y) := by
      rcases le_total x y with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle]
        exact hTcomm x y hx hy
    rw [hxy, h]
  constructor
  · -- T continuous → F continuous, via F(λ,t) = T(λt,λ).
    intro hTcont
    unfold Audit.A1652.ContOnSq at hTcont ⊢
    have hmap : Set.MapsTo (fun p : ℝ × ℝ => (p.1 * p.2, p.1))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      intro p hp
      exact ⟨hmem_mul p.1 p.2 hp.1 hp.2, hp.1⟩
    have hcontg : Continuous (fun p : ℝ × ℝ => (p.1 * p.2, p.1)) :=
      (continuous_fst.mul continuous_snd).prodMk continuous_fst
    have hcomp : ContinuousOn (fun p : ℝ × ℝ => T (p.1 * p.2) p.1)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      hTcont.comp' hcontg.continuousOn hmap
    refine hcomp.congr (fun p hp => ?_)
    exact hFormulaF p.1 p.2 hp.1 hp.2
  · -- F continuous → T continuous.
    intro hFcont
    unfold Audit.A1652.ContOnSq at hFcont ⊢
    intro p0 hp0
    by_cases hm : max p0.1 p0.2 = 0
    · -- At the origin: squeeze by min.
      obtain ⟨hp01, hp02⟩ := Set.mem_Icc.mp hp0.1
      obtain ⟨hp02', hp021⟩ := Set.mem_Icc.mp hp0.2
      have e1 : p0.1 = 0 := le_antisymm (by rw [← hm]; exact le_max_left _ _) hp01
      have e2 : p0.2 = 0 := le_antisymm (by rw [← hm]; exact le_max_right _ _) hp02'
      have hp0eq : p0 = (0, 0) := Prod.ext e1 e2
      subst hp0eq
      rw [ContinuousWithinAt, hT00]
      have hmin : Tendsto (fun p : ℝ × ℝ => min p.1 p.2)
          (𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1] (0, 0)) (𝓝 0) := by
        have hc : Tendsto (fun p : ℝ × ℝ => min p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
          have h : Tendsto (fun p : ℝ × ℝ => min p.1 p.2) (𝓝 (0, 0))
              (𝓝 (min (0 : ℝ) 0)) :=
            (continuous_fst.min continuous_snd).continuousAt
          rwa [min_self] at h
        exact hc.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmin ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact (hTle p.1 p.2 hp.1 hp.2).1
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact (hTle p.1 p.2 hp.1 hp.2).2
    · -- Away from the origin: T = F ∘ φ.
      have hmaxIcc : max p0.1 p0.2 ∈ Set.Icc 0 1 :=
        Set.mem_Icc.mpr ⟨le_max_of_le_left (Set.mem_Icc.mp hp0.1).1,
          max_le (Set.mem_Icc.mp hp0.1).2 (Set.mem_Icc.mp hp0.2).2⟩
      have hφmap : Set.MapsTo
          (fun p : ℝ × ℝ => (max p.1 p.2, min p.1 p.2 / max p.1 p.2))
          (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
        intro p hp
        exact ⟨Set.mem_Icc.mpr ⟨le_max_of_le_left (Set.mem_Icc.mp hp.1).1,
          max_le (Set.mem_Icc.mp hp.1).2 (Set.mem_Icc.mp hp.2).2⟩,
          hratio p.1 p.2 hp.1 hp.2⟩
      have hφcont : ContinuousAt
          (fun p : ℝ × ℝ => (max p.1 p.2, min p.1 p.2 / max p.1 p.2)) p0 :=
        ((continuous_fst.max continuous_snd).continuousAt).prodMk
          (((continuous_fst.min continuous_snd).continuousAt).div
            ((continuous_fst.max continuous_snd).continuousAt) hm)
      have hcomp0 : ContinuousWithinAt
          ((fun q : ℝ × ℝ => F q.1 q.2) ∘
            (fun p : ℝ × ℝ => (max p.1 p.2, min p.1 p.2 / max p.1 p.2)))
          (Set.Icc 0 1 ×ˢ Set.Icc 0 1) p0 :=
        ContinuousWithinAt.comp (hFcont _ (hφmap hp0))
          hφcont.continuousWithinAt hφmap
      refine hcomp0.congr_of_eventuallyEq ?_ ?_
      · have hev : ∀ᶠ p in 𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1] p0,
            max p.1 p.2 ≠ 0 := by
          have hne := ((continuous_fst.max continuous_snd).continuousAt
            (x := p0)).eventually_ne hm
          exact hne.filter_mono nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin, hev] with p hp hpne
        exact hFormulaT p.1 p.2 hp.1 hp.2 hpne
      · exact hFormulaT p0.1 p0.2 hp0.1 hp0.2 hm

end Sub.S2194

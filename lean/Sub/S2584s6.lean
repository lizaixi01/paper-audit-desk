import Mathlib
import Audit.A2584
import Audit.A2584s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2584s6

theorem solution : Audit.A2584.claim_6 ↔ Audit.A2584s6.claim_1 := by
  have hG_iff : ∀ T F : ℝ → ℝ → ℝ,
      Audit.A2584.GenPseudoHomog T F ↔ Audit.A2584s6.IsGeneralPseudoHomogeneous T F := by
    intro T F
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩
      exact ⟨⟨fun x hx y hy => h1 x y hx hy, fun x hx y hy => h2 x y hx hy,
        fun x hx y hy z hz => h3 x y z hx hy hz,
        fun x hx y hy z hz hyz => h4 x y z hx hy hz hyz, h5⟩,
        fun x hx y hy => h6 x y hx hy,
        fun x hx y hy l hl => h7 x y l hx hy hl⟩
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩
      exact ⟨⟨fun x y hx hy => h1 x hx y hy, fun x y hx hy => h2 x hx y hy,
        fun x y z hx hy hz => h3 x hx y hy z hz,
        fun x y z hx hy hz hyz => h4 x hx y hy z hz hyz, h5⟩,
        fun x y hx hy => h6 x hx y hy,
        fun x y l hx hy hl => h7 x hx y hy l hl⟩
  have hnhds : ∀ x0 : ℝ, x0 ∈ Set.Ioo (0 : ℝ) 1 →
      nhdsWithin x0 (Set.Ioc x0 1) = nhdsWithin x0 (Set.Ioi x0) := by
    intro x0 hx0
    apply le_antisymm
    · exact nhdsWithin_mono x0 Set.Ioc_subset_Ioi_self
    · refine le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr ?_)
      have h1 : Set.Ioi x0 ∈ nhdsWithin x0 (Set.Ioi x0) := self_mem_nhdsWithin
      have h2 : Set.Iic (1 : ℝ) ∈ nhdsWithin x0 (Set.Ioi x0) :=
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hx0.2)
      filter_upwards [h1, h2] with x hx1 hx2
      exact ⟨hx1, hx2⟩
  constructor
  · intro h T F x0 hG hx0 hlim
    rw [hnhds x0 hx0] at hlim
    obtain ⟨h1, h2, h3⟩ := h T F ((hG_iff T F).mpr hG) x0 hx0 hlim
    refine ⟨h1, fun x hx y hy => h2 x y hx hy, ?_⟩
    rcases h3 with h3a | ⟨ht0, c, hc, h3b⟩
    · exact Or.inl (fun x hx y hy => h3a x y hx hy)
    · refine Or.inr ⟨ht0, c, hc.1, hc.2, fun x hx y hy => ?_⟩
      obtain ⟨ha, hb⟩ := h3b x y hx hy
      refine ⟨ha, fun hn => hb ?_⟩
      by_cases h1 : 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1
      · right
        by_contra h2
        exact hn ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩
      · exact Or.inl h1
  · intro h T F hG x0 hx0 hlim
    rw [← hnhds x0 hx0] at hlim
    obtain ⟨h1, h2, h3⟩ := h T F x0 ((hG_iff T F).mp hG) hx0 hlim
    refine ⟨h1, fun x y hx hy => h2 x hx y hy, ?_⟩
    rcases h3 with h3a | ⟨ht0, c, hc0, hc1, h3b⟩
    · exact Or.inl (fun x y hx hy => h3a x hx y hy)
    · refine Or.inr ⟨ht0, c, ⟨hc0, hc1⟩, fun x y hx hy => ?_⟩
      obtain ⟨ha, hb⟩ := h3b x hx y hy
      refine ⟨ha, fun hn => hb ?_⟩
      rintro ⟨hx0', hx1', hy0', hy1', hnc⟩
      rcases hn with hnot | hcnd
      · exact hnot ⟨hx0', hx1', hy0', hy1'⟩
      · exact hnc hcnd

end Sub.S2584s6

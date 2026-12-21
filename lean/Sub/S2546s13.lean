import Mathlib
import Audit.A2546
import Audit.A2546s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2546s13

theorem solution : Audit.A2546.claim_13 ↔ Audit.A2546s13.claim_1 := by
  have diam_eq_one_iff_isLUB :
      ∀ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))),
        Metric.diam S = 1 ↔ IsLUB {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, dist x y = r} 1 := by
    intro d S
    constructor
    · intro hdiam
      have h_ne_top : Metric.ediam S ≠ ⊤ := by
        intro htop
        unfold Metric.diam at hdiam
        rw [htop, ENNReal.toReal_top] at hdiam
        norm_num at hdiam
      have h_ediam : Metric.ediam S = 1 := by
        have h_toReal : (Metric.ediam S).toReal = 1 := hdiam
        rw [← ENNReal.ofReal_toReal h_ne_top, h_toReal, ENNReal.ofReal_one]
      constructor
      · intro r ⟨x, hx, y, hy, hr⟩
        rw [← hr, dist_edist]
        have h1 : edist x y ≤ Metric.ediam S := Metric.edist_le_ediam_of_mem hx hy
        rw [h_ediam] at h1
        have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
        rwa [ENNReal.toReal_one] at h2
      · intro b hb
        have hb_nonneg : 0 ≤ b := by
          rcases Set.eq_empty_or_nonempty S with h_empty | ⟨x₀, hx₀⟩
          · rw [h_empty, Metric.diam_empty] at hdiam
            norm_num at hdiam
          · have h0 : dist x₀ x₀ ≤ b := hb ⟨x₀, hx₀, x₀, hx₀, rfl⟩
            rw [dist_self] at h0
            exact h0
        have h_ediam_le : Metric.ediam S ≤ ENNReal.ofReal b :=
          Metric.ediam_le fun x hx y hy => by
            rw [edist_dist]
            exact ENNReal.ofReal_le_ofReal (hb ⟨x, hx, y, hy, rfl⟩)
        rw [h_ediam] at h_ediam_le
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_ediam_le
        rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal hb_nonneg] at h1
    · intro hLUB
      have hub : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 :=
        fun x hx y hy => hLUB.1 ⟨x, hx, y, hy, rfl⟩
      have h_ediam_le : Metric.ediam S ≤ ENNReal.ofReal 1 :=
        Metric.ediam_le fun x hx y hy => by
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (hub x hx y hy)
      have h_ne_top : Metric.ediam S ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_ediam_le
      have hle : Metric.diam S ≤ 1 := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_ediam_le
        rwa [ENNReal.toReal_ofReal zero_le_one] at h1
      have hge : 1 ≤ Metric.diam S :=
        hLUB.2 fun r ⟨x, hx, y, hy, hr⟩ => by
          rw [← hr, dist_edist]
          exact ENNReal.toReal_mono h_ne_top (Metric.edist_le_ediam_of_mem hx hy)
      exact le_antisymm hle hge
  have enough_iff : ∀ d : ℕ, Audit.A2546.Enough d (d + 1) ↔ Audit.A2546s13.borsukConjecture d := by
    intro d
    unfold Audit.A2546.Enough Audit.A2546.Partition Audit.A2546s13.borsukConjecture
    constructor
    · intro h S hLUB
      have hdiam : Metric.diam S = 1 := (diam_eq_one_iff_isLUB d S).mpr hLUB
      have hub : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 :=
        fun x hx y hy => hLUB.1 ⟨x, hx, y, hy, rfl⟩
      obtain ⟨P, hU, hdisj, hdiamP⟩ := h S hdiam
      refine ⟨P, hU.symm, hdisj, fun i => ?_⟩
      refine ⟨Metric.diam (P i), hdiamP i, fun x hx y hy => ?_⟩
      have hsub : ∀ z ∈ P i, z ∈ S := fun z hz => by
        rw [hU]
        exact Set.mem_iUnion.mpr ⟨i, hz⟩
      have hPi_le : Metric.ediam (P i) ≤ ENNReal.ofReal 1 :=
        Metric.ediam_le fun a ha b hb => by
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (hub a (hsub a ha) b (hsub b hb))
      have hPi_ne_top : Metric.ediam (P i) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPi_le
      rw [dist_edist]
      exact ENNReal.toReal_mono hPi_ne_top (Metric.edist_le_ediam_of_mem hx hy)
    · intro h S hdiam
      have hLUB : IsLUB {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, dist x y = r} 1 :=
        (diam_eq_one_iff_isLUB d S).mp hdiam
      obtain ⟨P, hU, hdisj, hδ⟩ := h S hLUB
      refine ⟨P, hU.symm, hdisj, fun i => ?_⟩
      obtain ⟨δ, hδ_lt, hδ_le⟩ := hδ i
      have he : Metric.ediam (P i) ≤ ENNReal.ofReal (max δ 0) :=
        Metric.ediam_le fun x hx y hy => by
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (le_trans (hδ_le x hx y hy) (le_max_left δ 0))
      have hle : Metric.diam (P i) ≤ max δ 0 := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
        rwa [ENNReal.toReal_ofReal (le_max_right δ 0)] at h1
      exact lt_of_le_of_lt hle (max_lt hδ_lt zero_lt_one)
  unfold Audit.A2546.claim_13 Audit.A2546s13.claim_1
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hb => h1 ((enough_iff 1325).mpr hb),
           fun d hd hb => h2 d hd ((enough_iff d).mpr hb)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun he => h1 ((enough_iff 1325).mp he),
           fun d hd he => h2 d hd ((enough_iff d).mp he)⟩

end Sub.S2546s13

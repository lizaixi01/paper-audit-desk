import Mathlib
import Audit.A3918
import Audit.A3918s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3918s21

theorem solution : Audit.A3918.claim_21 ↔ Audit.A3918s21.claim_1 := by
  constructor
  · intro hA n r hr hn i hi j hj
    have hEq := hA 7 (by norm_num)
    have hmem : ({2, 3, 7} : Finset ℕ) ∈ Audit.A3918.modelK 7 := by decide
    have himg : Audit.A3918.hmMap 3 ({2, 3, 7} : Finset ℕ) = {1, 4, 7} := by decide
    have hmem2 : ({1, 4, 7} : Finset ℕ) ∈
        (Audit.A3918.modelK 7).image (Audit.A3918.hmMap 3) := by
      rw [Finset.mem_image]
      exact ⟨{2, 3, 7}, hmem, himg⟩
    rw [hEq] at hmem2
    have hnot : ¬ ({1, 4, 7} : Finset ℕ) ∈ Audit.A3918.modelK 7 := by decide
    have hfalse : False := hnot hmem2
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> contradiction
  · intro hB n hn
    have h := hB 5 2 (by norm_num) (by norm_num) 4 (by decide) 1 (by decide)
    have h2 := h.2.1 (by decide)
    obtain ⟨⟨Xp, hEq, hXp_i, hXp_j⟩, -⟩ := h2
    have h4Xp : (4 : ℕ) ∈ Xp :=
      hXp_i.mpr (by simp [Audit.A3918s21.intervalNs])
    have h1Xp : (1 : ℕ) ∉ Xp := by
      intro hh
      have hh2 := hXp_j.mp hh
      simp [Audit.A3918s21.intervalNs] at hh2
    have m123s : ({1, 2, 3} : Finset ℕ) ∈
        Audit.A3918s21.shiftFam 4 1 (Audit.A3918s21.kFam 5) := by decide
    have m125s : ({1, 2, 5} : Finset ℕ) ∈
        Audit.A3918s21.shiftFam 4 1 (Audit.A3918s21.kFam 5) := by decide
    have m123 : ({1, 2, 3} : Finset ℕ) ∈ Audit.A3918s21.kFamOf 5 Xp := by
      rw [← hEq]
      exact m123s
    have m125 : ({1, 2, 5} : Finset ℕ) ∈ Audit.A3918s21.kFamOf 5 Xp := by
      rw [← hEq]
      exact m125s
    simp only [Audit.A3918s21.kFamOf, Finset.mem_insert, Finset.mem_filter] at m123 m125
    have hcard123 : 2 ≤ (({1, 2, 3} : Finset ℕ) ∩ Xp).card := by
      rcases m123 with heq | ⟨-, hc⟩
      · have hh : (1 : ℕ) ∈ Xp := by
          rw [← heq]
          simp
        exact absurd hh h1Xp
      · exact hc
    have hcard125 : 2 ≤ (({1, 2, 5} : Finset ℕ) ∩ Xp).card := by
      rcases m125 with heq | ⟨-, hc⟩
      · have hh : (1 : ℕ) ∈ Xp := by
          rw [← heq]
          simp
        exact absurd hh h1Xp
      · exact hc
    have h2Xp : (2 : ℕ) ∈ Xp := by
      by_contra h2not
      have hsub : ({1, 2, 3} : Finset ℕ) ∩ Xp ⊆ {3} := by
        intro x hx
        rw [Finset.mem_inter] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.1 with rfl | rfl | rfl
        · exact absurd hx.2 h1Xp
        · exact absurd hx.2 h2not
        · rfl
      have hle : (({1, 2, 3} : Finset ℕ) ∩ Xp).card ≤ 1 := by
        have hc := Finset.card_le_card hsub
        simpa using hc
      omega
    have h3Xp : (3 : ℕ) ∈ Xp := by
      by_contra h3not
      have hsub : ({1, 2, 3} : Finset ℕ) ∩ Xp ⊆ {2} := by
        intro x hx
        rw [Finset.mem_inter] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.1 with rfl | rfl | rfl
        · exact absurd hx.2 h1Xp
        · rfl
        · exact absurd hx.2 h3not
      have hle : (({1, 2, 3} : Finset ℕ) ∩ Xp).card ≤ 1 := by
        have hc := Finset.card_le_card hsub
        simpa using hc
      omega
    have h5Xp : (5 : ℕ) ∈ Xp := by
      by_contra h5not
      have hsub : ({1, 2, 5} : Finset ℕ) ∩ Xp ⊆ {2} := by
        intro x hx
        rw [Finset.mem_inter] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.1 with rfl | rfl | rfl
        · exact absurd hx.2 h1Xp
        · rfl
        · exact absurd hx.2 h5not
      have hle : (({1, 2, 5} : Finset ℕ) ∩ Xp).card ≤ 1 := by
        have hc := Finset.card_le_card hsub
        simpa using hc
      omega
    have hsub245 : ({2, 4, 5} : Finset ℕ) ⊆ Xp := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h2Xp
      · exact h4Xp
      · exact h5Xp
    have hcard245 : 2 ≤ (({2, 4, 5} : Finset ℕ) ∩ Xp).card := by
      rw [Finset.inter_eq_left.mpr hsub245]
      norm_num
    have m245of : ({2, 4, 5} : Finset ℕ) ∈ Audit.A3918s21.kFamOf 5 Xp := by
      simp only [Audit.A3918s21.kFamOf, Finset.mem_insert, Finset.mem_filter]
      right
      exact ⟨by decide, hcard245⟩
    rw [← hEq] at m245of
    have hnot245 : ¬ ({2, 4, 5} : Finset ℕ) ∈
        Audit.A3918s21.shiftFam 4 1 (Audit.A3918s21.kFam 5) := by decide
    have hfalse : False := hnot245 m245of
    contradiction

end Sub.S3918s21

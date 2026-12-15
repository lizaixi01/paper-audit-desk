import Mathlib
import Audit.A3918
import Audit.A3918s39

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3918s39

theorem solution : Audit.A3918.claim_39 ↔ Audit.A3918s39.claim_1 := by
  constructor
  · intro h39
    intro n r hr1 hr2 i hi j hj G hG Gp hshift
    have hcase : Audit.A3918.centerCase 7 3 2 1 ({2, 3, 4} : Finset ℕ)
        ({{1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6}, {1, 2, 7}, {2, 3, 4},
          {2, 3, 5}, {2, 3, 6}, {2, 3, 7}, {2, 4, 5}, {2, 4, 6}, {2, 4, 7},
          {1, 3, 4}} : Finset (Finset ℕ)) := by
      refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, ?_, ?_, by decide, by decide⟩
      · intro A hA
        fin_cases hA <;> decide
      · intro A hA B hB
        fin_cases hA <;> fin_cases hB <;> decide
    have hd := h39 7 3 2 1 ({2, 3, 4} : Finset ℕ)
      ({{1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6}, {1, 2, 7}, {2, 3, 4},
        {2, 3, 5}, {2, 3, 6}, {2, 3, 7}, {2, 4, 5}, {2, 4, 6}, {2, 4, 7},
        {1, 3, 4}} : Finset (Finset ℕ)) hcase
      ({2, 3, 5} : Finset ℕ) (by decide) (by decide) (by decide)
      3 (by decide) 4 (by decide) (by decide)
      ({1, 4, 6} : Finset ℕ) (by decide) (by decide) (by decide)
      (Finset.not_disjoint_iff.mpr ⟨4, by decide, by decide⟩)
      (Finset.not_disjoint_iff.mpr ⟨6, by decide, by decide⟩)
      (by decide)
    have hmemW : (4 : ℕ) ∈ insert 2 (({1, 4, 6} : Finset ℕ).erase 1) := by decide
    have hmemU : (4 : ℕ) ∈ insert 1 ((insert 4 (({2, 3, 5} : Finset ℕ).erase 3)).erase 2) := by decide
    have hfalse : False := Finset.disjoint_left.mp hd hmemW hmemU
    cases hfalse
  · intro h1
    intro n r i j X F hcase Z' hZ' hiZ' hjZ' v hv u hu hcond W hW hjW huW hnot1 hnot2 hdisjW
    have hfG : Audit.A3918s39.famIso 5 (Audit.A3918s39.hFam 5 2)
        (Audit.A3918s39.hFam 5 2) := by
      refine ⟨Equiv.refl ℕ, ?_, ?_⟩
      · intro x
        exact Iff.rfl
      · simp
    have hshiftEq : Audit.A3918s39.shiftFam 4 2
        ({{3, 4}, {1, 2}, {1, 3}} : Finset (Finset ℕ)) =
        Audit.A3918s39.hFam 5 2 := by decide
    have hf := h1 5 2 (by norm_num) (by norm_num) 4 (by decide) 2 (by decide)
      (Audit.A3918s39.hFam 5 2) hfG ({{3, 4}, {1, 2}, {1, 3}} : Finset (Finset ℕ)) hshiftEq
    obtain ⟨e, heint, heeq⟩ := hf
    have hcard : (({{3, 4}, {1, 2}, {1, 3}} : Finset (Finset ℕ)).filter
        fun A => 2 ∈ A).card =
        ((Audit.A3918s39.hFam 5 2).filter fun A => e 2 ∈ A).card := by
      apply Finset.card_bij (fun A _ => A.image e)
      · intro A hA
        simp only [Finset.mem_filter] at hA ⊢
        refine ⟨?_, ?_⟩
        · rw [heeq]
          exact Finset.mem_image.mpr ⟨A, hA.1, rfl⟩
        · exact Finset.mem_image_of_mem e hA.2
      · intro A1 _ A2 _ hEq
        ext x
        constructor
        · intro hx
          have hx2 : e x ∈ A2.image e := by
            rw [← hEq]
            exact Finset.mem_image_of_mem e hx
          simp only [Finset.mem_image] at hx2
          obtain ⟨a, ha, hea⟩ := hx2
          have hax : a = x := e.injective hea
          rwa [hax] at ha
        · intro hx
          have hx1 : e x ∈ A1.image e := by
            rw [hEq]
            exact Finset.mem_image_of_mem e hx
          simp only [Finset.mem_image] at hx1
          obtain ⟨a, ha, hea⟩ := hx1
          have hax : a = x := e.injective hea
          rwa [hax] at ha
      · intro B hB
        simp only [Finset.mem_filter] at hB
        rw [heeq] at hB
        obtain ⟨A, hA, hAB⟩ := Finset.mem_image.mp hB.1
        refine ⟨A, Finset.mem_filter.mpr ⟨hA, ?_⟩, hAB⟩
        have hx2 : e 2 ∈ A.image e := by
          rw [hAB]
          exact hB.2
        simp only [Finset.mem_image] at hx2
        obtain ⟨a, ha, hea⟩ := hx2
        have ha2 : a = 2 := e.injective hea
        rwa [ha2] at ha
    have hg1 : (({{3, 4}, {1, 2}, {1, 3}} : Finset (Finset ℕ)).filter
        fun A => 2 ∈ A).card = 1 := by decide
    have hmem2 : e 2 ∈ Audit.A3918s39.intervalNs 5 := by
      rw [← heint]
      decide
    have hb : 1 ≤ e 2 ∧ e 2 ≤ 5 := by
      simpa [Audit.A3918s39.intervalNs] using hmem2
    have hor : e 2 = 1 ∨ e 2 = 2 ∨ e 2 = 3 ∨ e 2 = 4 ∨ e 2 = 5 := by omega
    rcases hor with h | h | h | h | h <;> rw [h] at hcard
    · have hc : ((Audit.A3918s39.hFam 5 2).filter fun A => (1 : ℕ) ∈ A).card = 2 := by decide
      rw [hc, hg1] at hcard
      omega
    · have hc : ((Audit.A3918s39.hFam 5 2).filter fun A => (2 : ℕ) ∈ A).card = 2 := by decide
      rw [hc, hg1] at hcard
      omega
    · have hc : ((Audit.A3918s39.hFam 5 2).filter fun A => (3 : ℕ) ∈ A).card = 2 := by decide
      rw [hc, hg1] at hcard
      omega
    · have hc : ((Audit.A3918s39.hFam 5 2).filter fun A => (4 : ℕ) ∈ A).card = 0 := by decide
      rw [hc, hg1] at hcard
      omega
    · have hc : ((Audit.A3918s39.hFam 5 2).filter fun A => (5 : ℕ) ∈ A).card = 0 := by decide
      rw [hc, hg1] at hcard
      omega

end Sub.S3918s39

import Mathlib
import Audit.A3918
import Audit.A3918s37

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3918s37

theorem solution : Audit.A3918.claim_37 ↔ Audit.A3918s37.claim_1 := by
  have hFamInter : ∀ A ∈ Audit.A3918s37.hFam 7 3, ∀ B ∈ Audit.A3918s37.hFam 7 3, ¬ Disjoint A B := by
    decide
  have hfamic : Audit.A3918s37.famIso 7 (Audit.A3918s37.hFam 7 3) (Audit.A3918s37.hFam 7 3) := by
    refine ⟨Equiv.refl ℕ, fun x => Iff.rfl, ?_⟩
    ext A
    simp
  have hshift : Audit.A3918s37.shiftFam 2 1
      (insert ({2, 3, 5} : Finset ℕ) ((Audit.A3918s37.hFam 7 3).erase ({1, 3, 5} : Finset ℕ)))
      = Audit.A3918s37.hFam 7 3 := by
    decide
  have hnotiso : ¬ Audit.A3918s37.famIso 7
      (insert ({2, 3, 5} : Finset ℕ) ((Audit.A3918s37.hFam 7 3).erase ({1, 3, 5} : Finset ℕ)))
      (Audit.A3918s37.hFam 7 3) := by
    intro h
    obtain ⟨e, _he1, he2⟩ := h
    have hAimg : ({2, 3, 5} : Finset ℕ).image e ∈ Audit.A3918s37.hFam 7 3 := by
      rw [he2]
      exact Finset.mem_image.mpr ⟨{2, 3, 5}, by decide, rfl⟩
    have hBimg : ({1, 4, 6} : Finset ℕ).image e ∈ Audit.A3918s37.hFam 7 3 := by
      rw [he2]
      exact Finset.mem_image.mpr ⟨{1, 4, 6}, by decide, rfl⟩
    have hdis : Disjoint (({2, 3, 5} : Finset ℕ).image e) (({1, 4, 6} : Finset ℕ).image e) := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, hb2⟩ := Finset.mem_image.mp hx2
      have hab : b = a := e.injective hb2
      subst hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> simp at hb
    exact hFamInter _ hAimg _ hBimg hdis
  have hcenter : Audit.A3918.centerCase 7 3 2 1 ({2, 3, 4} : Finset ℕ)
      (Audit.A3918.hilton 7 3 2 ({1, 3, 4} : Finset ℕ)) := by
    unfold Audit.A3918.centerCase Audit.A3918.uniformFam Audit.A3918.meetsFam Audit.A3918.moveF
      Audit.A3918.hilton Audit.A3918.layer Audit.A3918.initialN Audit.A3918.fullStar
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  have hne : Audit.A3918.hilton 7 3 2 ({1, 3, 4} : Finset ℕ)
      ≠ Audit.A3918.hilton 7 3 2 (insert 2 (({2, 3, 4} : Finset ℕ).erase 1)) := by
    decide
  have key : (¬ Audit.A3918.claim_37 ↔ ¬ Audit.A3918s37.claim_1) := by
    constructor
    · intro _ h1
      have hiso := h1 7 3 (by norm_num) (by norm_num) 2 (by decide) 1 (by decide)
        (Audit.A3918s37.hFam 7 3) hfamic
        (insert ({2, 3, 5} : Finset ℕ) ((Audit.A3918s37.hFam 7 3).erase ({1, 3, 5} : Finset ℕ))) hshift
      exact hnotiso hiso
    · intro _ h37
      have heq := h37 7 3 2 1 ({2, 3, 4} : Finset ℕ)
        (Audit.A3918.hilton 7 3 2 ({1, 3, 4} : Finset ℕ)) hcenter
      exact hne heq
  exact not_iff_not.mp key

end Sub.S3918s37

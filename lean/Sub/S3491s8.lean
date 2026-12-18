import Audit.A3491
import Audit.A3491s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s8

open scoped BigOperators Classical

theorem bohr_meet {N : ℕ} [NeZero N]
    (A B : Finset (Audit.A3491s8.Characters N))
    (a b : Audit.A3491s8.Characters N → ℝ) :
    Audit.A3491.bohrSetZModFin (A ∪ B) (Audit.A3491.rhoMeet A B a b) =
      Audit.A3491s8.bohr A a ∩ Audit.A3491s8.bohr B b := by
  ext x
  unfold Audit.A3491.bohrSetZModFin Audit.A3491s8.bohr
  rw [Finset.mem_filter,Finset.mem_inter,Finset.mem_filter,Finset.mem_filter]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨⟨hx,?_⟩,⟨hx,?_⟩⟩
    · intro γ hA
      have hi := h γ (Finset.mem_union.mpr (Or.inl hA))
      unfold Audit.A3491.rhoMeet at hi
      rw [if_pos hA] at hi
      by_cases hB : γ ∈ B
      · rw [if_pos hB] at hi
        exact lt_of_lt_of_le hi (min_le_left _ _)
      · rw [if_neg hB] at hi
        exact hi
    · intro γ hB
      have hi := h γ (Finset.mem_union.mpr (Or.inr hB))
      unfold Audit.A3491.rhoMeet at hi
      by_cases hA : γ ∈ A
      · rw [if_pos hA,if_pos hB] at hi
        exact lt_of_lt_of_le hi (min_le_right _ _)
      · rw [if_neg hA] at hi
        exact hi
  · rintro ⟨⟨hx,hA⟩,⟨_,hB⟩⟩
    refine ⟨hx,?_⟩
    intro γ hg
    unfold Audit.A3491.rhoMeet
    by_cases ha : γ ∈ A
    · rw [if_pos ha]
      by_cases hb : γ ∈ B
      · rw [if_pos hb]
        exact lt_min (hA γ ha) (hB γ hb)
      · rw [if_neg hb]
        exact hA γ ha
    · rw [if_neg ha]
      have hb := (Finset.mem_union.mp hg).resolve_left ha
      exact hB γ hb

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3491.claim_8 ↔ Audit.A3491s8.claim_1 := by
  unfold Audit.A3491.claim_8 Audit.A3491s8.claim_1
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨?_,h'⟩
    intro N _ hp A B a b ha hb
    rw [← bohr_meet A B a b]
    exact h N hp A B a b ha hb
  · rintro ⟨h,h'⟩
    refine ⟨?_,h'⟩
    intro N _ hp A B a b ha hb
    rw [bohr_meet A B a b]
    exact h N hp A B a b ha hb

end Sub.S3491s8

import Mathlib
import Audit.A1741
import Audit.A1741s1

set_option autoImplicit false

namespace Sub.S1741s1

def adjA : Fin 4 → Fin 4 → Bool :=
  fun u v => decide ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))

def colA : Fin 4 → Fin 4 → Bool :=
  fun u v => decide (u ≠ 3 ∧ v ≠ 3)

theorem solution : Audit.A1741.claim_1 ↔ Audit.A1741s1.claim_1 := by
  have hAnot : ¬ Audit.A1741.claim_1 := by
    rintro ⟨c, hc⟩
    have hadj01 : adjA 0 1 = true := by decide
    have hadj23 : adjA 2 3 = true := by decide
    have hmono := hc 4 1 4 adjA (by unfold Audit.A1741.simpleAdj; decide) (by decide) (by decide) (by simp) colA (by decide)
    unfold Audit.A1741.monochromaticCopy at hmono
    obtain ⟨place, hinj, hue, hhue⟩ := hmono
    have h01 := hhue 0 1 hadj01
    have h23 := hhue 2 3 hadj23
    cases hue
    · have e01 : place 0 = 3 ∨ place 1 = 3 := by
        by_contra hcon
        push_neg at hcon
        have ht : colA (place 0) (place 1) = true := by
          simp [colA, hcon.1, hcon.2]
        rw [h01] at ht
        simp at ht
      have e23 : place 2 = 3 ∨ place 3 = 3 := by
        by_contra hcon
        push_neg at hcon
        have ht : colA (place 2) (place 3) = true := by
          simp [colA, hcon.1, hcon.2]
        rw [h23] at ht
        simp at ht
      rcases e01 with e0 | e0 <;> rcases e23 with e1 | e1
      · have hcontra := hinj (show place 0 = place 2 by rw [e0, e1])
        exact absurd hcontra (by decide)
      · have hcontra := hinj (show place 0 = place 3 by rw [e0, e1])
        exact absurd hcontra (by decide)
      · have hcontra := hinj (show place 1 = place 2 by rw [e0, e1])
        exact absurd hcontra (by decide)
      · have hcontra := hinj (show place 1 = place 3 by rw [e0, e1])
        exact absurd hcontra (by decide)
    · have hp01 : place 0 ≠ 3 ∧ place 1 ≠ 3 := by
        have ht := h01
        simp [colA] at ht
        exact ht
      have hp23 : place 2 ≠ 3 ∧ place 3 ≠ 3 := by
        have ht := h23
        simp [colA] at ht
        exact ht
      have hcases : ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
      have hall : ∀ u : Fin 4, place u ≠ 3 := by
        intro u
        rcases hcases u with rfl | rfl | rfl | rfl
        · exact hp01.1
        · exact hp01.2
        · exact hp23.1
        · exact hp23.2
      have hcard : (Finset.univ.image place).card = Fintype.card (Fin 4) := by
        rw [Finset.card_image_of_injOn hinj.injOn, Finset.card_univ]
      have hmem3 : (3 : Fin 4) ∈ Finset.univ.image place := by
        rw [Finset.eq_univ_of_card _ hcard]
        exact Finset.mem_univ 3
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem3
      exact hall u hu
  have hBnot : ¬ Audit.A1741s1.claim_1 := by
    rintro ⟨c, hcpos, hc⟩
    have hmax : Audit.A1741s1.graphMaxDeg (⊥ : SimpleGraph (Fin 0)) = 0 := by
      unfold Audit.A1741s1.graphMaxDeg
      have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x
        exact Fin.elim0 x
      rw [hempty]
      simp
    have hspec := hc 0 (Fin 0) (⊥ : SimpleGraph (Fin 0)) 0 (by simp) hmax
    have hle : (Audit.A1741s1.ramseyNumberOf (⊥ : SimpleGraph (Fin 0)) : ℝ) ≤ 0 := by
      simpa using hspec
    have hzero : Audit.A1741s1.ramseyNumberOf (⊥ : SimpleGraph (Fin 0)) = 0 := by
      have hcast : (Audit.A1741s1.ramseyNumberOf (⊥ : SimpleGraph (Fin 0)) : ℝ) = 0 :=
        le_antisymm hle (Nat.cast_nonneg _)
      exact_mod_cast hcast
    have hmem : Audit.A1741s1.isRamseyFor (⊥ : SimpleGraph (Fin 0)) 1 := by
      unfold Audit.A1741s1.isRamseyFor
      refine ⟨by norm_num, ?_⟩
      intro G
      unfold Audit.A1741s1.hasMonoCopy
      refine ⟨⟨fun u => Fin.elim0 u, fun a b _ => Fin.elim0 a⟩, Or.inl ?_⟩
      intro u v _
      exact Fin.elim0 u
    have hset : ({N | Audit.A1741s1.isRamseyFor (⊥ : SimpleGraph (Fin 0)) N} : Set ℕ).Nonempty :=
      ⟨1, hmem⟩
    have hm : Audit.A1741s1.isRamseyFor (⊥ : SimpleGraph (Fin 0))
        (Audit.A1741s1.ramseyNumberOf (⊥ : SimpleGraph (Fin 0))) :=
      Nat.sInf_mem hset
    obtain ⟨hpos, _⟩ := hm
    omega
  constructor
  · intro h
    exact absurd h hAnot
  · intro h
    exact absurd h hBnot

end Sub.S1741s1

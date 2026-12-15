import Mathlib
import Audit.A4068
import Audit.A4068s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4170

theorem solution : Audit.A4068.claim_17 ↔ Audit.A4068s17.claim_1 := by
  have hC : ∀ F G, Audit.A4068.crossX F G ↔ Audit.A4068s17.isCross F G := by
    intro F G
    unfold Audit.A4068.crossX Audit.A4068s17.isCross
    simp only [Finset.not_disjoint_iff_nonempty_inter]
  have hF : ∀ n a j, Audit.A4068.coreX n a j = Audit.A4068s17.eqFamF n a j := by
    intro n a j
    rfl
  have hG : ∀ n b j, Audit.A4068.hitX n b j = Audit.A4068s17.eqFamG n b j := by
    intro n b j
    have hmem : ∀ B : Finset ℕ, (B ∈ Audit.A4068s17.eqFamG n b j) ↔
        (B ∈ Audit.A4068s17.ksets n b ∧ (B ∩ Audit.A4068s17.ground j).Nonempty) := by
      intro B
      rw [Audit.A4068s17.eqFamG]
      exact Finset.mem_filter
    apply Finset.ext
    intro B
    rw [Audit.A4068.hit_memX, hmem]
    have hL : Audit.A4068.layer (Audit.A4068.initialN n) b = Audit.A4068s17.ksets n b := rfl
    have hI : Audit.A4068.initialN j = Audit.A4068s17.ground j := rfl
    rw [hL, hI, Finset.not_disjoint_iff_nonempty_inter]
  unfold Audit.A4068.claim_17 Audit.A4068s17.claim_1
  constructor
  · intro H n a b j ha hb h1 hja hab
    have h := H n a b j hab h1 hja
    dsimp only at h
    rw [hF n a j, hG n b j] at h
    refine ⟨?_, ?_⟩
    · exact (hC _ _).mp h.2.2.1
    · have hEq := h.2.2.2
      have hle : (n - j).choose b ≤ n.choose b :=
        Nat.choose_le_choose b (by omega)
      omega
  · intro H n a b j hab h1 hja
    dsimp only
    by_cases hb : 0 < b
    · have ha : 0 < a := by omega
      obtain ⟨hcross, hcard⟩ := H n a b j ha hb h1 hja hab
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold Audit.A4068.uniformFam
        intro A hA
        exact (Finset.mem_filter.mp hA).1
      · unfold Audit.A4068.uniformFam
        intro B hB
        exact (Finset.mem_filter.mp hB).1
      · have hc : Audit.A4068.crossX (Audit.A4068s17.eqFamF n a j)
            (Audit.A4068s17.eqFamG n b j) := (hC _ _).mpr hcross
        rw [← hF n a j, ← hG n b j] at hc
        exact hc
      · have hcard' := hcard
        rw [← hF n a j, ← hG n b j] at hcard'
        have hle : (n - j).choose b ≤ n.choose b :=
          Nat.choose_le_choose b (by omega)
        omega
    · have hb0 : b = 0 := by omega
      subst hb0
      have hHit : Audit.A4068.hitX n 0 j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro B hB
        have hmem := Finset.mem_filter.mp hB
        have h1 := hmem.1
        rw [Audit.A4068.layer] at h1
        have hcard : B.card = 0 := (Finset.mem_powersetCard.mp h1).2
        have hB0 : B = ∅ := Finset.card_eq_zero.mp hcard
        rw [hB0] at hmem
        exact hmem.2 (by simp)
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold Audit.A4068.uniformFam
        intro A hA
        exact (Finset.mem_filter.mp hA).1
      · unfold Audit.A4068.uniformFam
        intro B hB
        exact (Finset.mem_filter.mp hB).1
      · intro A hA B hB hd
        rw [hHit] at hB
        simp at hB
      · have hcore : (Audit.A4068.coreX n a j).card = Nat.choose (n - j) (a - j) := by
          have hst : Audit.A4068.initialN j ⊆ Audit.A4068.initialN n := by
            intro x hx
            rw [Audit.A4068.initialN] at hx ⊢
            refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, ?_⟩
            have := (Finset.mem_Icc.mp hx).2
            omega
          have hcardn : (Audit.A4068.initialN n).card = n := by
            unfold Audit.A4068.initialN
            simp
          have hcardj : (Audit.A4068.initialN j).card = j := by
            unfold Audit.A4068.initialN
            simp
          have hc := Finset.card_filter_powersetCard_subset (s := Audit.A4068.initialN j)
            (t := Audit.A4068.initialN n) (n := a) hst (by rw [hcardj]; exact hja)
          rw [show Audit.A4068.coreX n a j =
              ((Audit.A4068.initialN n).powersetCard a).filter (Audit.A4068.initialN j ⊆ ·) from rfl]
          rw [hc, hcardn, hcardj]
        have hHitc : (Audit.A4068.hitX n 0 j).card = 0 := by rw [hHit]; simp
        rw [hcore, hHitc]
        have hc1 : (n - j).choose 0 = 1 := Nat.choose_zero_right _
        have hc2 : n.choose 0 = 1 := Nat.choose_zero_right _
        omega

end Sub.S4170

import Mathlib
import Audit.A3263
import Audit.A3263s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3263s3

theorem solution : Audit.A3263.claim_3 ↔ Audit.A3263s3.claim_1 := by
  have eD4rel : Audit.A3263.D4_rels = Audit.A3263s3.relD4 := by
    ext w
    simp only [Audit.A3263.D4_rels, Audit.A3263s3.relD4, Audit.A3263s3.genX, Audit.A3263s3.genY,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
  have eQrel : Audit.A3263.Q_rels = Audit.A3263s3.relQ := by
    ext w
    simp only [Audit.A3263.Q_rels, Audit.A3263s3.relQ, Audit.A3263s3.genX, Audit.A3263s3.genY,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
  have eMprel : ∀ p : ℕ, Audit.A3263.M_printed_rels p = Audit.A3263s3.relMp p := by
    intro p
    ext w
    simp only [Audit.A3263.M_printed_rels, Audit.A3263s3.relMp, Audit.A3263s3.genX,
      Audit.A3263s3.genY, Audit.A3263s3.genZ, Audit.A3263s3.commG,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
  have eM3rel : ∀ p : ℕ, Audit.A3263.M3_rels p = Audit.A3263s3.relM3p p := by
    intro p
    ext w
    simp only [Audit.A3263.M3_rels, Audit.A3263s3.relM3p, Audit.A3263s3.genX,
      Audit.A3263s3.genY, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
  have trD4 : ∀ {G : Type} [Group G],
      Nonempty (G ≃* Audit.A3263.D4_group) ↔ Nonempty (G ≃* Audit.A3263s3.D4) := by
    intro G _
    show Nonempty (G ≃* PresentedGroup Audit.A3263.D4_rels) ↔
      Nonempty (G ≃* PresentedGroup Audit.A3263s3.relD4)
    rw [eD4rel]
  have trQ : ∀ {G : Type} [Group G],
      Nonempty (G ≃* Audit.A3263.Q_group) ↔ Nonempty (G ≃* Audit.A3263s3.Q) := by
    intro G _
    show Nonempty (G ≃* PresentedGroup Audit.A3263.Q_rels) ↔
      Nonempty (G ≃* PresentedGroup Audit.A3263s3.relQ)
    rw [eQrel]
  have trMp : ∀ (p : ℕ) {G : Type} [Group G],
      Nonempty (G ≃* Audit.A3263.M_printed p) ↔ Nonempty (G ≃* Audit.A3263s3.Mp p) := by
    intro p G _
    show Nonempty (G ≃* PresentedGroup (Audit.A3263.M_printed_rels p)) ↔
      Nonempty (G ≃* PresentedGroup (Audit.A3263s3.relMp p))
    rw [eMprel p]
  have trM3 : ∀ (p : ℕ) {G : Type} [Group G],
      Nonempty (G ≃* Audit.A3263.M3_group p) ↔ Nonempty (G ≃* Audit.A3263s3.M3p p) := by
    intro p G _
    show Nonempty (G ≃* PresentedGroup (Audit.A3263.M3_rels p)) ↔
      Nonempty (G ≃* PresentedGroup (Audit.A3263s3.relM3p p))
    rw [eM3rel p]
  constructor
  · intro h p hp G _ hex hcard
    have hne : Nat.card G ≠ 0 := by
      rw [hcard]
      exact pow_ne_zero 3 hp.pos.ne'
    haveI : Finite G := Nat.finite_of_card_ne_zero hne
    haveI : Fintype G := Fintype.ofFinite G
    have hcard' : Fintype.card G = p ^ 3 := by
      rw [← Nat.card_eq_fintype_card]
      exact hcard
    have hnc : ¬ ∀ a b : G, a * b = b * a := by
      intro hall
      obtain ⟨a, b, hab⟩ := hex
      exact hab (hall a b)
    obtain ⟨h2, hne2⟩ := h p hp G hcard' hnc
    constructor
    · intro hp2
      rcases h2 hp2 with hh | hh
      · exact Or.inl (trD4.mp hh)
      · exact Or.inr (trQ.mp hh)
    · intro hp2
      rcases hne2 hp2 with hh | hh
      · exact Or.inl ((trMp p).mp hh)
      · exact Or.inr ((trM3 p).mp hh)
  · intro h p hp G _ _ hcard hnc
    have hex : ∃ a b : G, a * b ≠ b * a := by
      by_contra hcon
      apply hnc
      intro a b
      by_contra hneq
      exact hcon ⟨a, b, hneq⟩
    have hcard' : Nat.card G = p ^ 3 := by
      rw [Nat.card_eq_fintype_card]
      exact hcard
    obtain ⟨h2, hne2⟩ := h p hp G hex hcard'
    constructor
    · intro hp2
      rcases h2 hp2 with hh | hh
      · exact Or.inl (trD4.mpr hh)
      · exact Or.inr (trQ.mpr hh)
    · intro hp2
      rcases hne2 hp2 with hh | hh
      · exact Or.inl ((trMp p).mpr hh)
      · exact Or.inr ((trM3 p).mpr hh)

end Sub.S3263s3

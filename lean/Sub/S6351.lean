import Audit.A4171
import Audit.A4171s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6351

open scoped Classical

private lemma pairAt_iff {L : Type} [Lattice L] [BoundedOrder L] {a p q : L} :
    Audit.A4171.PairAt a p q ↔
      (a ≠ ⊥ ∧ a ≠ ⊤ ∧ (∀ x : L, Audit.A4171s15.incomp a x ↔ x = p ∨ x = q) ∧ p ≠ q) := by
  constructor
  · intro h
    refine ⟨h.inner.1, h.inner.2, fun x => ⟨h.only x, ?_⟩, h.ne⟩
    rintro (rfl | rfl)
    · exact h.left
    · exact h.right
  · rintro ⟨ha0, ha1, hI, hpq⟩
    exact ⟨⟨ha0, ha1⟩, hpq, (hI p).mpr (Or.inl rfl), (hI q).mpr (Or.inr rfl), fun x hx => (hI x).mp hx⟩

private lemma idNull_iff {L : Type} [Lattice L] [BoundedOrder L] {a : L} {V : L → L → L} :
    Audit.A4171.IdNull a V ↔ Audit.A4171s15.IsIdempotentNullnorm a V := by
  constructor
  · intro h
    refine ⟨⟨h.comm, h.assoc, ?_, h.bot, h.top⟩, h.idem⟩
    intro x₁ x₂ y₁ y₂ hx hy
    exact (h.mono x₁ x₂ y₁ hx).trans (h.other x₂ y₁ y₂ hy)
  · rintro ⟨⟨hcomm, hassoc, hmono, hbot, htop⟩, hidem⟩
    exact ⟨⟨hcomm, hassoc, fun x y z hxy => hmono x y z z hxy le_rfl, hbot, htop⟩, hidem⟩

private lemma printedSquare_eq_V6 {L : Type} [Lattice L] (a p q : L) :
    Audit.A4171.printedSquare a (p ⊓ q) = Audit.A4171s15.V6 a p q := by
  funext x y
  unfold Audit.A4171.printedSquare Audit.A4171.glue Audit.A4171.lo Audit.A4171.hi
    Audit.A4171.off Audit.A4171s15.V6 Audit.A4171s15.incomp
  by_cases hxa : x ≤ a <;> by_cases hya : y ≤ a <;> by_cases hax : a ≤ x <;> by_cases hay : a ≤ y
  all_goals
    simp only [hxa, hya, hax, hay, and_true, and_false,
      or_true, or_false, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false]
  · rw [inf_eq_left.mpr hxa, inf_eq_left.mpr hya]
  · rw [inf_eq_left.mpr hxa, inf_eq_left.mpr hya]
  · rw [inf_eq_left.mpr hxa, inf_eq_left.mpr hya]
  · rw [inf_eq_left.mpr hxa, inf_eq_left.mpr hya]
  · have hx : x = a := le_antisymm hxa hax
    subst hx
    rw [inf_idem, inf_eq_right.mpr hay, sup_idem, inf_eq_left.mpr hay]
  · rw [inf_eq_left.mpr hxa]
  · rw [inf_eq_left.mpr hxa, inf_eq_right.mpr hay, sup_eq_right.mpr hxa]
  · rw [inf_eq_left.mpr hxa]
  · have hy : y = a := le_antisymm hya hay
    subst hy
    rw [inf_idem, inf_eq_right.mpr hax, sup_idem]
  · rw [inf_eq_right.mpr hax, inf_eq_left.mpr hya, sup_eq_left.mpr hya]
  · rw [inf_eq_left.mpr hya, sup_comm]
  · rw [inf_eq_left.mpr hya, sup_comm]
  · rw [sup_eq_left.mpr hax, sup_eq_left.mpr hay]
  · rw [sup_eq_left.mpr hax]
  · rw [sup_eq_left.mpr hay, inf_comm]

theorem solution : Audit.A4171.claim_15 ↔ Audit.A4171s15.claim_1 := by
  constructor
  · intro h L _ _ a p q ha0 ha1 hI hpq hcomp
    have hpair : Audit.A4171.PairAt a p q := pairAt_iff.mpr ⟨ha0, ha1, hI, hpq⟩
    have hcl := h L a p q hpair hcomp
    rw [printedSquare_eq_V6 a p q, idNull_iff] at hcl
    exact hcl
  · intro h L _ _ a p q hpair hcomp
    obtain ⟨ha0, ha1, hI, hpq⟩ := pairAt_iff.mp hpair
    have hcl := h L a p q ha0 ha1 hI hpq hcomp
    rw [printedSquare_eq_V6 a p q, idNull_iff]
    exact hcl

end Sub.S6351

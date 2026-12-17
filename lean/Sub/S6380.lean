import Mathlib
import Audit.A4171
import Audit.A4171s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6380

lemma pairAt_iff {L : Type} [Lattice L] [BoundedOrder L] (a p q : L) :
    Audit.A4171.PairAt a p q ↔
      a ≠ ⊥ ∧ a ≠ ⊤ ∧ Audit.A4171s10.incompSet a = {p, q} ∧ p ≠ q := by
  constructor
  · intro h
    refine ⟨h.inner.1, h.inner.2, ?_, h.ne⟩
    ext x
    simp only [Audit.A4171s10.incompSet, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · exact h.only x
    · rintro (rfl | rfl)
      · exact h.left
      · exact h.right
  · rintro ⟨hb, ht, hset, hne⟩
    have hmem : ∀ x : L, Audit.A4171.off a x ↔ x = p ∨ x = q := by
      intro x
      have hx : x ∈ Audit.A4171s10.incompSet a ↔ x ∈ ({p, q} : Set L) := by rw [hset]
      simpa only [Audit.A4171s10.incompSet, Audit.A4171.off, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff] using hx
    exact ⟨⟨hb, ht⟩, hne, (hmem p).mpr (Or.inl rfl), (hmem q).mpr (Or.inr rfl),
      fun x hx => (hmem x).mp hx⟩

lemma idNull_iff_isIdempotentNullnorm {L : Type} [Lattice L] [BoundedOrder L]
    (V : L → L → L) (a : L) :
    Audit.A4171.IdNull a V ↔ Audit.A4171s10.isIdempotentNullnorm V a := by
  constructor
  · intro h
    refine ⟨⟨h.comm, h.assoc, h.mono, ?_, h.bot, h.top⟩, h.idem⟩
    intro x y₁ y₂ hy
    rw [h.comm x y₁, h.comm x y₂]
    exact h.mono y₁ y₂ x hy
  · rintro ⟨⟨hcomm, hassoc, hmono1, _, hbot, htop⟩, hidem⟩
    exact ⟨⟨hcomm, hassoc, hmono1, hbot, htop⟩, hidem⟩

lemma glue_eq_V3 {L : Type} [Lattice L] [BoundedOrder L] (a p : L) :
    Audit.A4171.glue a p = Audit.A4171s10.V3 a p := by
  funext x y
  unfold Audit.A4171.glue Audit.A4171.lo Audit.A4171.hi Audit.A4171s10.V3 Audit.A4171s10.incompSet
  by_cases hxa : x ≤ a <;> by_cases hax : a ≤ x <;> by_cases hya : y ≤ a <;> by_cases hay : a ≤ y
  · simp [hxa, hya]
  · simp [hxa, hya]
  · have hxe : x = a := le_antisymm hxa hax; subst hxe; simp [hya, hay]
  · have hxe : x = a := le_antisymm hxa hax; subst hxe; simp [hya, hay]
  · simp [hxa, hya]
  · simp [hxa, hya]
  · simp [hxa, hax, hya, hay]
  · simp [hxa, hax, hya, hay]
  · have hye : y = a := le_antisymm hya hay; subst hye; simp [hxa, hax]
  · simp [hxa, hax, hya, hay]
  · simp [hxa, hax, hya, hay]
  · simp [hxa, hax, hya, hay]
  · have hye : y = a := le_antisymm hya hay; subst hye; simp [hxa, hax]
  · simp [hxa, hax, hya, hay, sup_comm]
  · simp [hxa, hax, hya, hay, inf_comm]
  · simp [hxa, hax, hya, hay]

theorem solution : Audit.A4171.claim_10 ↔ Audit.A4171s10.claim_1 := by
  constructor
  · intro h L _ _ a p q hb ht hset hne hinf hsup
    have hpair : Audit.A4171.PairAt a p q := (pairAt_iff a p q).mpr ⟨hb, ht, hset, hne⟩
    have hpicks : Audit.A4171.Picks a q p := ⟨hsup, hinf⟩
    have hres := h L a p q hpair hpicks
    rw [glue_eq_V3, idNull_iff_isIdempotentNullnorm] at hres
    exact hres
  · intro h L _ _ a p q hpair hpicks
    obtain ⟨hb, ht, hset, hne⟩ := (pairAt_iff a p q).mp hpair
    have hres := h L a p q hb ht hset hne hpicks.2 hpicks.1
    rw [← glue_eq_V3, ← idNull_iff_isIdempotentNullnorm] at hres
    exact hres

end Sub.S6380

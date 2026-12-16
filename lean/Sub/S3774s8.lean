import Mathlib
import Audit.A3774
import Audit.A3774s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3774s8

private lemma cDDT_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c a b : F) :
    Audit.A3774.cDDT f c a b = Audit.A3774s8.cdDelta f c a b := by
  rw [Audit.A3774.cDDT, Audit.A3774s8.cdDelta, Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp

private lemma cOmega_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) (i : ℕ) :
    Audit.A3774.cOmega f c i = Audit.A3774s8.cOmega f c i := by
  rw [Audit.A3774.cOmega, Audit.A3774s8.cOmega, Set.ncard_eq_toFinset_card']
  congr 1
  ext b
  simp [cDDT_eq]

private lemma cDiffUniformity_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) :
    Audit.A3774.cDiffUniformity f c = Audit.A3774s8.cDiffUniformity f c := by
  rw [Audit.A3774.cDiffUniformity, Audit.A3774s8.cDiffUniformity]
  have hbdd : BddAbove {Audit.A3774s8.cdDelta f c a b | (a : F) (b : F) (_ : c ≠ 1 ∨ a ≠ 0)} := by
    refine ⟨Fintype.card F, ?_⟩
    rintro m ⟨a, b, _, rfl⟩
    rw [← cDDT_eq, Audit.A3774.cDDT]
    exact (Finset.univ.filter _).card_le_univ
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [cDDT_eq]
    exact le_csSup hbdd ⟨p.1, p.2, hp, rfl⟩
  · apply csSup_le'
    rintro m ⟨a, b, hab, rfl⟩
    rw [← cDDT_eq]
    exact Finset.le_sup (f := fun p : F × F => Audit.A3774.cDDT f c p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩)

theorem solution : Audit.A3774.claim_8 ↔ Audit.A3774s8.claim_1 := by
  constructor
  · intro h p n hp hn K _ _ hcard c hc hp4 a b hpab hb hab hpn
    classical
    have hc' : c ^ 2 = -1 := by
      rw [sq]
      exact eq_neg_of_add_eq_zero_left hc
    have hab' : a + b ≡ 1 [ZMOD 4] := by
      change (a + b) % 4 = 1 % 4
      simpa using hab
    have res := h p n hp hn (Or.inl hp4) K hcard c hc' hp4 a b hpab hb hab' hpn
    simp only [cOmega_eq, cDiffUniformity_eq] at res
    exact res
  · intro h p n hp hn _ F _ _ _ hcard c hc hp4 a b hpab hb hab hpn
    have hc' : c * c + 1 = 0 := by
      rw [← sq, hc]
      ring
    have hab' : (a + b) % 4 = 1 := by
      have hmod : (a + b) % 4 = 1 % 4 := hab
      simpa using hmod
    have res := h p n hp hn F hcard c hc' hp4 a b hpab hb hab' hpn
    simp only [← cOmega_eq, ← cDiffUniformity_eq] at res
    exact res

end Sub.S3774s8

import Mathlib.Algebra.BigOperators.Finprod
import Audit.A4832
import Audit.A4832s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4858

theorem sameMass (G : Type) [Group G] [Fintype G] :
    Audit.A4832.mass G = Audit.A4832s15.m G := by
  simp only [Audit.A4832.mass, Audit.A4832s15.m, finsum_eq_sum_of_fintype, one_div]

theorem solution : Audit.A4832.claim_15 ↔ Audit.A4832s15.claim_1 := by
  constructor
  · intro h G gg fg n nz t l p nc card decomp cop prime dvd largest
    have res := h G n t l p (Nat.card_eq_fintype_card.trans card) nc decomp cop
      ⟨prime,dvd,largest⟩
    simp only [Audit.A4832.Cn, sameMass] at res
    exact res
  · intro h G gg fg n t l p card nc decomp cop hp
    letI := Fintype.ofFinite G
    have hc : Fintype.card G = n := Nat.card_eq_fintype_card.symm.trans card
    letI : NeZero n := ⟨hc ▸ Fintype.card_ne_zero⟩
    simp only [Audit.A4832.Cn, sameMass]
    exact h G n t l p nc hc decomp cop hp.1 hp.2.1 hp.2.2

end Sub.S4858

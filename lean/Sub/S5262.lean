import Mathlib
import Audit.A4832
import Audit.A4832s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5262

private lemma mass_eq_invOrderSum (G : Type) [Group G] [Fintype G] :
    Audit.A4832.mass G = Audit.A4832s21.invOrderSum G := by
  unfold Audit.A4832.mass Audit.A4832s21.invOrderSum
  rw [finsum_eq_sum_of_fintype]
  congr 1
  ext x
  rw [one_div]

theorem solution : Audit.A4832.claim_21 ↔ Audit.A4832s21.claim_1 := by
  constructor
  · intro h t l hl
    haveI : NeZero (2 ^ t * l) := ⟨by
      rcases hl with ⟨k, rfl⟩
      positivity⟩
    obtain ⟨G, hG, hFin, hcard, hnc, hmass⟩ := h (2 ^ t * l) t l hl rfl
    letI : CommGroup G := hG
    letI : Finite G := hFin
    let hFT : Fintype G := Fintype.ofFinite G
    letI : Fintype G := hFT
    refine ⟨G, hG, hFT, hnc, ?_, ?_⟩
    · rw [← Nat.card_eq_fintype_card]
      exact hcard
    · rw [← mass_eq_invOrderSum G, ← mass_eq_invOrderSum (Multiplicative (ZMod (2 ^ t * l)))]
      exact hmass
  · intro h n t l hl hn
    subst hn
    haveI : NeZero (2 ^ t * l) := ⟨by
      rcases hl with ⟨k, rfl⟩
      positivity⟩
    obtain ⟨G, hG, hFT, hnc, hcard, hmass⟩ := h t l hl
    letI : CommGroup G := hG
    letI : Fintype G := hFT
    refine ⟨G, hG, inferInstance, ?_, hnc, ?_⟩
    · rw [Nat.card_eq_fintype_card]
      exact hcard
    · rw [mass_eq_invOrderSum G, mass_eq_invOrderSum (Multiplicative (ZMod (2 ^ t * l)))]
      exact hmass

end Sub.S5262

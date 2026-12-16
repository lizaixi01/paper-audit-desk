import Mathlib
import Audit.A3995
import Audit.A3995s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5271

private lemma mass_eq_invOrderSum (G : Type) [Group G] [Fintype G] :
    Audit.A3995.mass G = Audit.A3995s5.invOrderSum G := by
  unfold Audit.A3995.mass Audit.A3995s5.invOrderSum
  rw [finsum_eq_sum_of_fintype]
  congr 1
  ext x
  rw [one_div]

theorem solution : Audit.A3995.claim_5 ↔ Audit.A3995s5.claim_1 := by
  constructor
  · intro h t l hl
    haveI : NeZero (2 ^ t * l) := ⟨by
      rcases hl with ⟨k, rfl⟩
      positivity⟩
    obtain ⟨G, hG, hFin, hcard, hmass⟩ := h (2 ^ t * l) t l hl rfl
    letI : Group G := hG
    letI : Finite G := hFin
    let hFT : Fintype G := Fintype.ofFinite G
    letI : Fintype G := hFT
    refine ⟨G, hG, hFT, ?_, ?_⟩
    · rw [← Nat.card_eq_fintype_card]
      exact hcard
    · rw [← mass_eq_invOrderSum G, ← mass_eq_invOrderSum (Multiplicative (ZMod (2 ^ t * l)))]
      exact hmass
  · intro h n t l hl hn
    subst hn
    haveI : NeZero (2 ^ t * l) := ⟨by
      rcases hl with ⟨k, rfl⟩
      positivity⟩
    obtain ⟨G, hG, hFT, hcard, hmass⟩ := h t l hl
    letI : Group G := hG
    letI : Fintype G := hFT
    refine ⟨G, hG, inferInstance, ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card]
      exact hcard
    · rw [mass_eq_invOrderSum G, mass_eq_invOrderSum (Multiplicative (ZMod (2 ^ t * l)))]
      exact hmass

end Sub.S5271

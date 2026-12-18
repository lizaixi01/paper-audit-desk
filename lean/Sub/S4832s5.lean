import Audit.A4832
import Audit.A4832s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4832s5

theorem mass_agree (G : Type) [Group G] :
    Audit.A4832.mass G = Audit.A4832s5.sumInvOrder G := by
  unfold Audit.A4832.mass Audit.A4832s5.sumInvOrder
  congr 1
  funext a
  rw [one_div]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4832.claim_5 ↔ Audit.A4832s5.claim_1 := by
  unfold Audit.A4832.claim_5 Audit.A4832s5.claim_1
  constructor
  · intro h t l hl
    obtain ⟨G,hg,hf,hcard,hm⟩ := h (2^t*l) t l hl rfl
    letI : Group G := hg
    letI : Finite G := hf
    letI : Fintype G := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at hcard
    rw [mass_agree, mass_agree] at hm
    exact ⟨G,inferInstance,inferInstance,hcard,hm⟩
  · intro h n t l hl hn
    subst n
    obtain ⟨G,hg,hf,hcard,hm⟩ := h t l hl
    letI : Group G := hg
    letI : Fintype G := hf
    refine ⟨G,inferInstance,inferInstance,?_,?_⟩
    · rw [Nat.card_eq_fintype_card]
      exact hcard
    · rw [mass_agree,mass_agree]
      exact hm

end Sub.S4832s5

import Audit.A5169
import Audit.A5169s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5169s7

theorem two_iff {L : Type} [Lattice L] [BoundedOrder L] (U : L → L → L) (b a c : L) :
    Audit.A5169.twoAt U b a c ↔ Audit.A5169s7.twoUninorm U b a c := by
  unfold Audit.A5169.twoAt Audit.A5169s7.twoUninorm
  constructor
  · rintro ⟨h, hb, ha, hl, hr⟩
    exact ⟨hb, ha, h, hl, hr⟩
  · rintro ⟨hb, ha, h, hl, hr⟩
    exact ⟨h, hb, ha, hl, hr⟩

theorem un_iff {L : Type} [Lattice L] [BoundedOrder L] (U : L → L → L) :
    (∃ a e, Audit.A5169.nullUniAt U a e) ↔ Audit.A5169s7.nullUninorm U := by
  unfold Audit.A5169.nullUniAt Audit.A5169s7.nullUninorm
  constructor
  · rintro ⟨a,e,h,hae,hl,hr⟩
    refine ⟨h,a,e,hae,?_,?_⟩
    · intro x hx
      rw [h.1]
      exact hl x hx
    · intro x hx
      rw [h.1]
      exact hr x hx
  · rintro ⟨h,a,e,hae,hl,hr⟩
    refine ⟨a,e,h,hae,?_,?_⟩
    · intro x hx
      rw [h.1]
      exact hl x hx
    · intro x hx
      rw [h.1]
      exact hr x hx

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5169.claim_7 ↔ Audit.A5169s7.claim_1 := by
  unfold Audit.A5169.claim_7 Audit.A5169s7.claim_1
  constructor
  · intro h L _ _ U a c htwo
    exact (un_iff U).mp (h L U a c ((two_iff U ⊥ a c).mpr htwo))
  · intro h L _ _ U a c htwo
    exact (un_iff U).mpr (h L U a c ((two_iff U ⊥ a c).mp htwo))

end Sub.S5169s7

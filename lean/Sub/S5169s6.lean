import Audit.A5169
import Audit.A5169s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5169s6

theorem two_iff {L : Type} [Lattice L] [BoundedOrder L] (U : L → L → L) (b a c : L) :
    Audit.A5169.twoAt U b a c ↔ Audit.A5169s6.twoUninorm U b a c := by
  unfold Audit.A5169.twoAt Audit.A5169s6.twoUninorm
  constructor
  · rintro ⟨h, hb, ha, hl, hr⟩
    exact ⟨hb, ha, h, hl, hr⟩
  · rintro ⟨hb, ha, h, hl, hr⟩
    exact ⟨h, hb, ha, hl, hr⟩

theorem un_iff {L : Type} [Lattice L] [BoundedOrder L] (U : L → L → L) :
    (∃ e a, Audit.A5169.uniNullAt U e a) ↔ Audit.A5169s6.uniNullnorm U := by
  unfold Audit.A5169.uniNullAt Audit.A5169s6.uniNullnorm
  constructor
  · rintro ⟨e,a,h,hea,hl,hr⟩
    exact ⟨h,e,a,hea,hl,hr⟩
  · rintro ⟨h,e,a,hea,hl,hr⟩
    exact ⟨e,a,h,hea,hl,hr⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5169.claim_6 ↔ Audit.A5169s6.claim_1 := by
  unfold Audit.A5169.claim_6 Audit.A5169s6.claim_1
  constructor
  · intro h L _ _ U b a htwo
    exact (un_iff U).mp (h L U b a ((two_iff U b a ⊤).mpr htwo))
  · intro h L _ _ U b a htwo
    exact (un_iff U).mpr (h L U b a ((two_iff U b a ⊤).mp htwo))

end Sub.S5169s6

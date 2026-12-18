import Audit.A5183
import Audit.A5183s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5183s21

set_option maxHeartbeats 100000 in
theorem two_iff (U : Audit.A5183.Bin) (e a f : Audit.A5183.Pt) :
    Audit.A5183.Two U e a f ↔ Audit.A5183s21.twoUninorm U e a f := by
  unfold Audit.A5183s21.twoUninorm
  constructor
  · intro h
    refine ⟨h.ea,h.af,h.comm,h.assoc,h.inc,?_,h.lower,h.upper⟩
    intro y x z hxz
    change U x y ≤ U z y
    rw [h.comm x y, h.comm z y]
    exact h.inc y hxz
  · intro ⟨hea,haf,hc,ha,hi,_,hl,hu⟩
    exact {
      ea := hea
      af := haf
      comm := hc
      assoc := ha
      inc := hi
      lower := hl
      upper := hu }

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5183.claim_21 ↔ Audit.A5183s21.claim_1 := by
  unfold Audit.A5183.claim_21 Audit.A5183s21.claim_1 Audit.A5183.isNullUni Audit.A5183.lowerChain
  constructor
  · intro h U V a f b g t hu hv
    obtain ⟨_,_,he⟩ := h U V a f b g t ((two_iff U ⊥ a f).mpr hu) ((two_iff V ⊥ b g).mpr hv)
    exact ⟨hu,hv,he⟩
  · intro h U V a f b g t hu hv
    obtain ⟨_,_,he⟩ := h U V a f b g t ((two_iff U ⊥ a f).mp hu) ((two_iff V ⊥ b g).mp hv)
    exact ⟨hu,hv,he⟩

end Sub.S5183s21

import Audit.A5183
import Audit.A5183s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5183s20

set_option maxHeartbeats 100000 in
theorem two_iff (U : Audit.A5183.Bin) (e a f : Audit.A5183.Pt) :
    Audit.A5183.Two U e a f ↔ Audit.A5183s20.twoUninorm U e a f := by
  unfold Audit.A5183s20.twoUninorm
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
theorem solution : Audit.A5183.claim_20 ↔ Audit.A5183s20.claim_1 := by
  unfold Audit.A5183.claim_20 Audit.A5183s20.claim_1 Audit.A5183.isUniNull Audit.A5183.upperChain
  constructor
  · intro h U V e a d b t hu hv
    obtain ⟨_,_,he⟩ := h U V e a d b t ((two_iff U e a ⊤).mpr hu) ((two_iff V d b ⊤).mpr hv)
    exact ⟨hu,hv,he⟩
  · intro h U V e a d b t hu hv
    obtain ⟨_,_,he⟩ := h U V e a d b t ((two_iff U e a ⊤).mp hu) ((two_iff V d b ⊤).mp hv)
    exact ⟨hu,hv,he⟩

end Sub.S5183s20

import Audit.A5183
import Audit.A5183s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5183s25

set_option maxHeartbeats 100000 in
theorem two_iff (U : Audit.A5183.Pt → Audit.A5183.Pt → Audit.A5183.Pt) (e a f : Audit.A5183.Pt) :
    Audit.A5183.Two U e a f ↔ Audit.A5183s25.twoUninorm U e a f := by
  unfold Audit.A5183s25.twoUninorm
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
theorem example_eq (e a f : Audit.A5183.Pt) :
    Audit.A5183.printed e a f = Audit.A5183s25.exampleOperation e a f := rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5183.claim_25 ↔ Audit.A5183s25.claim_1 := by
  unfold Audit.A5183.claim_25 Audit.A5183s25.claim_1
  constructor
  · intro h e a f hea haf
    have h1 := (h e a f e a f hea haf hea haf).1
    rw [example_eq] at h1
    exact (two_iff _ e a f).mp h1
  · intro h e a f d b g hea haf hdb hbg
    rw [example_eq e a f, example_eq d b g]
    exact ⟨(two_iff _ e a f).mpr (h e a f hea haf),
      (two_iff _ d b g).mpr (h d b g hdb hbg)⟩

end Sub.S5183s25

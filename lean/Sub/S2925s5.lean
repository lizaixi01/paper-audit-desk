import Mathlib
import Audit.A2925
import Audit.A2925s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2925s5

open Audit.A2925
open Audit.A2925s5



theorem solution : Audit.A2925.claim_5 ↔ Audit.A2925s5.claim_1 := by
  let e : Bool ≃ Fin 2 := Fintype.equivOfCardEq (by decide)
  constructor
  · rintro h n hn a ha x ⟨lo,hi⟩ C
    obtain ⟨p,q,r,hpq,hqr,hpr,cp,cq⟩ := h n hn (e.symm ∘ C) a x ha lo hi
    have u : C p = C q := e.symm.injective cp
    have v : C q = C r := e.symm.injective cq
    exact ⟨C q,p,q,r,u,rfl,v.symm,hpq,hqr,(dist_comm r p).trans hpr⟩
  · intro h n hn C a x ha lo hi
    obtain ⟨b,p,q,r,cp,cq,cr,hpq,hqr,hrp⟩ := h n hn a ha x ⟨lo,hi⟩ (e ∘ C)
    exact ⟨p,q,r,hpq,hqr,(dist_comm p r).trans hrp,
      e.injective (cp.trans cq.symm),e.injective (cq.trans cr.symm)⟩

end Sub.S2925s5

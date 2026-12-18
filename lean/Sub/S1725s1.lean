import Mathlib
import Audit.A1725
import Audit.A1725s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1725s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1725.claim_1 ↔ Audit.A1725s1.claim_1 := by
  unfold Audit.A1725.claim_1 Audit.A1725s1.claim_1 Audit.A1725.packingRadicand
  constructor
  · intro h p q hbound
    obtain ⟨f,hf,hm⟩ := h p q hbound
    refine ⟨f, ?_, hm⟩
    intro x hx hxp
    obtain ⟨y,hy,hs,he⟩ := hf x hx hxp
    have he' : f x - (x-1)/2 = y := by
      rw [he, add_sub_cancel_left]
    rw [he']
    exact ⟨hy,hs⟩
  · intro h p q hbound
    obtain ⟨f,hf,hm⟩ := h p q hbound
    refine ⟨f, ?_, hm⟩
    intro x hx hxp
    obtain ⟨hy,hs⟩ := hf x hx hxp
    refine ⟨f x-(x-1)/2,hy,hs,?_⟩
    rw [add_comm, sub_add_cancel]

end Sub.S1725s1

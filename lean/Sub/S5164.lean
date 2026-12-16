import Audit.A4405
import Audit.A4405s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5164

open Audit.A4405 Audit.A4405s2

theorem inv_matching {n : ℕ} (s : Finset (CubeV n)) (p : s → s) :
    IsPerfectMatchingOn n s p ↔ perfect s p := by
  refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,?_,h.2⟩⟩
  intro v hv
  have u := h.2 v
  rw [hv] at u
  simp [adjacent] at u

theorem solution : Audit.A4405.claim_2 ↔ Audit.A4405s2.claim_1 := by
  have h (n : ℕ) (s : Finset (CubeV n)) :
      HasUniquePerfectMatching n s ↔ ∃! f : s → s, perfect s f := by
    unfold HasUniquePerfectMatching
    simp only [inv_matching]
  unfold Audit.A4405.claim_2 Audit.A4405s2.claim_1
  simp only [h]

end Sub.S5164

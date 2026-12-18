import Mathlib
import Audit.A4299
import Audit.A4299s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4299s29

open Finset Matrix SimpleGraph

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4299.claim_29 ↔ Audit.A4299s29.claim_1 := by
  unfold Audit.A4299.claim_29 Audit.A4299s29.claim_1 Audit.A4299.exceptional
    Audit.A4299.cHigh Audit.A4299.vertexQuot Audit.A4299.blockAvg Audit.A4299s29.quotientAt
    Audit.A4299.deltaBound Audit.A4299.meanD Audit.A4299.mu Audit.A4299s29.topEigenvalue
  constructor
  · intro first V _ _ _ G _ hn u k hdegree hrest
    obtain ⟨hμ,hc,hlt,hbound⟩ := first V G hn u k ⟨hdegree,hrest⟩
    exact ⟨hc,hμ,lt_sub_iff_add_lt.mp hbound,hlt⟩
  · intro second V _ _ _ G _ hn u k ⟨hdegree,hrest⟩
    obtain ⟨hc,hμ,hbound,hlt⟩ := second V G hn u k hdegree hrest
    exact ⟨hμ,hc,hlt,lt_sub_iff_add_lt.mpr hbound⟩

end Sub.S4299s29

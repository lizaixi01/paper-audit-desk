import Mathlib
import Audit.A3649
import Audit.A3649s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3649s29

open Finset Matrix SimpleGraph

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3649.claim_29 ↔ Audit.A3649s29.claim_1 := by
  unfold Audit.A3649.claim_29 Audit.A3649s29.claim_1 Audit.A3649.exceptional
    Audit.A3649.cHigh Audit.A3649.vertexQuot Audit.A3649.blockAvg Audit.A3649s29.quotientAt
    Audit.A3649.deltaBound Audit.A3649.meanD Audit.A3649.mu Audit.A3649s29.topEigenvalue
  constructor
  · intro first V _ _ _ G _ hn u k hdegree hrest
    obtain ⟨hμ,hc,hlt,hbound⟩ := first V G hn u k ⟨hdegree,hrest⟩
    exact ⟨hc,hμ,lt_sub_iff_add_lt.mp hbound,hlt⟩
  · intro second V _ _ _ G _ hn u k ⟨hdegree,hrest⟩
    obtain ⟨hc,hμ,hbound,hlt⟩ := second V G hn u k hdegree hrest
    exact ⟨hμ,hc,hlt,lt_sub_iff_add_lt.mpr hbound⟩

end Sub.S3649s29

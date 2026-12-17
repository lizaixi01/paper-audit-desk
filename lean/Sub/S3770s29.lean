import Mathlib
import Audit.A3770
import Audit.A3770s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s29

open Finset Matrix SimpleGraph

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3770.claim_29 ↔ Audit.A3770s29.claim_1 := by
  unfold Audit.A3770.claim_29 Audit.A3770s29.claim_1 Audit.A3770.exceptional
    Audit.A3770.cHigh Audit.A3770.vertexQuot Audit.A3770.blockAvg Audit.A3770s29.quotientAt
    Audit.A3770.deltaBound Audit.A3770.meanD Audit.A3770.mu Audit.A3770s29.topEigenvalue
  constructor
  · intro first V _ _ _ G _ hn u k hdegree hrest
    obtain ⟨hμ,hc,hlt,hbound⟩ := first V G hn u k ⟨hdegree,hrest⟩
    exact ⟨hc,hμ,lt_sub_iff_add_lt.mp hbound,hlt⟩
  · intro second V _ _ _ G _ hn u k ⟨hdegree,hrest⟩
    obtain ⟨hc,hμ,hbound,hlt⟩ := second V G hn u k hdegree hrest
    exact ⟨hμ,hc,hlt,lt_sub_iff_add_lt.mpr hbound⟩

end Sub.S3770s29

import Mathlib
import Audit.A3835
import Audit.A3835s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3835s30

open Finset Matrix SimpleGraph

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3835.claim_30 ↔ Audit.A3835s30.claim_1 := by
  unfold Audit.A3835.claim_30 Audit.A3835s30.claim_1 Audit.A3835.exceptional
    Audit.A3835.cLow
    Audit.A3835.deltaBound Audit.A3835.meanD Audit.A3835.mu Audit.A3835s30.topEigenvalue
  constructor
  · intro first V _ _ _ G _ hn k hk ⟨u,hdegree,hrest⟩
    obtain ⟨hmax,hm,heq⟩ := first V G hn u k hk ⟨hdegree,hrest⟩
    exact ⟨(sub_eq_iff_eq_add.mp hm.symm),lt_sub_iff_add_lt.symm.trans heq,hmax⟩
  · intro second V _ _ _ G _ hn u k hk ⟨hdegree,hrest⟩
    obtain ⟨hm,heq,hmax⟩ := second V G hn k hk ⟨u,hdegree,hrest⟩
    exact ⟨hmax,(sub_eq_iff_eq_add.mpr hm).symm,lt_sub_iff_add_lt.trans heq⟩

end Sub.S3835s30

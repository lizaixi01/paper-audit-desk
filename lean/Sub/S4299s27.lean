import Mathlib
import Audit.A4299
import Audit.A4299s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4299s27

open Finset Matrix SimpleGraph

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4299.claim_27 ↔ Audit.A4299s27.claim_1 := by
  unfold Audit.A4299.claim_27 Audit.A4299s27.claim_1 Audit.A4299.exceptional
    Audit.A4299.cHigh
    Audit.A4299.deltaBound Audit.A4299.meanD Audit.A4299.mu Audit.A4299s27.topEigenvalue
  constructor
  · intro first V _ _ _ G _ hn k ⟨u,hdegree,hrest⟩
    obtain ⟨hmin,hmax,hm,hc,heq⟩ := first V G hn u k ⟨hdegree,hrest⟩
    exact ⟨hm,hc,lt_sub_iff_add_lt.symm.trans heq,hmin,hmax⟩
  · intro second V _ _ _ G _ hn u k ⟨hdegree,hrest⟩
    obtain ⟨hm,hc,heq,hmin,hmax⟩ := second V G hn k ⟨u,hdegree,hrest⟩
    exact ⟨hmin,hmax,hm,hc,lt_sub_iff_add_lt.trans heq⟩

end Sub.S4299s27

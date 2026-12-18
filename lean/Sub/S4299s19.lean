import Mathlib
import Audit.A4299
import Audit.A4299s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4299s19

open Finset Matrix SimpleGraph

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4299.claim_19 ↔ Audit.A4299s19.claim_1 := by
  unfold Audit.A4299.claim_19 Audit.A4299s19.claim_1 Audit.A4299.strongBound Audit.A4299.meanD
    Audit.A4299.profile Audit.A4299.mu
  dsimp only
  constructor
  · intro first V _ _ _ G _ hn hlarge hsmall
    have hbound := lt_sub_iff_add_lt.mp (first V G hn ⟨hlarge,hsmall⟩)
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset V).Nonempty)
      (G.isHermitian_adjMatrix ℝ).eigenvalues
    exact ⟨j,hbound.trans_eq hj⟩
  · intro second V _ _ _ G _ hn ⟨hlarge,hsmall⟩
    obtain ⟨j,hj⟩ := second V G hn hlarge hsmall
    exact lt_sub_iff_add_lt.mpr (hj.trans_le
      (Finset.le_sup' (G.isHermitian_adjMatrix ℝ).eigenvalues (Finset.mem_univ j)))

end Sub.S4299s19

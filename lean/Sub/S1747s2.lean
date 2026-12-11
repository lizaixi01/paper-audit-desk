import Mathlib
import Audit.A1747
import Audit.A1747s2

set_option autoImplicit false

namespace Sub.S1747s2

theorem solution : Audit.A1747.claim_2 ↔ Audit.A1747s2.claim_1 := by
  constructor
  · intro h
    have h1 := h 1 (by norm_num)
    have htv : Audit.A1747.totalDistance 1 false = 46 := by
      first
        | rfl
        | decide
        | norm_num [Audit.A1747.totalDistance, Audit.A1747.octagonDistance, Audit.A1747.octagonVertices, Audit.A1747.reachOctagon, Audit.A1747.octagonAdj]
    rw [htv] at h1
    norm_num at h1
  · intro h
    have h1 := h 1 (by norm_num)
    have hg := h1.2.2.2.1
    have hempty : Finset.Icc (1 : ℕ) 0 = ∅ := by
      ext x <;> simp <;> omega
    have hgv : Audit.A1747s2.g2 1 = 10 := by
      first
        | norm_num [Audit.A1747s2.g2, hempty, Finset.sum_Icc_succ_top]
        | decide
    rw [hgv] at hg
    norm_num at hg

end Sub.S1747s2

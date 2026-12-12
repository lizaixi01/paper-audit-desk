import Mathlib
import Audit.A2535
import Audit.A2535s16

set_option autoImplicit false

namespace Sub.S2535s16

theorem solution : Audit.A2535.claim_16 ↔ Audit.A2535s16.claim_1 := by
  constructor
  · intro _
    intro Var inst n m x a b formula h1 h2 assign hcoh hsat
    obtain ⟨l1, hl1, ha1⟩ := hsat _ h1
    obtain ⟨l2, hl2, ha2⟩ := hsat _ h2
    rcases Finset.mem_insert.mp hl1 with e1 | e1
    · rw [e1] at ha1
      rcases Finset.mem_insert.mp hl2 with e2 | e2
      · rw [e2] at ha2
        have hc := hcoh x
        rw [ha1, ha2] at hc
        simp at hc
      · exact ⟨l2, Finset.mem_union_right _ e2, ha2⟩
    · exact ⟨l1, Finset.mem_union_left _ e1, ha1⟩
  · intro _
    exact Audit.A2535.prove_claim_16

end Sub.S2535s16

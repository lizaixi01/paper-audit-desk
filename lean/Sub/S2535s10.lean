import Mathlib
import Audit.A2535
import Audit.A2535s10

set_option autoImplicit false

namespace Sub.S2535s10

theorem solution : Audit.A2535.claim_10 ↔ Audit.A2535s10.claim_1 := by
  constructor
  · intro _
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro l hl
      simp only [Audit.A2535s10.cubeFile, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at hl
      rcases hl with h | h | h | h | h | h | h
      · exact ⟨[5, -3], by simp [h]⟩
      · exact ⟨[5, 3, 7], by simp [h]⟩
      · exact ⟨[5, 3, -7], by simp [h]⟩
      · exact ⟨[-5, 2], by simp [h]⟩
      · exact ⟨[-5, -2, 3, -6], by simp [h]⟩
      · exact ⟨[-5, -2, 3, 6], by simp [h]⟩
      · exact ⟨[-5, -2, -3], by simp [h]⟩
    · intro v
      cases h5 : v 5 <;> cases h3 : v 3 <;> cases h2 : v 2 <;>
        cases h7 : v 7 <;> cases h6 : v 6 <;> simp_all
  · intro _
    exact Audit.A2535.prove_claim_10

end Sub.S2535s10

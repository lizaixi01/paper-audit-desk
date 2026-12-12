import Mathlib
import Audit.A2541
import Audit.A2541s16

set_option autoImplicit false

namespace Sub.S2541s16

theorem solution : Audit.A2541.claim_16 ↔ Audit.A2541s16.claim_1 := by
  have key : Audit.A2541s16.claim_1 := by
    unfold Audit.A2541s16.claim_1
    intro V inst x n m a b F ha hb
    unfold Audit.A2541s16.logicallyImplies
    intro assign hass
    have hA := hass _ ha
    have hB := hass _ hb
    unfold Audit.A2541s16.satisfiesClause at hA
    unfold Audit.A2541s16.satisfiesClause at hB
    unfold Audit.A2541s16.satisfiesFormula
    intro C hC
    have hCeq := List.mem_singleton.mp hC
    rw [hCeq]
    unfold Audit.A2541s16.satisfiesClause
    cases hx : assign x with
    | none =>
      obtain ⟨l, hl, he⟩ := hA
      rcases Finset.mem_insert.mp hl with rfl | hl
      · simp [Audit.A2541s16.evalLit, hx] at he
      · refine ⟨l, Finset.mem_union.mpr (Or.inl hl), he⟩
    | some v =>
      cases v with
      | false =>
        obtain ⟨l, hl, he⟩ := hA
        rcases Finset.mem_insert.mp hl with rfl | hl
        · simp [Audit.A2541s16.evalLit, hx] at he
        · refine ⟨l, Finset.mem_union.mpr (Or.inl hl), he⟩
      | true =>
        obtain ⟨l, hl, he⟩ := hB
        rcases Finset.mem_insert.mp hl with rfl | hl
        · simp [Audit.A2541s16.evalLit, hx] at he
        · refine ⟨l, Finset.mem_union.mpr (Or.inr hl), he⟩
  exact ⟨fun _ => key, fun _ => Audit.A2541.prove_claim_16⟩

end Sub.S2541s16

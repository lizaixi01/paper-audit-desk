import Mathlib
import Audit.A2535
import Audit.A2535s15

set_option autoImplicit false

namespace Sub.S2535s15

open Audit.A2535s15

theorem solution : Audit.A2535.claim_15 ↔ Audit.A2535s15.claim_1 := by
  constructor
  · intro _
    unfold Audit.A2535s15.claim_1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a v
      simp [evalLit]
    · intro a C
      exact Iff.rfl
    · intro a F
      exact Iff.rfl
    · intro F hF
      unfold Unsatisfiable Satisfiable
      rintro ⟨a, ha⟩
      unfold SatisfiesFormula at ha
      have hc := ha ∅ hF
      unfold SatisfiesClause at hc
      obtain ⟨l, hl, _⟩ := hc
      simp at hl
    · intro F F'
      exact Iff.rfl
    · intro F F'
      exact Iff.rfl
    · intro F F'
      exact Iff.rfl
    · intro F F'
      exact Iff.rfl
    · intro F F'
      unfold SatEquiv SatPreserving UnsatPreserving Unsatisfiable
      by_cases hp : Satisfiable F <;> by_cases hq : Satisfiable F' <;> simp [hp, hq]
    · intro F F' h
      unfold SatPreserving Unsatisfiable
      unfold LogicallyImplies at h
      by_cases hp : Satisfiable F
      · refine Or.inr ⟨hp, ?_⟩
        have hp2 := hp
        unfold Satisfiable at hp2
        obtain ⟨a, ha⟩ := hp2
        show ∃ b, SatisfiesFormula b F'
        exact ⟨a, h a ha⟩
      · exact Or.inl hp
    · intro F F'
      unfold SatPreserving UnsatPreserving Unsatisfiable
      by_cases hp : Satisfiable F <;> by_cases hq : Satisfiable F' <;> simp [hp, hq]
    · intro F F' hAdd
      unfold ClauseAddition at hAdd
      obtain ⟨G, H, C, rfl, rfl⟩ := hAdd
      unfold UnsatPreserving Unsatisfiable
      by_cases hp : Satisfiable (G ++ H)
      · exact Or.inl hp
      · refine Or.inr ⟨hp, ?_⟩
        unfold Satisfiable
        rintro ⟨a, ha⟩
        apply hp
        show ∃ b, SatisfiesFormula b (G ++ H)
        refine ⟨a, ?_⟩
        show ∀ D ∈ G ++ H, SatisfiesClause a D
        intro D hD
        unfold SatisfiesFormula at ha
        apply ha
        rcases List.mem_append.mp hD with h | h
        · exact List.mem_append.mpr (Or.inl h)
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem C h))
    · intro F F' hAdd
      unfold ClauseElimination at hAdd
      obtain ⟨G, H, C, rfl, rfl⟩ := hAdd
      unfold SatPreserving Unsatisfiable
      by_cases hp : Satisfiable (G ++ C :: H)
      · refine Or.inr ⟨hp, ?_⟩
        have hp2 := hp
        unfold Satisfiable at hp2
        obtain ⟨a, ha⟩ := hp2
        show ∃ b, SatisfiesFormula b (G ++ H)
        refine ⟨a, ?_⟩
        show ∀ D ∈ G ++ H, SatisfiesClause a D
        intro D hD
        unfold SatisfiesFormula at ha
        apply ha
        rcases List.mem_append.mp hD with h | h
        · exact List.mem_append.mpr (Or.inl h)
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem C h))
      · exact Or.inl hp
  · intro _
    exact Audit.A2535.prove_claim_15

end Sub.S2535s15

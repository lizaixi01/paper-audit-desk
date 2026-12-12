import Mathlib
import Audit.A2541
import Audit.A2541s15

set_option autoImplicit false

namespace Sub.S2541s15

theorem solution : Audit.A2541.claim_15 ↔ Audit.A2541s15.claim_1 := by
  constructor
  · intro _
    unfold Audit.A2541s15.claim_1
    intro α F F'
    refine ⟨?_, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro hmem
      rintro ⟨t, _, hsat⟩
      obtain ⟨l, hl, -⟩ := hsat ∅ hmem
      simp at hl
    · simp only [Audit.A2541s15.SatisfiabilityEquivalentCNF, Audit.A2541s15.SatPreservingCNF, Audit.A2541s15.UnsatPreservingCNF]
      by_cases hA : Audit.A2541s15.SatisfiableCNF F <;> by_cases hB : Audit.A2541s15.SatisfiableCNF F' <;> simp [hA, hB]
    · intro hli
      simp only [Audit.A2541s15.LogicallyImpliesCNF] at hli
      simp only [Audit.A2541s15.SatPreservingCNF]
      by_cases hA : Audit.A2541s15.SatisfiableCNF F
      · refine Or.inr ⟨hA, ?_⟩
        obtain ⟨t, htau, hsat⟩ := hA
        exact ⟨t, htau, hli t htau hsat⟩
      · exact Or.inl hA
    · simp only [Audit.A2541s15.SatPreservingCNF, Audit.A2541s15.UnsatPreservingCNF]
      by_cases hA : Audit.A2541s15.SatisfiableCNF F <;> by_cases hB : Audit.A2541s15.SatisfiableCNF F' <;> simp [hA, hB]
    · intro C
      simp only [Audit.A2541s15.UnsatPreservingCNF]
      by_cases hA : Audit.A2541s15.SatisfiableCNF F
      · exact Or.inl hA
      · refine Or.inr ⟨hA, ?_⟩
        rintro ⟨t, htau, hsat⟩
        apply hA
        refine ⟨t, htau, ?_⟩
        intro D hD
        exact hsat D (by simp [hD])
    · intro C _
      simp only [Audit.A2541s15.SatPreservingCNF]
      by_cases hA : Audit.A2541s15.SatisfiableCNF F
      · refine Or.inr ⟨hA, ?_⟩
        obtain ⟨t, htau, hsat⟩ := hA
        refine ⟨t, htau, ?_⟩
        intro D hD
        obtain ⟨hDF, -⟩ := hD
        exact hsat D hDF
      · exact Or.inl hA
  · intro _
    exact Audit.A2541.prove_claim_15

end Sub.S2541s15

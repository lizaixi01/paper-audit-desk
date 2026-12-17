import Audit.A5117
import Audit.A5117s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6160

open scoped BigOperators

private def partitionFamilies (m q : ℕ) : Finset (Finset (Finset (Fin m))) :=
  Finset.univ.filter fun P =>
    P.card = q ∧
      (∀ B ∈ P, B.Nonempty) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ i : Fin m, ∃ B ∈ P, i ∈ B)

theorem parts_eq_partitionFamilies (m q : ℕ) :
    Audit.A5117.parts Finset.univ q = partitionFamilies m q := by
  classical
  ext P
  rw [Audit.A5117.parts_spec]
  rw [partitionFamilies, Finset.mem_filter, and_iff_right (Finset.mem_univ P)]
  constructor
  · rintro ⟨_, hcard, hne, hunique⟩
    refine ⟨hcard, hne, ?_, ?_⟩
    · intro A hA B hB hAB
      refine Finset.disjoint_left.mpr ?_
      intro i hiA hiB
      exact hAB ((hunique i (Finset.mem_univ i)).unique ⟨hA, hiA⟩ ⟨hB, hiB⟩)
    · intro i
      obtain ⟨B, ⟨hB, hiB⟩⟩ := (hunique i (Finset.mem_univ i)).exists
      exact ⟨B, hB, hiB⟩
  · rintro ⟨hcard, hne, hdisj, hcover⟩
    refine ⟨?_, hcard, hne, ?_⟩
    · intro B hB
      exact Finset.subset_univ B
    · intro i _
      obtain ⟨B, hB, hiB⟩ := hcover i
      refine ⟨B, ⟨hB, hiB⟩, ?_⟩
      intro C hC
      rcases hC with ⟨hC, hiC⟩
      by_contra hneBC
      exact (Finset.disjoint_left.mp (hdisj B hB C hC (Ne.symm hneBC))) hiB hiC

theorem solution : Audit.A5117.claim_1 ↔ Audit.A5117s1.claim_1 := by
  constructor
  · intro h m p hp hpm x
    have e := h m p hp hpm x
    rw [Audit.A5117.forestSum, parts_eq_partitionFamilies] at e
    exact e
  · intro h m p hp hpm x
    rw [Audit.A5117.forestSum, parts_eq_partitionFamilies]
    exact h m p hp hpm x

end Sub.S6160

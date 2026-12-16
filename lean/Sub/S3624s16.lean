import Mathlib
import Audit.A3624
import Audit.A3624s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3624s16

theorem solution : Audit.A3624.claim_16 ↔ Audit.A3624s16.claim_1 := by
  constructor
  · intro h n r A hn hsub
    have hcard : ∀ s ∈ A, s.card = r := by
      intro s hs
      have hmem := hsub hs
      simp only [Audit.A3624s16.rSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
    have hsum := h n r A hcard
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    ext s
    simp only [Audit.A3624s16.familyAt, Audit.A3624s16.star, Audit.A3624s16.rSubsets,
      Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hs
      exact ⟨hs.1, hs.2.2⟩
    · intro hs
      exact ⟨hs.1, hcard s hs.1, hs.2⟩
  · intro h n r A hall
    by_cases hn : n ≥ r
    · have hsub : A ⊆ Audit.A3624s16.rSubsets n r := by
        intro s hs
        simp [Audit.A3624s16.rSubsets, hall s hs]
      have hsum := h n r A hn hsub
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      ext s
      simp only [Audit.A3624s16.familyAt, Audit.A3624s16.star, Audit.A3624s16.rSubsets,
        Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hs
        exact ⟨hs.1, hall s hs.1, hs.2⟩
      · intro hs
        exact ⟨hs.1, hs.2.2⟩
    · have hr : r > n := by omega
      have hA : A = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro s hs
        have h1 := hall s hs
        have h2 : s.card ≤ n := by
          have hh := Finset.card_le_univ s
          simpa using hh
        omega
      rw [hA]
      simp

end Sub.S3624s16

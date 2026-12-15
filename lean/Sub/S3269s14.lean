import Mathlib
import Audit.A3269
import Audit.A3269s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3269s14

theorem solution : Audit.A3269.claim_14 ↔ Audit.A3269s14.claim_1 := by
  constructor
  · intro h F _ _ _
    have hF := h F
    have heq : (∑ a : {x : F // x ≠ 0}, (a : F)) = ∑ a ∈ Audit.A3269.nzS F, a := by
      refine Finset.sum_bij' (i := fun a _ => (a : F))
        (j := fun a ha => ⟨a, by simp [Audit.A3269.nzS, Audit.A3269.fullS] at ha; exact ha⟩) ?_ ?_ ?_ ?_ ?_
      · intro a _
        simp [Audit.A3269.nzS, Audit.A3269.fullS, a.property]
      · intro a _
        simp
      · intro a _
        rfl
      · intro a _
        rfl
      · intro a _
        rfl
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact hF.1
    · rw [heq]
      exact hF.2
  · intro h F _ _ _
    have hF := h F
    have heq : (∑ a : {x : F // x ≠ 0}, (a : F)) = ∑ a ∈ Audit.A3269.nzS F, a := by
      refine Finset.sum_bij' (i := fun a _ => (a : F))
        (j := fun a ha => ⟨a, by simp [Audit.A3269.nzS, Audit.A3269.fullS] at ha; exact ha⟩) ?_ ?_ ?_ ?_ ?_
      · intro a _
        simp [Audit.A3269.nzS, Audit.A3269.fullS, a.property]
      · intro a _
        simp
      · intro a _
        rfl
      · intro a _
        rfl
      · intro a _
        rfl
    refine ⟨?_, ?_⟩
    · rw [← heq]
      exact hF.1
    · rw [← heq]
      exact hF.2

end Sub.S3269s14

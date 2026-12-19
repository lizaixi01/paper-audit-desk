import Mathlib
import Audit.A1763

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8085

open Audit.A1763 Finset

theorem earliest (r s : ReleasedPoint) :
    physicalCost r s (max r.2 s.2) = planeCost r s := by
  unfold physicalCost planeCost
  rcases le_total r.2 s.2 with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem prove_claim_1 : Audit.A1763.claim_1 := by
  intro n r s m
  refine ⟨fun _ => ⟨le_max_left _ _,le_max_right _ _⟩,?_,?_⟩
  · exact sum_congr rfl (fun i _ => earliest (r i) (s (m i)))
  · intro t feasible
    apply sum_le_sum
    intro i _
    obtain ⟨a,b⟩ := feasible i
    rw [←earliest]
    unfold physicalCost
    linarith [max_le a b]

end Sub.S8085

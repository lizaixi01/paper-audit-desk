import Audit.A4118
import Audit.A4118s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4133

open Audit.A4118 Audit.A4118s1
open scoped Classical
open Finset

theorem matching_condition {L R : Type} [Fintype R]
    (r : L → R → Prop) [DecidableRel r] (S : Finset L) :
    (univ.filter (fun b : R => ∃ l ∈ S, r l b)) = neighborSet r S := by
  ext x
  simp [neighborSet]

theorem solution : Audit.A4118.claim_1 ↔ Audit.A4118s1.claim_1 := by
  constructor
  · intro h L R il ir hsize r
    rw [h L R hsize r]
    exact forall_congr' fun S => by rw [matching_condition r S]
  · intro h L R il ir _ _ hsize r _
    rw [h L R hsize r]
    exact forall_congr' fun S => by rw [matching_condition r S]

end Sub.S4133

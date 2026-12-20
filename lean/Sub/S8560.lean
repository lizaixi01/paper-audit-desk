import Audit.A1983

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8560

open Audit.A1983

-- The hub is labelled 0 and the five rim vertices are labelled 1 through 5.
def edge (i j : ℕ) : Prop :=
  (i = 0 ∧ 1 ≤ j ∧ j ≤ 5) ∨ (j = 0 ∧ 1 ≤ i ∧ i ≤ 5) ∨ cycleComplementEdge 5 i j

def colour (i j : ℕ) : ℕ :=
  if i = 0 then (j-1) % 3 + 1 else if j = 0 then (i-1) % 3 + 1 else rimSlotColor i j

theorem rainbowPath :
    [1,0,2,5].Nodup ∧ edge 1 0 ∧ edge 0 2 ∧ cycleComplementEdge 5 2 5 ∧
    [colour 1 0, colour 0 2, colour 2 5].Nodup := by
  unfold edge cycleComplementEdge colour rimSlotColor
  decide

theorem solution : Audit.A1983.claim_4 :=
  rainbowPath.2.2.2

end Sub.S8560

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500s15

noncomputable def rows : List (ℝ × ℝ × ℝ × ℝ) :=
  [(0,0,0,0),(1,1/2,0,0),(1,1/2,0,0),(1/2,0,0,0),(1,0,0,0),
   (3/2,0,1/4,0),(3/2,0,1/4,0),(2,1,0,0),(5/2,0,1/2,0),
   (2,0,0,1/2),(2,0,0,1/2)]
def rowBound (r : ℝ × ℝ × ℝ × ℝ) : Prop :=
  r.1 + r.2.1 * ((Real.sqrt 2 - 1)/2) + r.2.2.1 * (2*((Real.sqrt 2 - 2)/2)) +
      r.2.2.2 * (Real.sqrt 2 - 1) ≤ (3 + Real.sqrt 2)/2
def claim_1 : Prop := rows.foldr (fun r p => rowBound r ∧ p) True

end Audit.A3500s15

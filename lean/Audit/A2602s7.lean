import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2602s7

-- x₁ is the least significant base-five digit; π(1)=2 and π(2)=1.
def exampleValue (r p : ℕ) : ℕ :=
  let x : ZMod 5 := (p % 5 : ℕ)
  let y : ZMod 5 := (p / 5 : ℕ)
  (y*x + x + 3*y + 2*x^2 + 4*y^2 + x^3 + y^3 + 3*y^4 + (r : ZMod 5)*y).val

def displayed : List (List ℕ) :=
  [[0,4,3,3,0,1,1,1,2,0,3,4,0,2,1,4,1,3,1,1,2,0,3,2,3],
   [0,4,3,3,0,2,2,2,3,1,0,1,2,4,3,2,4,1,4,4,1,4,2,1,2],
   [0,4,3,3,0,3,3,3,4,2,2,3,4,1,0,0,2,4,2,2,0,3,1,0,1],
   [0,4,3,3,0,4,4,4,0,3,4,0,1,3,2,3,0,2,0,0,4,2,0,4,0],
   [0,4,3,3,0,0,0,0,1,4,1,2,3,0,4,1,3,0,3,3,3,1,4,3,4]]

def claim_1 : Prop :=
  displayed = (List.range 5).map (fun r => (List.range 25).map (exampleValue r))

end Audit.A2602s7

import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace Audit.A2406

def vertices (r : Nat) : List Nat := (List.range (2*r)).map (·+1)

def canonical (a b : Nat) : Nat × Nat := (min a b,max a b)

def listedEdges (r : Nat) : List (Nat × Nat) :=
  let path := (List.range (2*r-1)).map (fun i => canonical (i+1) (i+2))
  let extra := (List.range (r+1)).map (fun i => canonical (2*r-i) (1+i))
  (path ++ extra).eraseDups

def claim_3 : Prop :=
  ∀ r : Nat, 0 < r →
    (vertices r).length = 2*(r+1) ∧
      ((listedEdges r).length : Int) - ((vertices r).length : Int) + 1 = (r:Int)

end Audit.A2406

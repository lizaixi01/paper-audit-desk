import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1804

def coeff : List Nat → Nat → Nat
  | [], n => if n == 0 then 1 else 0
  | j::js, n =>
    ((List.range (n/j+1)).map fun e => coeff js (n-e*j)).sum

def check (n : Nat) : Bool :=
  let parts := fun m => (List.range m).map (·+1)
  let contributions := (List.range n).map fun i =>
    let s := i+1
    if s^3 > n then 0
    else
      ((List.range ((n-s^3)/s+1)).map fun r =>
        coeff (parts (s-1) ++ parts (s^2+min r (2*s))) (n-s^3-r*s)).sum
  coeff (parts n) n == (if n == 0 then 1 else 0) + contributions.sum

def claim_1 : Prop := ∀ n : Fin 18, check n.val = true

end Audit.A1804

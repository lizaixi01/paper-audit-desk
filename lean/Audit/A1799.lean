import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1799

def coefficient : List Nat → Nat → Nat
  | [], n => if n == 0 then 1 else 0
  | p::ps, n =>
    ((List.range (n/p+1)).map fun m => coefficient ps (n-m*p)).sum

def check (n : Nat) : Bool :=
  let left := ((List.range n).map fun j =>
    let minPart := j+1
    let allowed := ((List.range (n-minPart+1)).map (·+minPart)).filter
      (fun x => x%2 == 0 || x < 2*minPart)
    coefficient allowed (n-minPart)).sum
  let right := ((List.range n).map fun j =>
    let shift := 2*j*(j+1)+1
    if shift > n then 0
    else
      let odds := (List.range (j+1)).map (fun r => 2*r+1)
      coefficient (odds ++ odds) (n-shift)).sum
  left == right

def claim_1 : Prop := ∀ i : Fin 18, check (i.val+1) = true

end Audit.A1799

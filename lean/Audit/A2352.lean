import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace Audit.A2352

def overpartitionLists : Nat → Nat → List (List (Nat × Bool))
  | 0, n => if n = 0 then [[]] else []
  | m+1, n =>
    (List.range (n/(m+1)+1)).flatMap fun copies =>
      let tails := overpartitionLists m (n-copies*(m+1))
      if copies = 0 then tails else
        (tails.map fun t => List.replicate copies (m+1,false) ++ t) ++
        (tails.map fun t => (m+1,true)::(List.replicate (copies-1) (m+1,false) ++ t))

def twoDistinctCount : Nat → Nat → Nat
  | 0, n => if n=0 then 1 else 0
  | m+1, n => twoDistinctCount m n +
      (if m+1≤n then 2*twoDistinctCount m (n-(m+1)) else 0) +
      (if 2*(m+1)≤n then twoDistinctCount m (n-2*(m+1)) else 0)

def paperCoefficient (n : Nat) : Prop :=
  let gon := (overpartitionLists n n).filter fun p => p.all fun (x,overline) =>
    !overline || p.all (fun (y,otherOverline) => otherOverline || decide (y<x))
  gon.length = twoDistinctCount n n

def claim_1 : Prop :=
  ∀ n : Nat, paperCoefficient n

end Audit.A2352

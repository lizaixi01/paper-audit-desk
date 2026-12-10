import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1810

def count (overlined : Bool) : Nat → Nat → Nat
  | 0, n => if n == 0 then 1 else 0
  | m+1, n =>
    let maxCopies := if !overlined && (m+1)%2 == 1 then min 1 (n/(m+1)) else n/(m+1)
    ((List.range (maxCopies+1)).map fun j =>
      (if overlined && j != 0 then 2 else 1) * count overlined m (n-j*(m+1))).sum

def value (overlined : Bool) (n : Int) : Int :=
  if n < 0 then 0 else Int.ofNat (count overlined n.toNat n.toNat)

def sign (n : Nat) : Int := if n%2 == 0 then 1 else -1

def barDelta (n k : Nat) : Int :=
  sign k * (value true n + 2 * (((List.range k).map (·+1)).map fun j =>
    sign j * value true ((n : Int) - (j : Int)^2)).sum)

def podDelta (n k : Nat) : Int :=
  sign (k-1) * ((List.range k).map fun (j : Nat) =>
    let i := Int.ofNat j
    sign j * (value false ((n : Int)-i*(2*i+1)) -
      value false ((n : Int)-(i+1)*(2*i+1)))).sum

def claim_1 : Prop := ∀ i : Fin 30, ∀ j : Fin 4,
  let n := i.val+1
  let k := j.val+1
  0≤barDelta n k ∧ ((k+1)^2≤n → 0<barDelta n k) ∧
    0≤podDelta n k ∧ ((2*k+1)*k≤n → 0<podDelta n k)

end Audit.A1810

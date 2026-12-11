import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A2382

def mul (d : Nat) (s : Int) (a : List Int) : List Int :=
  a.zipWith (·+·) (List.replicate d 0 ++ a.map (s*·))

def series (h : Bool) (r s limit : Nat) : List Int :=
  (List.range limit).foldl (fun a j =>
    let d := j+1
    let a := if d%5 == r || d%5 == 5-r then
      (List.range (if h then 1 else 3)).foldl (fun t _ => mul d 1 t) a else a
    if d%10 == s || d%10 == 10-s then
      (List.range (if h then 3 else 1)).foldl (fun t _ => mul d (-1) t) a else a
  ) (1::List.replicate limit 0)

def coefficient (h : Bool) (r s degree : Nat) : Int :=
  (series h r s degree)[degree]?.getD 0

def claim_1 : Prop :=
  ∀ n : Nat,
    coefficient false 1 2 (5*n+1) = coefficient false 2 4 (5*n+2) ∧
    coefficient false 1 2 (5*n+3) = -coefficient false 2 4 (5*n+4) ∧
    coefficient false 1 3 (5*n)   = coefficient false 2 1 (5*n) ∧
    coefficient false 1 3 (5*n+2) = coefficient false 2 1 (5*n+2) ∧
    coefficient true  1 1 (5*n)   = coefficient true  2 3 (5*n+2) ∧
    coefficient true  1 1 (5*n+1) = coefficient true  2 3 (5*n+3) ∧
    coefficient true  1 4 (5*n+1) = coefficient true  2 2 (5*n) ∧
    coefficient true  1 4 (5*n+2) = -coefficient true 2 2 (5*n+1)

end Audit.A2382

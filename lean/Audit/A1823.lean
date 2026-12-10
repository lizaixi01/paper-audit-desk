import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1823

def mul (d : Nat) (s : Int) (a : List Int) : List Int :=
  a.zipWith (·+·) (List.replicate d 0 ++ a.map (s*·))

def series (h : Bool) (r s : Nat) : List Int :=
  (List.range 74).foldl (fun a j =>
    let d := j+1
    let a := if d%5 == r || d%5 == 5-r then
      (List.range (if h then 1 else 3)).foldl (fun t _ => mul d 1 t) a else a
    if d%10 == s || d%10 == 10-s then
      (List.range (if h then 3 else 1)).foldl (fun t _ => mul d (-1) t) a else a
  ) (1::List.replicate 74 0)

def check (h : Bool) (r s a u v b : Nat) (sign : Int) : Bool :=
  let first := series h r s
  let second := series h u v
  (List.range 15).all fun n => first[5*n+a]! == sign*second[5*n+b]!

def claim_1 : Prop := (check false 1 2 1 2 4 2 1 && check false 1 2 3 2 4 4 (-1) &&
   check false 1 3 0 2 1 0 1 && check false 1 3 2 2 1 2 1 &&
   check true 1 1 0 2 3 2 1 && check true 1 1 1 2 3 3 1 &&
   check true 1 4 1 2 2 0 1 && check true 1 4 2 2 2 1 (-1)) = true

end Audit.A1823

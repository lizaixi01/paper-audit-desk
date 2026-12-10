import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1812

def insert (v : Nat) : List Nat → List (List Nat)
  | [] => [[v]]
  | x::xs => (v::x::xs) :: (insert v xs).map (x::·)

def arrangements : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (arrangements n).flatMap (insert (n+1))

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | v::vs =>
    let rest := subsets vs
    rest ++ rest.map (v::·)

def descent (p : List Nat) : List Nat :=
  (p.zip p.tail).filterMap fun (a,b) => if a > b then some a else none

def formula : List Nat → Nat → Int
  | [], _ => 1
  | d::ds, base => ((base+1 : Nat):Int)^d * formula ds (base+1) -
                    (base:Int)^d * formula ds base

def check (n : Nat) : Bool :=
  let all := (arrangements n).map descent
  (subsets ((List.range (n-1)).reverse.map (·+2))).all fun s =>
    let gaps := (s.zip (s.tail ++ [1])).map fun (a,b) => a-b
    let count := (all.filter fun r => r.length == s.length && s.all r.contains).length
    (count:Int) == formula gaps 1

def claim_1 : Prop := ∀ n : Fin 6, check (n.val+1) = true

end Audit.A1812

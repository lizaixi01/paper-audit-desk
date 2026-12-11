import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A2387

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

def descentCount (n : Nat) (s : List Nat) : Nat :=
  ((arrangements n).map descent |>.filter fun r => r.length == s.length && s.all r.contains).length

def literalSum (s : List Nat) : Int :=
  let gaps := (s.zip (s.tail ++ [1])).map fun (a,b) => a-b
  ((subsets (List.range gaps.length)).map fun selected =>
    (-1 : Int)^(gaps.length - selected.length) *
      (gaps.zipIdx.map (fun (d,i) =>
        (1 + (if selected.contains i then (i : Int)+1 else 0))^d)).prod).sum

def claim_1 : Prop :=
  ∀ n : Nat, 1 ≤ n →
    ∀ s ∈ subsets ((List.range (n-1)).reverse.map (·+2)),
      (descentCount n s : Int) = literalSum s

end Audit.A2387

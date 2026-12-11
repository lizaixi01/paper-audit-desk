import Mathlib.Data.Nat.Factorial.Basic

set_option autoImplicit false

namespace Audit.A2404

def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y::ys => (x::y::ys) :: (insertEverywhere x ys).map (y::·)

def orderings : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (orderings xs).flatMap (insertEverywhere x)

def occurrenceOfPattern12 (p : List Nat) (i j : Nat) : Bool :=
  let a := p[i]!
  let b := p[j]!
  decide (i < j ∧ a < b) &&
    (List.range p.length).all (fun k =>
      k == i || k == j || !(decide (k < i ∨ p[k]! < a)))

def occurrences (p : List Nat) : Nat :=
  let ids := List.range p.length
  (ids.map (fun j => (ids.filter (fun i => occurrenceOfPattern12 p i j)).length)).sum

def reportCount (n k : Nat) : Nat :=
  ((orderings (List.range n)).filter (fun p => occurrences p == k)).length

def claim_1 : Prop :=
  ∀ n : Nat, 2 ≤ n →
    reportCount n (Nat.factorial (n-1)) = Nat.factorial (n-1) ∧
    reportCount n 0 = Nat.factorial n - Nat.factorial (n-1)

end Audit.A2404

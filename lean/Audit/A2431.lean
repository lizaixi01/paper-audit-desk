import Mathlib.Data.Nat.Factorial.Basic

set_option autoImplicit false

namespace Audit.A2431

def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

def orderings : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (orderings xs).flatMap (insertEverywhere x)

def meshColumn (i j k : Nat) : Nat :=
  if k < i then 0 else if k < j then 1 else 2

def meshRow (a b value : Nat) : Nat :=
  if value < a then 0 else if value < b then 1 else 2

def shadedBoxes : List (Nat × Nat) :=
  [(0,0), (0,1), (0,2), (1,0), (2,0)]

def occurrence (p : List Nat) (i j : Nat) : Bool :=
  let a := p[i]!
  let b := p[j]!
  decide (i < j ∧ a < b) &&
    (List.range p.length).all (fun k =>
      k == i || k == j || !(shadedBoxes.contains (meshColumn i j k, meshRow a b p[k]!)))

def occurrences (p : List Nat) : Nat :=
  let ids := List.range p.length
  (ids.map (fun j => (ids.filter (fun i => occurrence p i j)).length)).sum

def reportCount (n k : Nat) : Nat :=
  ((orderings (List.range n)).filter (fun p => occurrences p == k)).length

def claim_1 : Prop :=
  ∀ n : Nat, 2 ≤ n →
    reportCount n (Nat.factorial (n-1)) = Nat.factorial (n-1) ∧
    reportCount n 0 = Nat.factorial n - Nat.factorial (n-1)

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have h4 := (h 4 (by decide)).1
  exact (by decide +kernel : reportCount 4 (Nat.factorial (4-1)) ≠ Nat.factorial (4-1)) h4

end Audit.A2431

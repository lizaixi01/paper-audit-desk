import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace Audit.A2359

def vectors (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (vectors n k).flatMap (fun tl => (List.range n).map (fun a => a::tl))

def rotation (v : List Nat) : List Nat := v.drop 1 ++ v.take 1

def circular (v : List Nat) : Bool :=
  (v.zip (rotation v)).all (fun p => decide (p.1 ≤ p.2+1))

def areaSequences (n : Nat) : List (List Nat) := (vectors n n).filter circular

def edgeAt (a : List Nat) (i j : Nat) : Bool :=
  let d := (j+a.length-i)%a.length
  decide (0 < d ∧ d ≤ a[i]!)

def edgeList (a : List Nat) : List (Nat × Nat) :=
  (List.range a.length).flatMap (fun i =>
    ((List.range a.length).filter (edgeAt a i)).map (fun j => (i+1,j+1)))

def tripleRepresentatives : List (List Nat) :=
  [[0,0,0],[1,0,0],[1,1,0],[1,1,1],[2,1,0],[2,1,1],[2,2,1],[2,2,2]]

def endsAtZero : List (List Nat) := [[0,0,0],[1,0,0],[0,1,0],[1,1,0],[2,1,0]]

def tripleList : List (List Nat) :=
  tripleRepresentatives.flatMap (fun r => [r, rotation r, rotation (rotation r)])

def countFormula (n : Nat) : Nat :=
  (n+2)*Nat.choose (2*n-1) (n-1) - 2^(2*n-1)

def claim_3 : Prop :=
  ∀ n : Nat, 1 ≤ n → ((areaSequences n).length : Int) =
  (n+2 : Nat) * (Nat.choose (2*n-1) (n-1) : Int) - 2^(2*n-1)

end Audit.A2359

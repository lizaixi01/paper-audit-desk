import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1747

def octagonVertices (n : Nat) : List Nat := List.range (6*n+2)

def octagonAdj (i j : Nat) : Bool :=
  (i/2+1 == j/2) || (j/2+1 == i/2) || (i != j && i/2 == j/2 && i/2%3 == 0)

def octagonDegree (n u : Nat) : Nat :=
  ((octagonVertices n).filter (octagonAdj u)).length

def reachOctagon (n source target : Nat) : Nat → Bool
  | 0 => source == target
  | steps+1 =>
    source == target || (octagonVertices n).any
      (fun w => octagonAdj source w && reachOctagon n w target steps)

def octagonDistance (n u v : Nat) : Nat :=
  ((List.range (6*n+2)).find? (reachOctagon n u v)).getD (6*n+2)

def totalDistance (n : Nat) (weighted : Bool) : Nat :=
  ((octagonVertices n).map (fun u =>
    (((octagonVertices n).filter (fun v => u < v)).map (fun v =>
      octagonDistance n u v * (if weighted then octagonDegree n u * octagonDegree n v else 1))).sum)).sum

def secondTypeDistance (n : Nat) : Nat :=
  ((List.range n).map (fun j =>
    let u := 2*(3*(j+1)-2)
    ((octagonVertices n).map (octagonDistance n u)).sum)).sum

def claim_1 : Prop := ∀ n : Nat, 1 ≤ n →
  secondTypeDistance n = 2*n*(1+3*n+3*n^2)

def claim_2 : Prop := ∀ n : Nat, 1 ≤ n →
  totalDistance n false = 1+10*n+21*n^2+18*n^3

def claim_3 : Prop := ∀ n : Nat, 1 ≤ n →
  totalDistance n true = 107+92*n+126*n^2+338*n^3

end Audit.A1747

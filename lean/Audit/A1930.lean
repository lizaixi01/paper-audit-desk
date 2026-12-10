import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace Audit.A1930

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

def claim_1 : Prop :=
  circular [2,2,3,2,1,0] = true ∧
    edgeList [2,2,3,2,1,0] =
      [(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

def claim_2 : Prop :=
  (areaSequences 3).length = 18 ∧
    (areaSequences 3).all (fun v => tripleList.contains v) = true ∧
    tripleList.all circular = true ∧
    let zeroEnded := (areaSequences 3).filter (fun v => v[2]! == 0)
    zeroEnded.all (fun v => endsAtZero.contains v) = true ∧
      endsAtZero.all (fun v => zeroEnded.contains v) = true

def countFormula (n : Nat) : Nat :=
  (n+2)*Nat.choose (2*n-1) (n-1) - 2^(2*n-1)

def claim_3 : Prop :=
  ([1,2,3,4,5] : List Nat).all (fun n =>
    (areaSequences n).length == countFormula n) = true

end Audit.A1930

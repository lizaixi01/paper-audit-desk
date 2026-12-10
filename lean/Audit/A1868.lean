import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1868

def insertAny (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y::ys => (x::y::ys)::(insertAny x ys).map (y::·)

def arrangements : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (arrangements xs).flatMap (insertAny x)

def naturalLevels : List Nat → Bool
  | [] => true
  | [_] => true
  | a::b::tail => decide (a ≤ b) && naturalLevels (b::tail)

def raiseLeastLabel : Nat → List Nat → List Nat
  | 0,levels => levels
  | _+1,[] => []
  | fuel+1,a::tail =>
    match tail.findIdx? (fun v => decide (a < v)) with
    | none => a::tail
    | some index => raiseLeastLabel fuel (tail[index]! :: tail.set index a)

def promote (levels : List Nat) : List Nat :=
  let r := raiseLeastLabel levels.length levels
  r.tail ++ r.take 1

def sortingOrder : Nat → List Nat → Nat
  | 0,levels => if naturalLevels levels then 0 else 1
  | fuel+1,levels => if naturalLevels levels then 0 else sortingOrder fuel (promote levels)+1

def sortingPolynomial (levelSet : List Nat) : List Nat :=
  let orders := (arrangements levelSet).map (sortingOrder (levelSet.length-1))
  (List.range (levelSet.length+1)).map (fun k => (orders.filter (· == k)).length)

def prefixCounts (p : List Nat) : List Nat :=
  (List.range p.length).map (fun k => (p.take (k+1)).sum)

def looksUnimodal (p : List Nat) : Bool :=
  (List.range p.length).any (fun summit =>
    (List.range (p.length-1)).all (fun j =>
      if j < summit then decide (p[j]! ≤ p[j+1]!) else decide (p[j+1]! ≤ p[j]!)))

def isLogConcave (p : List Nat) : Bool :=
  (List.range (p.length-2)).all (fun j =>
    decide (p[j]! * p[j+2]! ≤ p[j+1]!^2))

def claim_1 : Prop :=
  sortingPolynomial [0,0,1] = [2,4,0,0] ∧
  (prefixCounts (sortingPolynomial [0,0,1])).take 3 = [2,6,6] ∧
  sortingPolynomial [0,1,1,2] = [2,10,6,6,0] ∧
  sortingPolynomial [0,0,1,1,2] = [4,32,36,48,0,0] ∧
  sortingPolynomial [0,0,0,1,1,2] = [12,132,216,360,0,0,0]

def claim_2 : Prop :=
  let f := sortingPolynomial [0,0,1,1,2,2]
  let g := (prefixCounts f).take 6
  f = [8,64,216,192,240,0,0] ∧
    g = [8,72,288,480,720,720] ∧
    looksUnimodal f = false ∧ isLogConcave g = true

end Audit.A1868

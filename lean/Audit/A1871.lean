import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace Audit.A1871

abbrev Eisenstein := ℚ × ℚ

def addE (x y : Eisenstein) : Eisenstein := (x.1+y.1,x.2+y.2)
def subE (x y : Eisenstein) : Eisenstein := (x.1-y.1,x.2-y.2)
def mulE (x y : Eisenstein) : Eisenstein :=
  (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1-x.2*y.2)
def conjE (x : Eisenstein) : Eisenstein := (x.1-x.2,-x.2)
def normE (x : Eisenstein) : ℚ := x.1^2-x.1*x.2+x.2^2
def divE (x y : Eisenstein) : Eisenstein :=
  let a := mulE x (conjE y)
  (a.1/normE y,a.2/normE y)

def powersOfRoot (n : Nat) : Eisenstein :=
  match n%3 with
  | 0 => (1,0)
  | 1 => (0,1)
  | _ => (-1,-1)

def dephasedExponents : List (List Nat) :=
  [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [0,1,0,0,0,2,2,0,2,1,2,1,1,1,2],
   [0,1,1,2,2,1,0,2,0,1,0,1,0,2,2],
   [0,2,1,2,0,0,2,1,1,2,0,2,0,1,1],
   [0,2,0,0,1,1,1,2,0,2,2,2,1,0,1],
   [0,2,2,2,1,1,1,0,2,0,0,1,2,1,0],
   [0,1,2,0,2,1,0,1,1,0,2,2,2,1,0],
   [0,1,1,1,1,2,2,2,2,0,1,2,0,0,0],
   [0,1,1,0,2,0,1,0,2,2,1,0,2,2,1],
   [0,0,2,1,1,0,1,0,1,1,2,2,0,2,2],
   [0,0,2,1,2,2,0,1,2,2,0,1,1,0,1],
   [0,2,0,2,1,2,0,1,1,1,1,0,2,0,2],
   [0,0,2,1,0,1,2,2,0,1,1,0,2,1,0],
   [0,2,0,1,2,0,2,2,1,0,1,1,1,2,0],
   [0,0,1,2,0,2,1,1,0,0,2,0,1,2,0]]

def normalizedExponents : List (List Nat) :=
  let permutation := [1,15,2,4,3,5,6,7,8,14,9,12,10,11,13]
  let rowPhases := [0,1,1,2,2,0,0,0,2,1,2,1,0,0,0]
  let colPhases := [0,0,2,1,0,1,2,2,0,1,1,0,2,1,0]
  permutation.map fun i =>
    (dephasedExponents[i-1]!.zip colPhases).map fun (e,b) => (e+6-rowPhases[i-1]!-b)%3

def determinantE : Nat → List (List Eisenstein) → Eisenstein
  | 0,_ => (1,0)
  | fuel+1,rows =>
    match rows.findIdx? (fun row => normE row.head! != 0) with
    | none => (0,0)
    | some i =>
      let pivot := rows[i]!
      let reduced := (rows.eraseIdx i).map fun row =>
        let factor := divE row.head! pivot.head!
        (row.tail.zip pivot.tail).map (fun (u,v) => subE u (mulE factor v))
      let sign : Eisenstein := (if i%2==0 then 1 else -1,0)
      mulE (mulE sign pivot.head!) (determinantE fuel reduced)

def gramE (u v : List Nat) : Eisenstein :=
  (u.zip v).foldl (fun tot (a,b) => addE tot (powersOfRoot (a+3-b))) (0,0)

def claim_1 : Prop :=
  let d := determinantE 15 (dephasedExponents.map (List.map powersOfRoot))
  let c := determinantE 15 (normalizedExponents.map (List.map powersOfRoot))
  d = (-362797056,-604661760) ∧ c = (241864704,-362797056) ∧
    normE d = (120932352 : ℚ)^2 * 19

def printedGram (i j : Nat) : Eisenstein :=
  if i == j then (15,0)
  else if j == 14 then (1,-1)
  else if i == 14 then (2,1)
  else if i/2 == j/2 then (3,0) else (0,0)

def claim_2 : Prop :=
  let ids := List.range 15
  let rows := normalizedExponents
  let gram := rows.map (fun u => rows.map (gramE u))
  let norms := ids.flatMap (fun j => (List.range j).map (fun i => normE gram[i]![j]!))
  gram = ids.map (fun i => ids.map (printedGram i)) ∧
    [(norms.filter (·==9)).length,(norms.filter (·==3)).length,(norms.filter (·==0)).length] =
      [7,14,84] ∧ norms.sum = 105

end Audit.A1871

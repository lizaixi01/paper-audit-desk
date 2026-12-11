import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace Audit.A2392

def sameAfterReflection (d : Nat) (rows : List Nat) : Bool :=
  let indices := List.range d
  indices.all fun i => indices.all fun j =>
    rows[i]!.testBit j == rows[d-1-j]!.testBit (d-1-i)

def binaryMatrices (d : Nat) : Nat → Nat → Nat → Nat → List Nat → List (List Nat)
  | 0,_,left,columns,rev =>
    if left == 0 && columns == 2^d-1 then [rev.reverse] else []
  | steps+1,i,left,columns,rev =>
    ((List.range (2^(d-i)-1)).map (·+1)).flatMap fun localMask =>
      let positions := (List.range (d-i)).filter localMask.testBit
      let k := positions.length
      let mask := localMask <<< i
      if k ≤ left then
        binaryMatrices d steps (i+1) (left-k) (Nat.lor columns mask) (mask::rev)
      else []

def sizeCounts (selfDual : Bool) (size : Nat) : List Nat :=
  ((List.range size).map (·+1)).map fun d =>
    let matrices := binaryMatrices d d 0 size 0 []
    if selfDual then (matrices.filter (sameAfterReflection d)).length else matrices.length

def dimensionMoments (row : List Nat) : Option (ℚ × ℚ) :=
  let parts := row.zipIdx
  let n := row.sum
  let mean : ℚ := (parts.map (fun (count,index) => count*(index+1))).sum / (n : ℚ)
  let square : ℚ := (parts.map (fun (count,index) => count*(index+1)^2)).sum / (n : ℚ)
  if n=0 then none else some (mean,square-mean^2)

def tableCounts (selfDual : Bool) : List (List Nat) :=
  ((List.range 6).map (·+1)).map (sizeCounts selfDual)

def claim_1 : Prop :=
  tableCounts true =
    [[1],[0,1],[0,1,1],[0,0,2,1],[0,0,2,3,1],[0,0,1,5,6,1]] ∧
  tableCounts false =
    [[1],[0,1],[0,1,1],[0,0,4,1],[0,0,4,11,1],[0,0,1,33,26,1]] ∧
  (tableCounts true).map dimensionMoments =
    [some (1,0),some (2,0),some (5/2,1/4),some (10/3,2/9),some (23/6,17/36),some (59/13,94/169)] ∧
  (tableCounts false).map dimensionMoments =
    [some (1,0),some (2,0),some (5/2,1/4),some (16/5,4/25),some (61/16,71/256),some (271/61,1162/3721)]

end Audit.A2392

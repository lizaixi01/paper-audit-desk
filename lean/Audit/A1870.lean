import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace Audit.A1870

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
      if (columns.testBit i || mask.testBit i) && decide (k+steps ≤ left) then
        binaryMatrices d steps (i+1) (left-k) (Nat.lor columns mask) (mask::rev)
      else []

def sizeCounts (selfDual : Bool) (size : Nat) : List Nat :=
  ((List.range size).map (·+1)).map fun d =>
    let matrices := binaryMatrices d d 0 size 0 []
    if selfDual then (matrices.filter (sameAfterReflection d)).length else matrices.length

def dimensionMoments (row : List Nat) : ℚ × ℚ :=
  let parts := row.zipIdx
  let n := row.sum
  let mean : ℚ := (parts.map (fun (count,index) => count*(index+1))).sum / (n : ℚ)
  let square : ℚ := (parts.map (fun (count,index) => count*(index+1)^2)).sum / (n : ℚ)
  (mean,square-mean^2)

def tableCounts (selfDual : Bool) : List (List Nat) :=
  ((List.range 6).map (·+1)).map (sizeCounts selfDual)

def claim_1 : Prop :=
  tableCounts true =
    [[1],[0,1],[0,1,1],[0,0,2,1],[0,0,2,3,1],[0,0,1,5,6,1]] ∧
  tableCounts false =
    [[1],[0,1],[0,1,1],[0,0,4,1],[0,0,4,11,1],[0,0,1,33,26,1]] ∧
  (tableCounts true).map dimensionMoments =
    [(1,0),(2,0),(5/2,1/4),(10/3,2/9),(23/6,17/36),(59/13,94/169)] ∧
  (tableCounts false).map dimensionMoments =
    [(1,0),(2,0),(5/2,1/4),(16/5,4/25),(61/16,71/256),(271/61,1162/3721)]

def allocations : List (Nat × Nat) → Nat → List (List (Nat × Nat))
  | [],left => if left == 0 then [[]] else []
  | cell::cells,left =>
    (List.range (left+1)).flatMap (fun k =>
      (allocations cells (left-k)).map (List.replicate k cell ++ ·))

def ordinarySizeFour (d : Nat) : Nat :=
  let ids := List.range d
  let cells := ids.flatMap (fun j => (List.range (j+1)).map (·,j))
  ((allocations cells 4).filter fun occupied =>
    ids.all (fun i => occupied.any (fun c => c.1 == i) &&
      occupied.any (fun c => c.2 == i))).length

def claim_2 : Prop :=
  let counts := ([1,2,3,4] : List Nat).map ordinarySizeFour
  counts = [1,6,7,1] ∧ (dimensionMoments counts).1 = 38/15

end Audit.A1870

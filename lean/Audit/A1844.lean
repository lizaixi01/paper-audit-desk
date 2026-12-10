import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1844

abbrev PolarVertex := Nat × Option Nat

def activeBits (bound mask : Nat) : List Nat :=
  (List.range bound).filter mask.testBit

def isSingular (m vector : Nat) : Bool :=
  (activeBits m (Nat.land (vector % 2^m) (vector/2^m))).length%2==0

def maximalSpaces (m : Nat) : List Nat :=
  let whole := 2^(2*m)
  (List.range m).foldl (fun old _ =>
    (old.flatMap fun space =>
      (List.range whole).filterMap fun v =>
        if space.testBit v then none else
          let coset := (activeBits whole space).map (Nat.xor v)
          if coset.all (isSingular m) then some (space+(coset.map (2^·)).sum) else none).eraseDups) [1]

def dualLabels (m space : Nat) : List Nat :=
  let whole := 2^(2*m)
  let vectors := activeBits whole space
  ((List.range whole).map fun form =>
    ((vectors.filter (fun vector => (activeBits (2*m) (Nat.land form vector)).length%2==1)).map
      (2^·)).sum).eraseDups

def polarVertices (m : Nat) : List PolarVertex :=
  ((maximalSpaces m).flatMap fun base =>
    (base,none)::(dualLabels m base).map (fun label => (base,some label)))

def boundedWeight : Nat → Nat → Nat
  | 0,_ => 0
  | fuel+1,bits => if bits == 0 then 0
    else 1 + boundedWeight fuel (Nat.land bits (bits-1))

def polarCoreDistance (m intersection : Nat) : Nat :=
  m - Nat.log2 (boundedWeight (2^m) intersection)

def predictedDistance (m : Nat) (u v : PolarVertex) : Nat :=
  let intersection := Nat.land u.1 v.1
  let core := polarCoreDistance m intersection
  match u.2,v.2 with
  | none,none => core
  | some f,some g => core + if Nat.land (Nat.xor f g) intersection==0 then 0 else 2
  | _,_ => core+1

def polarAdjacent (m : Nat) (u v : PolarVertex) : Bool :=
  let intersection := Nat.land u.1 v.1
  let coreEdge := boundedWeight (2^m) intersection==2^(m-1)
  match u.2,v.2 with
  | none,none => coreEdge
  | some f,some g => coreEdge && Nat.land (Nat.xor f g) intersection==0
  | _,_ => u.1==v.1

def polarRows (m : Nat) (verts : List (PolarVertex × Nat)) :
    List (PolarVertex × Nat × Nat) :=
  verts.map fun (u,bit) =>
    let adjacent := verts.foldl (fun acc (v,other) =>
      if polarAdjacent m u v then acc+other else acc) 0
    (u,bit,adjacent)

def distancesFrom (m : Nat) (rows : List (PolarVertex × Nat × Nat))
    (allBits : Nat) (u : PolarVertex) (first : Nat) : Bool :=
  let (seen,_,good) := (List.range (m+3)).foldl (fun (seen,front,okay) dist =>
    if !okay then (seen,front,false) else
      let (close,matched) := rows.foldl (fun (acc,valid) (v,bit,adj) =>
        if Nat.land bit front == 0 then (acc,valid)
          else (Nat.lor acc adj,valid && predictedDistance m u v == dist)) (0,true)
      let novel := Nat.land close (Nat.xor seen allBits)
      (Nat.lor seen novel,novel,matched)) (first,first,true)
  good && seen == allBits

def polarTest (m : Nat) : Bool :=
  let verts := ((polarVertices m).zipIdx).map (fun (v,i) => (v,2^i))
  let rows := polarRows m verts
  let allBits := 2^verts.length-1
  rows.all fun (u,first,_) => distancesFrom m rows allBits u first

def claim_1 : Prop := polarTest 1 = true ∧ polarTest 2 = true ∧ polarTest 3 = true

end Audit.A1844

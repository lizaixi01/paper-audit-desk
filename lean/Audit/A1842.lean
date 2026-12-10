import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace Audit.A1842

abbrev ThreeValues := Int × Int × Int

def edgesFor (vertices : List Nat) : List (Nat × Nat) :=
  vertices.flatMap fun b => ((List.range b).filter vertices.contains).map fun a => (a,b)

def codeFor (a b : Nat) : Nat := 2^(b*(b-1)/2+a)

def insertInPartition (v : Nat) : List (List Nat) → List (List (List Nat))
  | [] => []
  | block :: blocks =>
    ((v::block)::blocks) :: (insertInPartition v blocks).map (block::·)

def vertexPartitions : List Nat → List (List (List Nat))
  | [] => [[]]
  | v::vs => (vertexPartitions vs).flatMap fun blocks =>
    ([v]::blocks) :: insertInPartition v blocks

def falling (x : Int) (k : Nat) : Int :=
  ((List.range k).map (fun (i : Nat) => x - Int.ofNat i)).prod

def blockedMasks (vertices : List Nat) : List (Nat × ThreeValues) :=
  let es := edgesFor vertices
  (vertexPartitions vertices).map fun blocks =>
    let mask := (es.filter (fun (a,b) => blocks.any (fun block =>
      block.contains a && block.contains b))).foldl (fun acc (a,b) => acc + codeFor a b) 0
    let k := blocks.length
    (mask,(falling (-1) k,falling (-2) k,falling (-3) k))

def measure (mask : Nat) (terms : List (Nat × ThreeValues)) : ThreeValues :=
  terms.foldl (fun (v,w,z) (bad,(a,b,c)) =>
    if Nat.land mask bad == 0 then (v+a,w+b,z+c) else (v,w,z)) (0,0,0)

def fixedOrders (n : Nat) : Bool :=
  let vertices := List.range n
  let full := blockedMasks vertices
  let deletions := vertices.map fun u => blockedMasks (vertices.erase u)
  (List.range (2^(n*(n-1)/2)-1)).all fun mask =>
    let (p,q,r) := measure mask full
    let (a,b,c) := deletions.foldl (fun (a,b,c) terms =>
      let (d,e,f) := measure mask terms
      (a+d,b+e,c+f)) (0,0,0)
    let sign : Int := (-1)^n
    let good (x val deleted : Int) : Bool :=
      decide (0 < sign*((x-(n : Int)+1)*deleted-(n : Int)*val))
    good (-1) p a && good (-2) q b && good (-3) r c

def claim_1 : Prop :=
  fixedOrders 2 = true ∧ fixedOrders 3 = true ∧ fixedOrders 4 = true ∧ fixedOrders 5 = true

end Audit.A1842

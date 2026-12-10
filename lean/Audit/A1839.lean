import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1839

abbrev CubeEdge := Nat × Nat

def cubeAdjacent (d a b : Nat) : Bool :=
  (List.range d).any (fun i => Nat.xor a b==2^i)

def cubeEdges (d : Nat) : List CubeEdge :=
  (List.range (2^d)).flatMap fun b =>
    (List.range b).filterMap fun a => if cubeAdjacent d a b then some (a,b) else none

def allMatchingMasks : List (CubeEdge × Nat) → Nat → Nat → Nat → List Nat
  | [], _, _, mask => [mask]
  | ((a,b),i)::rest, fuel, used, mask =>
    match fuel with
    | 0 => [mask]
    | k+1 =>
      let without := allMatchingMasks rest (k+1) used mask
      if used.testBit a || used.testBit b then without else
        without ++ allMatchingMasks rest k (used+2^a+2^b) (mask+2^i)

def closesHamiltonian (d : Nat) (cycle : List Nat) : Bool :=
  cycle.length==2^d &&
    (List.range (2^d)).all cycle.contains &&
    (cycle.zip (cycle.tail++[cycle.head!])).all (fun (a,b) => cubeAdjacent d a b)

def cycleEdgeMask (d : Nat) (cycle : List Nat) : Nat :=
  let oriented := (cycle.zip (cycle.tail++[cycle.head!])).map (fun (a,b) => (min a b,max a b))
  ((cubeEdges d).zipIdx.map (fun (edge,i) => if oriented.contains edge then 2^i else 0)).sum

def matchingCoverage (d : Nat) (cycles : List (List Nat)) : Prop :=
  cycles.all (closesHamiltonian d) = true ∧
    let masks := cycles.map (cycleEdgeMask d)
    (allMatchingMasks (cubeEdges d).zipIdx 3 0 0).all (fun matchMask =>
      masks.any (fun cycleMask => Nat.land cycleMask matchMask==matchMask)) = true

def claim_1 : Prop :=
  (∃ certificates : List (List Nat), matchingCoverage 3 certificates) ∧
    (∃ certificates : List (List Nat), matchingCoverage 4 certificates)

end Audit.A1839

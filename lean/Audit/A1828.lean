import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1828

def candidates (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i,j)

def acrossCut (cut a b : Nat) : Bool := cut.testBit a != cut.testBit b

def spanningBases (edges : List (Nat × Nat)) : List (List Nat) :=
  ((List.range (2^edges.length)).map (fun mask =>
    (List.range edges.length).filter mask.testBit)).filter (fun base =>
    base.length==3 && (List.range 14).all (fun off =>
      base.any (fun i => let (a,b) := edges[i]!; acrossCut (off+1) a b)))

def checkLabelings (p : Nat) (edges : List (Nat × Nat)) : Bool :=
  let allBases := spanningBases edges
  let neighbours := allBases.map (fun a => allBases.filter (fun b =>
    (a.filter (fun e => !b.contains e)).length<p))
  (List.range (p^edges.length)).all fun labeling =>
    let residue := fun base => (base.map (fun index => labeling/p^index%p)).sum%p
    let reachable := (allBases.map residue).eraseDups
    neighbours.all (fun near =>
      let obtained := (near.map residue).eraseDups
      reachable.all obtained.contains)

def claim_1 : Prop :=
  let g := candidates 4
  let h := g.take 5
  checkLabelings 2 g = true ∧ checkLabelings 3 g = true ∧
    checkLabelings 2 h = true ∧ checkLabelings 3 h = true

end Audit.A1828

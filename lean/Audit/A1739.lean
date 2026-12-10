import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1739

abbrev WheelEdge := Nat × Nat

def wheelEdges (rim spokes : Nat) : List WheelEdge :=
  (List.range rim).map (fun i => (i+1, (i+1)%rim+1)) ++
    (List.range rim).flatMap (fun i => List.replicate spokes (0,i+1))

def incident (edges : List WheelEdge) (u v : Nat) : Bool :=
  edges.any (fun e => e == (u,v) || e == (v,u))

def reachableVertices (vertices : List Nat) (edges : List WheelEdge) :
    Nat → List Nat → List Nat
  | 0, seen => seen
  | steps+1, seen =>
    reachableVertices vertices edges steps
      (vertices.filter (fun v => seen.contains v || seen.any (fun u => incident edges u v)))

def connectedOn (vertices : List Nat) (edges : List WheelEdge) : Bool :=
  match vertices with
  | [] => false
  | start::rest =>
    vertices.all (fun v => (reachableVertices vertices edges rest.length [start]).contains v)

def edgeSelections : List WheelEdge → Nat → List (List WheelEdge)
  | _, 0 => [[]]
  | [], _+1 => []
  | e::tail, k+1 =>
    (edgeSelections tail k).map (fun es => e::es) ++ edgeSelections tail (k+1)

def spanningCount (vertices : List Nat) (edges : List WheelEdge) : Nat :=
  ((edgeSelections edges (vertices.length-1)).filter (connectedOn vertices)).length

def inducedEdges (vertices : List Nat) (edges : List WheelEdge) : List WheelEdge :=
  edges.filter (fun e => vertices.contains e.1 && vertices.contains e.2)

def fourPiece (vertices : List Nat) : Prop :=
  vertices.Nodup ∧ vertices.length = 4 ∧ 0 ∈ vertices ∧
    (∀ v ∈ vertices, v ∈ List.range 6) ∧ connectedOn vertices (inducedEdges vertices (wheelEdges 5 2)) = true ∧
    let remaining := (List.range 6).filter (fun v => !vertices.contains v)
    remaining.all (fun u => remaining.any (fun v => incident (wheelEdges 5 2) u v)) = true

def claim_1 : Prop := spanningCount (List.range 5) (wheelEdges 4 1) = 45

def claim_2 : Prop :=
  ∀ vertices, fourPiece vertices → spanningCount vertices (inducedEdges vertices (wheelEdges 5 2)) = 32

end Audit.A1739

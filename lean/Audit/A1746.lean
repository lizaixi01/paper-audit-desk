import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1746

def simpleAdj {n : Nat} (adj : Fin n → Fin n → Bool) : Prop :=
  (∀ i, adj i i = false) ∧ (∀ i j, adj i j = adj j i)

def isBipartite {n : Nat} (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ color : Fin n → Bool, ∀ i j, adj i j = true → color i ≠ color j

def vertexDegree {n : Nat} (adj : Fin n → Fin n → Bool) (i : Fin n) : Nat :=
  ((List.finRange n).filter (adj i)).length

def graphEdgeList {n : Nat} (adj : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => decide (i < j) && adj i j)).map (i, ·))

def disjointEdge {n : Nat} (a b : Fin n × Fin n) : Bool :=
  decide (a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2)

def matchingList {n : Nat} : List (Fin n × Fin n) → Nat → List (List (Fin n × Fin n))
  | _, 0 => [[]]
  | [], _+1 => []
  | e::tail, k+1 =>
    (((matchingList tail k).filter (fun es => es.all (disjointEdge e))).map (e :: ·)) ++
      matchingList tail (k+1)

def matchingWeight {n : Nat} (adj : Fin n → Fin n → Bool)
    (weight : Fin n × Fin n → Nat) (k : Nat) : Nat :=
  ((matchingList (graphEdgeList adj) k).map (fun es => (es.map weight).prod)).sum

def somborSquare {n : Nat} (adj : Fin n → Fin n → Bool) (e : Fin n × Fin n) : Nat :=
  (vertexDegree adj e.1)^2 + (vertexDegree adj e.2)^2

noncomputable def matchingPolynomial {n : Nat} (adj : Fin n → Fin n → Bool)
    (weight : Fin n × Fin n → Nat) (x : ℝ) : ℝ :=
  ((List.range (n/2+1)).map (fun k =>
    (-1 : ℝ)^k * (matchingWeight adj weight k : ℝ) * x^(n-2*k))).sum

noncomputable def adjacencyMat {n : Nat} (adj : Fin n → Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => if adj i j then 1 else 0

noncomputable def somborMat {n : Nat} (adj : Fin n → Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if adj i j then Real.sqrt (somborSquare adj (i,j)) else 0

def claim_1 : Prop :=
  ∀ n : Nat, ∀ adj : Fin n → Fin n → Bool, simpleAdj adj → isBipartite adj → ∀ x : ℝ,
    (x • 1 - adjacencyMat adj).det = matchingPolynomial adj (fun _ => 1) x

def claim_2 : Prop :=
  ∀ n : Nat, ∀ adj : Fin n → Fin n → Bool, simpleAdj adj → isBipartite adj → ∀ x : ℝ,
    (x • 1 - somborMat adj).det = matchingPolynomial adj (somborSquare adj) x

end Audit.A1746

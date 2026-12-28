import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s22

def paperEdgeAdj {n : ℕ} (H : Finset (Fin n × Fin n)) (u v : Fin n) : Prop :=
  u ≠ v ∧ (min u v, max u v) ∈ H

def paperReachable {n : ℕ} (H : Finset (Fin n × Fin n)) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (paperEdgeAdj H) u v

noncomputable def paperCompVerts {n : ℕ} (H : Finset (Fin n × Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun w => paperReachable H v w)

noncomputable def paperCompEdges {n : ℕ} (H : Finset (Fin n × Fin n)) (v : Fin n) : Finset (Fin n × Fin n) := by
  classical
  exact H.filter (fun e => e.1 ∈ paperCompVerts H v ∧ e.2 ∈ paperCompVerts H v)

noncomputable def paperCompOddUnicyclic {n : ℕ} (H : Finset (Fin n × Fin n)) (v : Fin n) : Prop :=
  (paperCompEdges H v).card = (paperCompVerts H v).card ∧
    ¬ ∃ color : Fin n → Bool,
      ∀ u w : Fin n, u ∈ paperCompVerts H v → paperEdgeAdj H u w → color u ≠ color w

noncomputable def paperAllCompOddUnicyclic {n : ℕ} (H : Finset (Fin n × Fin n)) : Prop :=
  ∀ v : Fin n, paperCompOddUnicyclic H v

noncomputable def paperOus {n : ℕ} (G : Finset (Fin n × Fin n)) : ℕ := by
  classical
  exact ((Finset.powerset G).filter (fun H => paperAllCompOddUnicyclic H)).card

noncomputable def paperDegree {n : ℕ} (G : Finset (Fin n × Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w => paperEdgeAdj G v w)).card

noncomputable def paperAdjacencyMatrix {n : ℕ} (G : Finset (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℤ := by
  classical
  exact fun i j => if paperEdgeAdj G i j then (1 : ℤ) else 0

noncomputable def paperDegreeMatrix {n : ℕ} (G : Finset (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℤ := by
  classical
  exact fun i j => if i = j then (paperDegree G i : ℤ) else 0

noncomputable def paperSignlessLaplacian {n : ℕ} (G : Finset (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℤ :=
  paperDegreeMatrix G + paperAdjacencyMatrix G

def paperSimpleEdgeSet {n : ℕ} (G : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ G, e.1 < e.2

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : Finset (Fin n × Fin n)),
    0 < n →
    paperSimpleEdgeSet G →
    Matrix.det (paperSignlessLaplacian G) ≥ (4 : ℤ) * (paperOus G : ℤ)

end Audit.A3111s22

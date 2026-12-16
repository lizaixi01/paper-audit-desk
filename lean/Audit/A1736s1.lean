import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1736s1

abbrev HalfEdge (n : ℕ) (d : Fin n → ℕ) : Type :=
  Σ i, Fin (d i)

def IsMatching {n : ℕ} {d : Fin n → ℕ} (φ : HalfEdge n d → HalfEdge n d) : Prop :=
  ∀ x, φ (φ x) = x ∧ φ x ≠ x

noncomputable def matchingsFinset {n : ℕ} (d : Fin n → ℕ) : Finset (HalfEdge n d → HalfEdge n d) := by
  classical
  exact Finset.univ.filter (fun φ => IsMatching φ)

def degreeOneCount {n : ℕ} (d : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun i => d i = 1)).card

def mOf {n : ℕ} (d : Fin n → ℕ) : ℕ :=
  (∑ i, d i) / 2

def pairedHalfEdges {n : ℕ} {d : Fin n → ℕ} (φ : HalfEdge n d → HalfEdge n d) (a b : Fin n) : Prop :=
  ∃ x y : HalfEdge n d, x.1 = a ∧ y.1 = b ∧ φ x = y

noncomputable def oneEdgeComponentCount {n : ℕ} {d : Fin n → ℕ} (φ : HalfEdge n d → HalfEdge n d) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ d p.1 = 1 ∧ d p.2 = 1 ∧ pairedHalfEdges φ p.1 p.2)).card

noncomputable def expectedOneEdgeComponents {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  (∑ φ ∈ matchingsFinset d, (oneEdgeComponentCount φ : ℝ)) / ((matchingsFinset d).card : ℝ)

noncomputable def Feasible {n : ℕ} (d : Fin n → ℕ) : Prop := by
  classical
  exact ∃ G : SimpleGraph (Fin n), ∀ i, G.degree i = d i

def claim_1 : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ),
    (∀ i, 0 < d i) →
    Feasible d →
    1 < mOf d →
    expectedOneEdgeComponents d =
      (Nat.choose (degreeOneCount d) 2 : ℝ) / ((mOf d : ℝ) - 1)

end Audit.A1736s1

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s23

open scoped Classical

def isTriangleVertexSet {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  s.card = 3 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v

noncomputable def triangleCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter (fun s : Finset (Fin n) => isTriangleVertexSet G s)).card

def isEdgeVertexSet {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  s.card = 2 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter (fun s : Finset (Fin n) => isEdgeVertexSet G s)).card

def claim_1 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (triangleCount G : ℝ) ≤ c * (n : ℝ) ^ 3 →
      ∃ H : SimpleGraph (Fin n),
        (∀ u v, H.Adj u v → G.Adj u v) ∧
        ((edgeCount G - edgeCount H : ℕ) : ℝ) ≤ a * (n : ℝ) ^ 2 ∧
        triangleCount H = 0

end Audit.A3450s23

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s17

structure PaperGraph (n : ℕ) where
  adjacency : Fin n → Fin n → Bool
  symmetric : ∀ u v, adjacency u v = adjacency v u
  irreflexive : ∀ u, adjacency u u = false

def degree (n : ℕ) (G : PaperGraph n) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun v => G.adjacency u v = true)).card

def edgeCount (n : ℕ) (G : PaperGraph n) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n,
    if u < v ∧ G.adjacency u v = true then 1 else 0

def adjacencyMatrix (n : ℕ) (G : PaperGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  fun u v => if G.adjacency u v = true then 1 else 0

def matrixEigenvalue (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, ∑ j, A i j * x j = r * x i

noncomputable def spectralRadius (n : ℕ) (G : PaperGraph n) : ℝ :=
  sSup {r : ℝ | matrixEigenvalue n (adjacencyMatrix n G) r}

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : PaperGraph n) (m : ℕ),
    edgeCount n G = m →
    (Finset.univ.filter (fun u => degree n G u = n - 1)).card = n - 2 →
    (Finset.univ.filter (fun u => degree n G u = n - 2)).card = 2 →
      spectralRadius n G - 2 * (m : ℝ) / (n : ℝ) >
        1 / (2 * (m : ℝ) + 2 * (n : ℝ))

end Audit.A3835s17

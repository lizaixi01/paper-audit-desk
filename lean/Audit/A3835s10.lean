import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s10

open Finset Matrix Classical

/-- Adjacency matrix of a simple graph on `Fin n` (paper: `A`, the adjacency matrix of `G`). -/
noncomputable def adjM {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then 1 else 0

/-- Degree of a vertex `u` in `G` (paper: `d(u)`). -/
noncomputable def degG {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun v => G.Adj u v)).card

/-- Size (number of edges) of `G` (paper: `m`). -/
noncomputable def sizeG {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  G.edgeSet.ncard

/-- Maximum eigenvalue of the adjacency matrix of `G` (paper: `μ(G)`). -/
noncomputable def muG {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup {x : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ (adjM G) *ᵥ v = x • v}

def claim_1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ G : SimpleGraph (Fin n),
    -- Δ(G) - δ(G) ≥ 2
    (∃ u v : Fin n, (degG G v : ℝ) + 2 ≤ (degG G u : ℝ)) →
    let m := sizeG G
    (∑ u : Fin n, ((degG G u : ℝ) - 2 * (m : ℝ) / (n : ℝ)) ^ 2 ≥ 2)
      ∧ 2 > 2 * (m : ℝ) / ((m : ℝ) + (n : ℝ))
              + (n : ℝ) / (4 * ((m : ℝ) + (n : ℝ)) ^ 2)
      ∧ muG G ≥ Real.sqrt ((1 / (n : ℝ)) * ∑ u : Fin n, (degG G u : ℝ) ^ 2)
      ∧ (1 / (n : ℝ)) * ∑ u : Fin n, (degG G u : ℝ) ^ 2
          = (1 / (n : ℝ)) * ∑ u : Fin n,
              ((degG G u : ℝ) - 2 * (m : ℝ) / (n : ℝ)) ^ 2
            + 4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2
      ∧ Real.sqrt ((1 / (n : ℝ)) * ∑ u : Fin n,
              ((degG G u : ℝ) - 2 * (m : ℝ) / (n : ℝ)) ^ 2
            + 4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2)
          > 2 * (m : ℝ) / (n : ℝ) + 1 / (2 * (m : ℝ) + 2 * (n : ℝ))
      ∧ muG G > 2 * (m : ℝ) / (n : ℝ) + 1 / (2 * (m : ℝ) + 2 * (n : ℝ))

end Audit.A3835s10

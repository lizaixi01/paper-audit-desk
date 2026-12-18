import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4299s55

open scoped Classical

/-- Spectral radius (largest real eigenvalue of the adjacency matrix) of G on Fin n. -/
noncomputable def spectralRadius {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup { μ : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ Matrix.mulVec (G.adjMatrix ℝ) v = μ • v }

/-- Maximum vertex degree Δ(G) of G on Fin n. -/
noncomputable def maxDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (fun u : Fin n => G.degree u)

/-- Common neighbors of u and v in G. -/
noncomputable def commonNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    Finset (Fin n) :=
  G.neighborFinset u ∩ G.neighborFinset v

/-- G contains no book B_{k+1} (k + 1 triangles sharing an edge). -/
def NoBook {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ u v : Fin n, G.Adj u v → (commonNeighbors G u v).card ≤ k

/-- G contains no K_{2, l+1} (two distinct vertices with l + 1 common neighbors). -/
def NoK2l {n : ℕ} (G : SimpleGraph (Fin n)) (l : ℕ) : Prop :=
  ∀ u v : Fin n, u ≠ v → (commonNeighbors G u v).card ≤ l

/-- Equality in the printed display (9) of arXiv:math/0612461v2 (p. 7) at vertex u:
with A = Γ(u) and B = V \ (Γ(u) ∪ {u}), all printed quantities are equal:
∑_{v ∈ A} (d(v) - k - 1) = ∑_{v ∈ A} |Γ(v) ∩ B| = ∑_{v ∈ A} |Γ(v) ∩ A| = (n - d(u) - 1) * l. -/
def PrintedEq9 {n : ℕ} (G : SimpleGraph (Fin n)) (k l : ℕ) (u : Fin n) : Prop :=
  let A : Finset (Fin n) := G.neighborFinset u
  let B : Finset (Fin n) := Finset.univ \ (A ∪ {u})
  let t1 : ℤ := ∑ v ∈ A, ((G.degree v : ℤ) - (k : ℤ) - 1)
  let t2 : ℤ := ∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℤ)
  let t3 : ℤ := ∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℤ)
  let t4 : ℤ := ((n - G.degree u - 1 : ℕ) : ℤ) * (l : ℤ)
  t1 = t2 ∧ t2 = t3 ∧ t3 = t4

/-- Step in the proof of Theorem 3 of arXiv:math/0612461v2 (p. 7):
For a connected graph G of order n ≥ 1 with 0 ≤ k ≤ l, no B_{k+1}, and no K_{2, l+1},
if μ(G) = (k - l + 1 + √((k - l + 1)^2 + 4 * l * (n - 1))) / 2 < Δ(G),
then equality holds in the printed (9) for every vertex u ∈ Fin n. -/
def claim_1 : Prop :=
  ∀ (n k l : ℕ), 1 ≤ n → k ≤ l →
    ∀ (G : SimpleGraph (Fin n)),
      G.Connected →
      NoBook G k →
      NoK2l G l →
      spectralRadius G =
        (((k : ℝ) - (l : ℝ) + 1) +
          Real.sqrt ((((k : ℝ) - (l : ℝ) + 1) ^ 2) + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2 →
      spectralRadius G < (maxDegree G : ℝ) →
      ∀ u : Fin n, PrintedEq9 G k l u

end Audit.A4299s55

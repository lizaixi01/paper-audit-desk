import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3770s55

open Matrix SimpleGraph

/-- Adjacency matrix of a simple graph on a finite vertex type. -/
noncomputable def adjMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun i j => @ite ℝ _ (Classical.propDecidable (G.Adj i j)) 1 0

/-- Maximum eigenvalue of the adjacency matrix. -/
noncomputable def mu {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup {x : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧ ∀ i : V, ∑ j : V, adjMatrix G i j * v j = x * v i}

/-- Degree of a vertex. -/
noncomputable def deg {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) : ℕ :=
  {w | G.Adj u w}.ncard

/-- Maximum degree of a graph. -/
noncomputable def maxDeg {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.sup Finset.univ (deg G)

/-- Number of common neighbors of u and v. -/
noncomputable def commonNbrs {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ :=
  {w | G.Adj u w ∧ G.Adj v w}.ncard

/-- G contains no B_{k+1}: no (k+1) triangles sharing an edge. -/
def bookFree {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ u v : V, ¬ (G.Adj u v ∧ k + 1 ≤ commonNbrs G u v)

/-- G contains no K_{2, l+1}. -/
def noK2 {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∀ u v : V, u ≠ v → ¬ (l + 1 ≤ commonNbrs G u v)

def claim_1 : Prop :=
  ∀ (n k l : ℕ) (V : Type) (_ : Fintype V),
    Fintype.card V = n →
    k ≤ l →
    ∀ G : SimpleGraph V,
      G.Connected →
      bookFree G k →
      noK2 G l →
      mu G = ((k : ℝ) - l + 1 + Real.sqrt (((k : ℝ) - l + 1) ^ 2 + 4 * l * (n - 1))) / 2 →
      mu G < (maxDeg G : ℝ) →
      (maxDeg G : ℝ) ^ 2 - (maxDeg G : ℝ) * ((k : ℝ) - l + 1) > l * ((n : ℝ) - 1) ∧
        (∀ u v : V, G.Adj u v → commonNbrs G u v = k) ∧
        ∀ u v : V, ¬ G.Adj u v → u ≠ v → commonNbrs G u v = l

end Audit.A3770s55

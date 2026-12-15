import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s49

open Classical

noncomputable def bookFree {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ u v : Fin n, G.Adj u v →
    ∀ s : Finset (Fin n),
      (∀ w ∈ s, w ≠ u ∧ w ≠ v ∧ G.Adj u w ∧ G.Adj v w) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G.Adj x y) →
      s.card ≤ k

noncomputable def commonNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w => G.Adj u w ∧ G.Adj v w

noncomputable def completeBipartiteFree {n : ℕ} (G : SimpleGraph (Fin n)) (l : ℕ) : Prop :=
  ∀ u v : Fin n, u ≠ v → (commonNeighbors G u v).card ≤ l

noncomputable def adjacencyMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then 1 else 0

noncomputable def eigenvalueSet {n : ℕ} (G : SimpleGraph (Fin n)) : Set ℝ :=
  {x | ∃ w : Fin n → ℝ, w ≠ 0 ∧ Matrix.mulVec (adjacencyMatrix G) w = x • w}

noncomputable def spectralRadius {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup (eigenvalueSet G)

noncomputable def vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w => G.Adj v w).card

noncomputable def maxDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (vertexDegree G)

noncomputable def regularOfDegree {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ v : Fin n, vertexDegree G v = d

noncomputable def claim_1 : Prop :=
  ∀ (n k l : ℕ) (G : SimpleGraph (Fin n)),
    0 < n → 0 ≤ k → k ≤ l →
    bookFree G k →
    completeBipartiteFree G l →
    spectralRadius G ≤
      min (maxDegree G : ℝ)
        (((k : ℝ) - (l : ℝ) + 1 +
          Real.sqrt (((k : ℝ) - (l : ℝ) + 1) ^ 2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2) ∧
    (G.Connected →
      (spectralRadius G =
          min (maxDegree G : ℝ)
            (((k : ℝ) - (l : ℝ) + 1 +
              Real.sqrt (((k : ℝ) - (l : ℝ) + 1) ^ 2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2) ↔
        ((((maxDegree G : ℝ) ^ 2 -
            (maxDegree G : ℝ) * ((k : ℝ) - (l : ℝ) + 1) ≤ (l : ℝ) * ((n : ℝ) - 1)) ∧
          regularOfDegree G (maxDegree G)) ∨
        (((maxDegree G : ℝ) ^ 2 -
            (maxDegree G : ℝ) * ((k : ℝ) - (l : ℝ) + 1) > (l : ℝ) * ((n : ℝ) - 1)) ∧
          ∀ u v : Fin n, u ≠ v →
            (G.Adj u v → (commonNeighbors G u v).card = k) ∧
            (¬ G.Adj u v → (commonNeighbors G u v).card = l)))))

end Audit.A3835s49

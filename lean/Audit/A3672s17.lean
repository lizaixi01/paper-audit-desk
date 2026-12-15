import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s17

open Classical in
noncomputable def adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if G.Adj i j then (1 : ℝ) else 0

noncomputable def graphEnergy {n : ℕ} (G : SimpleGraph (Fin n))
    (h : (adjMatrix G).IsHermitian) : ℝ :=
  ∑ i : Fin n, |h.eigenvalues i|

noncomputable def kmBound1 (n m : ℝ) : ℝ :=
  2 * m / n + Real.sqrt ((n - 1) * (2 * m - (2 * m / n) ^ 2))

noncomputable def kmBound2 (n : ℝ) : ℝ :=
  (n / 2) * (1 + Real.sqrt n)

open Classical in
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (h : (adjMatrix G).IsHermitian),
    (n : ℝ) / 2 ≤ (G.edgeFinset.card : ℝ) →
      graphEnergy G h ≤ kmBound1 n (G.edgeFinset.card : ℝ)
        ∧ kmBound1 n (G.edgeFinset.card : ℝ) ≤ kmBound2 n

end Audit.A3672s17

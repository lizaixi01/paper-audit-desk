import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s6

open Classical in
noncomputable def adjMatrixOf {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  SimpleGraph.adjMatrix ℝ G

noncomputable def spectralRadius {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup (spectrum ℝ (adjMatrixOf G))

noncomputable def spectralRadiusOrder (lam : ℝ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ n : ℕ, m = (n : ℕ∞) ∧
    ∃ G : SimpleGraph (Fin n), spectralRadius G = lam}

def isEquiangularFamily (α : ℝ) {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧
  (∀ i j, i ≠ j → inner ℝ (v i) (v j) = α ∨ inner ℝ (v i) (v j) = -α)

noncomputable def maxEquiangular (α : ℝ) (d : ℕ) : ℕ∞ :=
  sSup {m : ℕ∞ | ∃ N : ℕ, m = (N : ℕ∞) ∧
    ∃ v : Fin N → EuclideanSpace ℝ (Fin d), isEquiangularFamily α v}

def claim_1 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    ∀ d : ℕ, 0 < d →
      (d : ℕ∞) ≤ maxEquiangular α d ∧
      ∀ k : ℕ, spectralRadiusOrder ((1 - α) / (2 * α)) = (k : ℕ∞) →
        (⌊(k : ℝ) * ((d : ℝ) - 1) / ((k : ℝ) - 1)⌋₊ : ℕ∞) ≤ maxEquiangular α d

end Audit.A3522s6

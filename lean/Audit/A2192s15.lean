import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s15

open scoped Classical

noncomputable def adjR {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then 1 else 0

noncomputable def degR {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℝ :=
  ∑ u, adjR G v u

noncomputable def Aalpha {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α • Matrix.diagonal (degR G) + (1 - α) • adjR G

def Aalpha_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) :
    (Aalpha G α).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Aalpha, adjR, Matrix.conjTranspose_apply]
  · have hji : j ≠ i := Ne.symm hij
    simp [Aalpha, adjR, Matrix.conjTranspose_apply, hij, hji, SimpleGraph.adj_comm]

noncomputable def rhoAlpha {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) : ℝ :=
  ⨆ i : Fin n, |(Aalpha_isHermitian G α).eigenvalues i|

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ α : ℝ, 0 < n → 0 ≤ α → α ≤ 1 →
    ((α ≤ 1 / 2 →
        rhoAlpha (SimpleGraph.pathGraph n) α ≥
          2 * α + 2 * (1 - α) * Real.cos (Real.pi / (n : ℝ))) ∧
      (1 / 2 < α →
        rhoAlpha (SimpleGraph.pathGraph n) α ≥
          2 * α + 2 * α * Real.cos (Real.pi / (n : ℝ)) -
            2 * (2 * α - 1) * Real.cos (Real.pi / ((n : ℝ) + 1))) ∧
      (((if α ≤ 1 / 2 then
          rhoAlpha (SimpleGraph.pathGraph n) α =
            2 * α + 2 * (1 - α) * Real.cos (Real.pi / (n : ℝ))
        else
          rhoAlpha (SimpleGraph.pathGraph n) α =
            2 * α + 2 * α * Real.cos (Real.pi / (n : ℝ)) -
              2 * (2 * α - 1) * Real.cos (Real.pi / ((n : ℝ) + 1))) ↔
        α = 1 / 2)))

end Audit.A2192s15

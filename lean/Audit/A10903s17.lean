import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s17

open scoped Classical Matrix.Norms.L2Operator

def rowBound73 {d r : ℕ} (μ : ℝ) (A : Matrix (Fin d) (Fin r) ℝ) : Prop :=
  ∀ i, (∑ a, (A i a) ^ 2) ≤ μ * r

noncomputable def meanRowSq73 {d r : ℕ} (A : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  (∑ i, ∑ a, (A i a) ^ 2) / (d : ℝ)

def goodSample73 {m n : ℕ} (C₂ α ε : ℝ) (E : Finset (Fin m × Fin n)) : Prop :=
  ∀ (r : ℕ) (μ : ℝ) (X : Matrix (Fin m) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ),
    rowBound73 μ X → rowBound73 μ Y →
    let T := meanRowSq73 X + meanRowSq73 Y
    -- [REPAIR] Use the proof's expanded RHS (lines 1700–1701) to include ε = 0
    -- without dividing by √ε. The empty sample then gives zero on both sides.
    (∑ p ∈ E, ((X * S * Y.transpose) p.1 p.2) ^ 2) ≤
      C₂ * ‖S‖ ^ 2 * Real.sqrt α * n * ε * T ^ 2 +
      C₂ * ‖S‖ ^ 2 * α * μ * r * n * Real.sqrt ε * T

def claim_1 : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ m n k : ℕ, 0 < n → n ≤ m → k ≤ m * n →
      let α := (m : ℝ) / n
      let ε := (k : ℝ) / Real.sqrt ((m : ℝ) * n)
      let Ω := (Finset.univ : Finset (Fin m × Fin n)).powersetCard k
      C₁ * Real.log n ≤ ε →
        1 - 1 / (n : ℝ) ^ 5 <
          ((Ω.filter (goodSample73 C₂ α ε)).card : ℝ) / (Ω.card : ℝ)

end Audit.A10903s17

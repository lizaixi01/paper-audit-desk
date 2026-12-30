import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s18

open scoped Matrix

-- K(μ) in lines 1362–1364 applies to arbitrary pairs, including velocities.
def rowBounds81 {m n r : ℕ} (μ : ℝ)
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  (∀ i, ∑ k, (A i k) ^ 2 ≤ μ * (r : ℝ)) ∧
  (∀ j, ∑ k, (B j k) ^ 2 ≤ μ * (r : ℝ))

-- The same scaled SVD gives both X(1) and its derivative H (lines 1623–1635,
-- 1942–1954, 1987–1988). Tangency forces LᵀU = 0 on the active rows.
-- Zero angles contribute no L term to W, X or H.
def geodesicData81 {d r : ℕ} (U W X H : Matrix (Fin d) (Fin r) ℝ) : Prop :=
  Uᵀ * U = (d : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) ∧
  Wᵀ * U = 0 ∧
  ∃ (L : Matrix (Fin d) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ)
    (θ : Fin r → ℝ),
    Lᵀ * L = (d : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) ∧
    Rᵀ * R = 1 ∧
    (∀ k, |θ k| ≤ Real.pi / 2) ∧
    W = L * Matrix.diagonal θ * Rᵀ ∧
    X = U * R * Matrix.diagonal (fun k => Real.cos (θ k)) * Rᵀ +
        L * Matrix.diagonal (fun k => Real.sin (θ k)) * Rᵀ ∧
    H = -(U * R * Matrix.diagonal (fun k => θ k * Real.sin (θ k)) * Rᵀ) +
        L * Matrix.diagonal (fun k => θ k * Real.cos (θ k)) * Rᵀ

-- [REPAIR] Use m rows for X and n for Y as required by X = U + W̄, Y = V + Z̄
-- and the tangent spaces. The introductory description swaps these two dimensions.
def claim_1 : Prop :=
  ∀ (m n r : ℕ) (μ₀ : ℝ)
    (U W X W₁ : Matrix (Fin m) (Fin r) ℝ)
    (V Z Y Z₁ : Matrix (Fin n) (Fin r) ℝ),
    0 < m → 0 < n → 0 < r →
    geodesicData81 U W X W₁ → geodesicData81 V Z Y Z₁ →
    rowBounds81 μ₀ U V → rowBounds81 (4 * μ₀) X Y →
    rowBounds81 ((11 / 2 : ℝ) * Real.pi ^ 2 * μ₀) W₁ Z₁

end Audit.A10903s18

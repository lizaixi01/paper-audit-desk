import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s16

def pairRowBound {m n r : ℕ} (μ : ℝ)
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  (∀ i, (∑ k, (A i k) ^ 2) ≤ μ * (r : ℝ)) ∧
  (∀ j, (∑ k, (B j k) ^ 2) ≤ μ * (r : ℝ))

-- Time-one representative from lines 1618–1635. The minimizing branch
-- (1258–1269, 1987–1988) uses the absolute principal angles as SVD entries.
-- Impose tangency on W: zero-angle columns of L need not be normal to U.
def grassEndpoint {d r : ℕ} (U W X : Matrix (Fin d) (Fin r) ℝ) : Prop :=
  U.transpose * U = (d : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) ∧
  W.transpose * U = 0 ∧
  ∃ (L : Matrix (Fin d) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ)
      (θ : Fin r → ℝ),
    L.transpose * L = (d : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) ∧
    R.transpose * R = 1 ∧
    (∀ k, 0 ≤ θ k ∧ θ k ≤ Real.pi / 2) ∧
    W = L * Matrix.diagonal θ * R.transpose ∧
    X = U * R * Matrix.diagonal (fun k => Real.cos (θ k)) * R.transpose +
      L * Matrix.diagonal (fun k => Real.sin (θ k)) * R.transpose

-- [REPAIR] Lines 1187–1188 swap m and n. Use X = U + W̄ and Y = V + Z̄
-- as in lines 1630–1635, so X has m rows and Y has n rows.
def claim_1 : Prop :=
  ∀ (m n r : ℕ), 0 < r → r ≤ n → n ≤ m →
  ∀ (μ₀ : ℝ) (U W X : Matrix (Fin m) (Fin r) ℝ)
      (V Z Y : Matrix (Fin n) (Fin r) ℝ),
    grassEndpoint U W X → grassEndpoint V Z Y →
    pairRowBound μ₀ U V → pairRowBound (4 * μ₀) X Y →
    pairRowBound (10 * μ₀) (X - U) (Y - V) ∧
    pairRowBound (5 * Real.pi ^ 2 * μ₀ / 2) W Z

end Audit.A10903s16

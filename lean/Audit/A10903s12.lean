import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s12

open Matrix

noncomputable def nearFrob {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j) ^ 2)

noncomputable def nearProj {d r : ℕ} (A B : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  nearFrob (A * Aᵀ - B * Bᵀ) / (Real.sqrt 2 * (d : ℝ))

def claim_1 : Prop :=
  ∀ (m n r : ℕ), 0 < r → r ≤ n → n ≤ m →
  ∀ (U X : Matrix (Fin m) (Fin r) ℝ) (V Y : Matrix (Fin n) (Fin r) ℝ)
    (σ : Fin r → ℝ) (S : Matrix (Fin r) (Fin r) ℝ) (σmin : ℝ),
    Uᵀ * U = (m : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) →
    Xᵀ * X = (m : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) →
    Vᵀ * V = (n : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) →
    Yᵀ * Y = (n : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) →
    0 < σmin → (∀ i, σmin ≤ σ i) →
    let α := (m : ℝ) / (n : ℝ)
    let M := U * diagonal σ * Vᵀ
    let Mhat := X * S * Yᵀ
    let bound := nearFrob (M - Mhat) / (Real.sqrt (2 * α) * (n : ℝ) * σmin)
    nearProj U X ≤ bound ∧ nearProj V Y ≤ bound

end Audit.A10903s12

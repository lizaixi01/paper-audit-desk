import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10858s1

open Matrix
open scoped BigOperators Classical

noncomputable def lassoLoss {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (y : Fin N → ℝ) (t : ℝ) (b : Fin p → ℝ) : ℝ :=
  (1/2) * (∑ i, (y i - ∑ k, X i k * b k)^2) + t * ∑ k, |b k|

noncomputable def residualCor {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (y : Fin N → ℝ) (b : ℝ → Fin p → ℝ) (j : Fin p) (t : ℝ) : ℝ :=
  ∑ i, X i j * (y i - ∑ k, X i k * b t k)

def claim_1 : Prop :=
  ∀ (N p : ℕ) (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ),
    0 < p → p ≤ N → (∀ j, (∑ i, X i j) = 0) → (∑ i, y i) = 0 →
    X.rank = p →
    (let A := (Xᵀ * X)⁻¹
     ∀ i, (∑ j ∈ Finset.univ.erase i, |A i j|) ≤ |A i i|) →
    ∀ b : ℝ → Fin p → ℝ, (∀ t : ℝ, 0 ≤ t →
      ∀ w : Fin p → ℝ, lassoLoss X y t (b t) ≤ lassoLoss X y t w) →
    ∀ j : Fin p, ∀ t : ℝ, 0 ≤ t →
      (∀ u : ℝ, HasDerivWithinAt (residualCor X y b j) u (Set.Ici 0) t → |u| ≤ 1) ∧
      (∀ L : ℝ, IsGreatest (Set.range (fun k : Fin p => |∑ i, X i k * y i|)) L →
        |∑ i, X i j * y i| < 2*t-L → b t j = 0) ∧
      (∀ s : ℝ, t < s → |residualCor X y b j s| < 2*t-s → b t j = 0)

end Audit.A10858s1

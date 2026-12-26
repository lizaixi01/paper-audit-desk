import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9837s3

def claim_1 : Prop :=
  ∀ m n l : ℕ, 0 < m → 0 < n → 0 < l →
  ∀ (A : Fin m → Fin n → ℝ) (w y : Fin l → ℝ),
    (∀ i j, 0 < A i j) → (∀ k, 0 < w k ∧ w k < 1) →
    (∑ k, w k) = 1 → (∀ k, 0 < y k) →
    ∀ h : m ≤ n,
    let z := ∑ k, w k * y k
    let cols := fun t : ℝ => ∏ j,
      Real.Gamma (1 + (∑ i, A i j) * t) / ∏ i, Real.Gamma (1 + A i j*t)
    let rows := fun t : ℝ => ∏ i,
      Real.Gamma (1 + (∑ j, A i j) * t) / ∏ b : Fin m, Real.Gamma (1 + A i (Fin.castLE h b)*t)
    cols z / (∏ k, (cols (y k)) ^ (w k)) ≤
      (∏ k, (rows (y k)) ^ (w k)) / rows z

end Audit.A9837s3

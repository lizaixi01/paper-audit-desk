import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9837s2

def claim_1 : Prop :=
  ∀ m n l : ℕ, 0 < m → 0 < n → 0 < l →
  ∀ (A : Fin m → Fin n → ℝ) (w y : Fin l → ℝ),
    (∀ i j, 0 < A i j) → (∀ k, 0 < w k ∧ w k < 1) →
    (∑ k, w k) = 1 → (∀ k, 0 < y k) →
    let z := ∑ k, w k * y k
    let rows := fun t : ℝ => ∏ i,
      (∏ j, Real.Gamma (A i j*t)) / Real.Gamma (∑ j, A i j*t)
    let cols := fun t : ℝ => ∏ j,
      (∏ i, Real.Gamma (A i j*t)) / Real.Gamma (∑ i, A i j*t)
    let D := 2*m*n-m-n
    let P := (∏ i, (∑ j, A i j) / ∏ j, A i j) * (∏ j, (∑ i, A i j) / ∏ i, A i j)
    let Q := (∏ i, (∏ j, A i j) / ∑ j, A i j) * (∏ j, (∏ i, A i j) / ∑ i, A i j)
    rows z / (∏ k, (rows (y k)) ^ (w k)) * (cols z / ∏ k, (cols (y k)) ^ (w k)) ≥
      (∏ k, (y k) ^ ((D : ℝ) * w k)) / (z ^ D) * P * (∏ k, Q ^ (w k))

end Audit.A9837s2

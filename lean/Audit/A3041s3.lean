import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3041s3

noncomputable def bCount (k : ℕ) (πrank : List (Fin k ⊕ Fin k) → WithTop ℕ) (m : WithTop ℕ) (t : ℕ) : ℝ :=
  (Nat.card { w : List (Fin k ⊕ Fin k) // w.length = t ∧ πrank w = m } : ℝ)
def claim_1 : Prop :=
  ∀ (k : ℕ) (πrank : List (Fin k ⊕ Fin k) → WithTop ℕ), 2 ≤ k →
    Filter.Tendsto (fun t : ℕ => (bCount k πrank 0 t) ^ ((t : ℝ)⁻¹))
      (Filter.atTop ⊓ Filter.principal { t : ℕ | Even t })
      (nhds (2 * Real.sqrt (2 * (k : ℝ) - 1))) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ k →
      Filter.Tendsto (fun t : ℕ => (bCount k πrank (m : WithTop ℕ) t) ^ ((t : ℝ)⁻¹))
        Filter.atTop
        (nhds (if 2 * (m : ℝ) - 1 ≤ Real.sqrt (2 * (k : ℝ) - 1)
          then 2 * Real.sqrt (2 * (k : ℝ) - 1)
          else 2 * (m : ℝ) - 1 + (2 * (k : ℝ) - 1) / (2 * (m : ℝ) - 1)))) ∧
    Filter.Tendsto (fun t : ℕ => (bCount k πrank ⊤ t) ^ ((t : ℝ)⁻¹))
      Filter.atTop
      (nhds (2 * (k : ℝ) - 2 + 2 / (2 * (k : ℝ) - 3)))

end Audit.A3041s3

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s17

open Filter Topology

noncomputable def liouvilleFn (n : ℕ) : ℝ := (-1 : ℝ) ^ (n.factorization).sum (fun _ e => e)

def claim_1 : Prop :=
  ∀ a₁ a₂ : ℕ, ∀ b₁ b₂ : ℤ,
    a₁ ≥ 1 → a₂ ≥ 1 → a₁ * b₂ - a₂ * b₁ ≠ 0 →
    ∀ ω : ℝ → ℝ,
      (∀ x : ℝ, x ≥ 1 → 1 ≤ ω x ∧ ω x ≤ x) →
      Tendsto ω atTop atTop →
      ∀ ε : ℝ, ε > 0 →
      ∃ X : ℝ, ∀ x : ℝ, x ≥ X →
        |∑ n ∈ Finset.Ioc ⌊x / ω x⌋₊ ⌊x⌋₊,
          (liouvilleFn (a₁ * n + b₁).toNat * liouvilleFn (a₂ * n + b₂).toNat : ℝ) / (n : ℝ)|
        ≤ ε * Real.log (ω x)

end Audit.A3478s17

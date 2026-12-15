import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3109s15

/-- Generalized exponential function $\exp_r(x) = (1+rx)^{1/r}$. -/
noncomputable def expg (r x : ℝ) : ℝ := (1 + r * x) ^ (1 / r)

noncomputable def claim_1 : Prop :=
  ∀ (v r₁ r₂ m m' M' M a b : ℝ),
    0 ≤ v → v ≤ 1 →
    -1 ≤ r₁ → r₁ < 0 →
    0 < r₂ → r₂ ≤ 1 →
    0 < m → m ≤ m' → m' < M' → M' ≤ M →
    ((m ≤ a ∧ a ≤ m' ∧ M' ≤ b ∧ b ≤ M) ∨
     (m ≤ b ∧ b ≤ m' ∧ M' ≤ a ∧ a ≤ M)) →
    let h := M / m
    let h' := M' / m'
    expg r₁ ((v * (1 - v) / 2) * ((h - 1) / h) ^ 2) * a ^ (1 - v) * b ^ v
      ≤ (1 - v) * a + v * b ∧
    (1 - v) * a + v * b
      ≤ expg r₂ ((v * (1 - v) / 2) * (h' - 1) ^ 2) * a ^ (1 - v) * b ^ v

end Audit.A3109s15

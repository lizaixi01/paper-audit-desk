import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s11

def claim_1 : Prop :=
  ∀ (μ1 μ2 δcal δcost fp1 fn1 fp2 fn2 eps1 eps2 : ℝ)
    (a1 b1 a2 b2 a1p b1p a2p b2p : ℝ) (D : ℕ) (M : ℝ),
    0 ≤ μ1 → μ1 ≤ 1 → 0 ≤ μ2 → μ2 ≤ 1 →
    0 ≤ a1 → 0 ≤ b1 → 0 ≤ a2 → 0 ≤ b2 →
    0 ≤ a1p → 0 ≤ b1p → 0 ≤ a2p → 0 ≤ b2p →
    (a1 ≠ 0 ∨ b1 ≠ 0) → (a2 ≠ 0 ∨ b2 ≠ 0) →
    (a1p ≠ 0 ∨ b1p ≠ 0) → (a2p ≠ 0 ∨ b2p ≠ 0) →
    ¬ (a1 = a1p ∧ b1 = b1p ∧ a2 = a2p ∧ b2 = b2p) →
    eps1 = δcal → eps2 = δcal →
    |(a1 * fp1 + b1 * fn1) - (a2 * fp2 + b2 * fn2)| ≤ δcost →
    |(a1p * fp1 + b1p * fn1) - (a2p * fp2 + b2p * fn2)| ≤ δcost →
    (D : ℝ) ≠ 0 →
    (∀ e ∈ ([1, -(μ1 / (1 - μ1)), 0, 0,
      0, 0, 1, -(μ2 / (1 - μ2)),
      a1, b1, -a2, -b2,
      a1p, b1p, -a2p, -b2p] : List ℝ),
      e ≤ M ∧ ∃ n : ℤ, e = (n : ℝ) / (D : ℝ)) →
    ∃ L : ℝ,
      fp1 ≤ L * max (max (2 * δcal / (1 - μ1)) (2 * δcal / (1 - μ2))) δcost ∧
      fn1 ≤ L * max (max (2 * δcal / (1 - μ1)) (2 * δcal / (1 - μ2))) δcost ∧
      fp2 ≤ L * max (max (2 * δcal / (1 - μ1)) (2 * δcal / (1 - μ2))) δcost ∧
      fn2 ≤ L * max (max (2 * δcal / (1 - μ1)) (2 * δcal / (1 - μ2))) δcost

end Audit.A3066s11

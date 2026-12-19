import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7508

noncomputable def binProb (m : ℕ) (α K : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), if K * (m : ℝ) * α ≤ (k : ℝ) then
    (m.choose k : ℝ) * α ^ k * (1 - α) ^ (m - k) else 0

def claim_5 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ K : ℝ, 1 + ε < K → ∀ m : ℕ, 1 ≤ m → ∀ α : ℝ, 0 < α → α ≤ 1 →
      binProb m α K <
        min ((Real.exp 1 / K) ^ (K * (m : ℝ) * α))
          (Real.exp (-C * ε ^ 2 * K * (m : ℝ) * α))

end Audit.A7508

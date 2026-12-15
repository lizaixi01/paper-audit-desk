import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s14

noncomputable def harmonicNumber (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, ((i : ℝ) + 1)⁻¹

noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (ε γ : ℝ) (ℓ spread S : ℝ → ℝ) (cr : ℝ → ℝ),
    0 < k →
    0 < γ →
    0 ≤ ε →
    (∀ m, 0 ≤ m → spread m ≤ S m) →
    ConcaveOn ℝ Set.univ S →
    cr ε ≤ 2 * min (1 + ((1 + γ) / γ) * S ε) (min (γ * harmonicNumber k) (k : ℝ))

end Audit.A3492s14

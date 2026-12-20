import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8942

def claim_1 : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    let R : ℝ := Real.sqrt (1 / Real.pi) * (Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((d : ℝ)⁻¹)
    (1 / 5 : ℝ) * Real.sqrt d ≤ R ∧ R ≤ (1 / 2 : ℝ) * Real.sqrt d

def claim_2 : Prop :=
  ∀ L δ R : ℝ, 0 < L → 0 < δ → 0 < R →
    ∀ f : ℝ → ℝ, (∃ c : ℝ, ∀ x : ℝ, R < |x| → f x = c) →
      ∃ m : ℕ, ∃ a : ℝ, ∃ α β : Fin m → ℝ,
        (m : ℝ) ≤ 3 * R * L / δ ∧
        (∀ x : ℝ, |(a + ∑ i : Fin m, α i * max 0 (x - β i)) - f x| ≤ δ) ∧
        (∀ x y : ℝ, |(a + ∑ i : Fin m, α i * max 0 (x - β i)) -
          (a + ∑ i : Fin m, α i * max 0 (y - β i))| ≤ L * |x - y|) ∧
        (∀ i : Fin m, |α i| ≤ 2 * L)

end Audit.A8942

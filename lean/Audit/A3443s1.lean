import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s1

open Classical in
noncomputable def quadChar (F : Type) [Field F] (c : F) : ℂ :=
  if c = 0 then 0 else if IsSquare c then 1 else -1

open Classical in
noncomputable def gaussSumQuad (F : Type) [Field F] [Fintype F] (χ : F → ℂ) : ℂ :=
  ∑ c : Fˣ, quadChar F (c : F) * χ (c : F)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) →
    ∀ (χ : F → ℂ), (∀ x y, χ (x + y) = χ x * χ y) → (∃ x, χ x ≠ 1) →
    ∀ (a₂ a₁ a₀ : F), a₂ ≠ 0 →
      (∑ c : F, χ (a₂ * c ^ 2 + a₁ * c + a₀)) =
        χ (a₀ - a₁ ^ 2 * (4 * a₂)⁻¹) * quadChar F a₂ * gaussSumQuad F χ

end Audit.A3443s1

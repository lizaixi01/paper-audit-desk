import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s7

noncomputable abbrev polyIdeal (m : ℕ) : Ideal (Polynomial (ZMod 4)) :=
  Ideal.span {(Polynomial.X : Polynomial (ZMod 4)) ^ m - 1}

abbrev polyQuot (m : ℕ) : Type :=
  Polynomial (ZMod 4) ⧸ polyIdeal m

def claim_1 : Prop :=
  ∀ (r s t₁ t₂ : ℕ) (f₁ g₁ h₁ : Polynomial (ZMod 4)),
    Odd r → Odd s →
    g₁ ∣ f₁ → f₁ ∣ (Polynomial.X : Polynomial (ZMod 4)) ^ r - 1 →
    f₁.natDegree = t₁ → g₁.natDegree = t₂ →
    f₁ * h₁ = (Polynomial.X : Polynomial (ZMod 4)) ^ r - 1 →
    let gen₁ : polyQuot r × polyQuot s :=
      (Ideal.Quotient.mk (polyIdeal r) (f₁ + 2 * g₁), 0)
    let gen₂ : polyQuot r × polyQuot s :=
      (Ideal.Quotient.mk (polyIdeal r) (2 * h₁ * g₁), 0)
    let C : Submodule (Polynomial (ZMod 4)) (polyQuot r × polyQuot s) :=
      Submodule.span (Polynomial (ZMod 4)) {gen₁}
    let S₁ : Set (polyQuot r × polyQuot s) :=
      { v | ∃ i < r - t₁, v = (Polynomial.X : Polynomial (ZMod 4)) ^ i • gen₁ }
    let S₂ : Set (polyQuot r × polyQuot s) :=
      { v | ∃ i < t₁ - t₂, v = (Polynomial.X : Polynomial (ZMod 4)) ^ i • gen₂ }
    let C' : Submodule (Polynomial (ZMod 4)) (polyQuot r) :=
      Submodule.span (Polynomial (ZMod 4))
        {Ideal.Quotient.mk (polyIdeal r) (f₁ + 2 * g₁)}
    (Submodule.span (ZMod 4) (S₁ ∪ S₂) = C.restrictScalars (ZMod 4) ∧
      ∀ v ∈ S₁ ∪ S₂, v ∉ Submodule.span (ZMod 4) ((S₁ ∪ S₂) \ {v})) ∧
    Nonempty (C ≃ₗ[Polynomial (ZMod 4)] C') ∧
    Nat.card C = 4 ^ (r - t₁) * 2 ^ (t₁ - t₂)

end Audit.A2504s7

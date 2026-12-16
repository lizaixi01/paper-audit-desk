import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2807s4

def braidedBracket {k : Type} {A : Type} [Field k] [Ring A] [Algebra k A] {θ : ℕ}
    (χ : (Fin θ → ℤ) → (Fin θ → ℤ) → k) (dx dy : Fin θ → ℤ) (x y : A) : A :=
  x * y - χ dx dy • (y * x)

def alphaVec (θ : ℕ) (p : Fin θ) : Fin θ → ℤ :=
  fun i => if i = p then 1 else 0

def natToIntVec {θ : ℕ} (v : Fin θ → ℕ) : Fin θ → ℤ :=
  fun i => (v i : ℤ)

def claim_1 : Prop :=
  ∀ {k : Type} [Field k] {θ : ℕ} (p : Fin θ)
    (χ : (Fin θ → ℤ) → (Fin θ → ℤ) → k)
    (_hχ_ne : ∀ a b, χ a b ≠ 0)
    (_hχ_add_left : ∀ a b c, χ (a + b) c = χ a c * χ b c)
    (_hχ_add_right : ∀ a b c, χ a (b + c) = χ a b * χ a c)
    {U : Type} [Ring U] [Algebra k U]
    (U_deg : (Fin θ → ℤ) → Submodule k U)
    (_h_one : (1 : U) ∈ U_deg 0)
    (_h_mul : ∀ d₁ d₂ x y, x ∈ U_deg d₁ → y ∈ U_deg d₂ → x * y ∈ U_deg (d₁ + d₂))
    (_h_decomp : ∀ x : U, ∃ f : (Fin θ → ℤ) →₀ U,
      (∀ d, f d ∈ U_deg d) ∧ x = f.sum (fun _ v => v))
    (E_p : U) (_hEp : E_p ∈ U_deg (alphaVec θ p))
    {Q : Type} [Ring Q] [Algebra k Q]
    (π : U →ₐ[k] Q)
    (_hπ_surj : Function.Surjective π)
    (_hI_graded : ∀ x : U, π x = 0 → ∃ f : (Fin θ → ℤ) →₀ U,
      (∀ d, f d ∈ U_deg d ∧ π (f d) = 0) ∧ x = f.sum (fun _ v => v))
    (β γ : Fin θ → ℕ)
    (Y Z : Q)
    (_hY_hom : ∃ y ∈ U_deg (natToIntVec β), π y = Y)
    (_hZ_hom : ∃ z ∈ U_deg (natToIntVec γ), π z = Z)
    (_h_ad_Y : braidedBracket χ (alphaVec θ p) (natToIntVec β) (π E_p) Y = 0),
    let adZ := braidedBracket χ (alphaVec θ p) (natToIntVec γ) (π E_p) Z
    braidedBracket χ (alphaVec θ p + natToIntVec γ) (natToIntVec β) adZ Y =
      braidedBracket χ (alphaVec θ p) (natToIntVec γ + natToIntVec β)
        (π E_p) (braidedBracket χ (natToIntVec γ) (natToIntVec β) Z Y) ∧
    (χ (alphaVec θ p) (natToIntVec β) * χ (natToIntVec β) (alphaVec θ p) = 1 →
      χ (alphaVec θ p) (natToIntVec β) •
        braidedBracket χ (natToIntVec β) (alphaVec θ p + natToIntVec γ) Y adZ =
        braidedBracket χ (alphaVec θ p) (natToIntVec β + natToIntVec γ)
          (π E_p) (braidedBracket χ (natToIntVec β) (natToIntVec γ) Y Z))

end Audit.A2807s4

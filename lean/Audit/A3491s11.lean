import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s11

def BohrSet {N : ℕ} (Γ : Finset (AddChar (ZMod N) ℂ))
    (ρ : AddChar (ZMod N) ℂ → ℝ) : Set (ZMod N) :=
  {x | ∀ γ ∈ Γ, ‖γ x - 1‖ < ρ γ}

def shrinkBohr {N : ℕ} (Γ : Finset (AddChar (ZMod N) ℂ))
    (ρ : AddChar (ZMod N) ℂ → ℝ) (lam : ℝ) : Set (ZMod N) :=
  BohrSet Γ (fun γ => lam * ρ γ)

def Regular {N : ℕ} (Γ : Finset (AddChar (ZMod N) ℂ))
    (ρ : AddChar (ZMod N) ℂ → ℝ) : Prop :=
  ∀ κ : ℝ, |κ| ≤ ((2 : ℝ) ^ (-6 : ℤ)) * (Γ.card : ℝ)⁻¹ →
    |((BohrSet Γ (fun γ => (1 + κ) * ρ γ)).ncard : ℝ) -
      (BohrSet Γ ρ).ncard| ≤
      ((2 : ℝ) ^ (6 : ℤ)) * (Γ.card : ℝ) * |κ| * (BohrSet Γ ρ).ncard

def claim_1 : Prop :=
  ∀ {N : ℕ} (Γ : Finset (AddChar (ZMod N) ℂ))
    (ρ : AddChar (ZMod N) ℂ → ℝ),
    (∀ γ, ρ γ ∈ Set.Icc (0 : ℝ) 2) →
    ∃ lam : ℝ, lam ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
      Regular Γ (fun γ => lam * ρ γ)

end Audit.A3491s11

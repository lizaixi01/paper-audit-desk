import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s7

def delta (n : ℕ) (p : Equiv.Perm (Fin n)) : ℚ :=
  if p = 1 then 1 else 0

def claim_1 : Prop :=
  ∀ n : ℕ,
    (1 / (6 * (Nat.factorial n : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n),
          ∑ σ₂ : Equiv.Perm (Fin n),
            ∑ σ₃ : Equiv.Perm (Fin n),
              delta n (γ⁻¹ * σ₂ * γ * σ₂⁻¹) *
                delta n (γ⁻¹ * σ₃ * γ * σ₃⁻¹) +
      (1 / (2 * (Nat.factorial n : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n),
          ∑ σ : Equiv.Perm (Fin n),
            delta n (γ ^ 2 * σ * γ⁻¹ ^ 2 * σ⁻¹) +
      (1 / (3 * (Nat.factorial n : ℚ))) *
        ∑ γ : Equiv.Perm (Fin n),
          ∑ σ : Equiv.Perm (Fin n),
            delta n (γ ^ 3 * σ ^ 3) = 0

end Audit.A3132s7

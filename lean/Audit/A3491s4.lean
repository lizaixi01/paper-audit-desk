import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s4

def IsChar (N : ℕ) (γ : ZMod N → ℂ) : Prop :=
  γ 0 = 1 ∧ ∀ x y : ZMod N, γ (x + y) = γ x * γ y

def BohrSetOf (N : ℕ) (Γ : Set (ZMod N → ℂ)) (ρ : (ZMod N → ℂ) → ℝ) : Set (ZMod N) :=
  {n | ∀ γ ∈ Γ, ‖γ n - 1‖ < ρ γ}

def claim_1 : Prop :=
  ∀ (N : ℕ), Nat.Prime N →
    ∀ (Γ : Set (ZMod N → ℂ)) (ρ : (ZMod N → ℂ) → ℝ),
      (∀ γ ∈ Γ, IsChar N γ ∧ 0 ≤ ρ γ ∧ ρ γ ≤ 2) →
        ∀ c : (ZMod N)ˣ,
          ∃ (Γ' : Set (ZMod N → ℂ)) (ρ' : (ZMod N → ℂ) → ℝ),
            (fun n => (c : ZMod N) * n) '' BohrSetOf N Γ ρ = BohrSetOf N Γ' ρ' ∧
            (∀ γ ∈ Γ,
              IsChar N (fun n => γ ((c : ZMod N) * n)) ∧
              ρ' (fun n => γ ((c : ZMod N) * n)) = ρ γ) ∧
            (∀ δ ∈ Γ', IsChar N δ ∧ 0 ≤ ρ' δ ∧ ρ' δ ≤ 2) ∧
            Set.ncard Γ' = Set.ncard Γ ∧
            ∀ t : ℝ, 0 < t →
              (fun n => (c : ZMod N) * n) '' BohrSetOf N Γ (fun γ => t * ρ γ) =
                BohrSetOf N Γ' (fun δ => t * ρ' δ)

end Audit.A3491s4

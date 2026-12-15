import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s8

noncomputable def bohrSet (N : ℕ) (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : AddChar (ZMod N) ℂ → ℝ) : Set (ZMod N) :=
  { n | ∀ γ ∈ Γ, ‖γ n - 1‖ < ρ γ }

noncomputable def meetFun (N : ℕ) (Γ Γ' : Finset (AddChar (ZMod N) ℂ)) (ρ ρ' : AddChar (ZMod N) ℂ → ℝ) : AddChar (ZMod N) ℂ → ℝ :=
  fun γ => if γ ∈ Γ ∧ γ ∉ Γ' then ρ γ else if γ ∈ Γ' ∧ γ ∉ Γ then ρ' γ else min (ρ γ) (ρ' γ)

noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) [Fact (Nat.Prime N)] (Γ Γ' : Finset (AddChar (ZMod N) ℂ))
    (ρ ρ' : AddChar (ZMod N) ℂ → ℝ),
    (∀ γ ∈ Γ, 0 ≤ ρ γ ∧ ρ γ ≤ 2) →
    (∀ γ ∈ Γ', 0 ≤ ρ' γ ∧ ρ' γ ≤ 2) →
    (∏ γ ∈ Γ', (ρ' γ / 4)) * ((bohrSet N Γ ρ).ncard : ℝ) ≤
      ((bohrSet N (Γ ∪ Γ') (meetFun N Γ Γ' ρ ρ')).ncard : ℝ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (Γ₀ : Finset (AddChar (ZMod N) ℂ))
      (ρ₀ : AddChar (ZMod N) ℂ → ℝ) (lam : ℝ),
      Γ₀.card = d → (∀ γ ∈ Γ₀, 0 ≤ ρ₀ γ ∧ ρ₀ γ ≤ 2) → 0 < lam → lam ≤ 1 →
      (lam ^ (C * d)) * ((bohrSet N Γ₀ ρ₀).ncard : ℝ) ≤
        ((bohrSet N Γ₀ (fun γ => lam * ρ₀ γ)).ncard : ℝ)

end Audit.A3491s8

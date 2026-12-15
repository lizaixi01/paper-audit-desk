import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s8

noncomputable def BohrSet {N : ℕ} [NeZero N] (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : AddChar (ZMod N) ℂ → ℝ) : Finset (ZMod N) :=
  Finset.univ.filter (fun n => ∀ γ ∈ Γ, ‖γ n - 1‖ < ρ γ)

noncomputable def wedgeRho {N : ℕ} (Γ Γ' : Finset (AddChar (ZMod N) ℂ)) (ρ ρ' : AddChar (ZMod N) ℂ → ℝ) : AddChar (ZMod N) ℂ → ℝ :=
  fun γ => if γ ∈ Γ ∧ γ ∉ Γ' then ρ γ else if γ ∈ Γ' ∧ γ ∉ Γ then ρ' γ else if γ ∈ Γ ∧ γ ∈ Γ' then min (ρ γ) (ρ' γ) else 0

def claim_1 : Prop :=
  ∀ (N : ℕ) [NeZero N], Nat.Prime N →
  ∀ (Γ Γ' : Finset (AddChar (ZMod N) ℂ)) (ρ ρ' : AddChar (ZMod N) ℂ → ℝ),
    (∀ γ ∈ Γ, 0 ≤ ρ γ ∧ ρ γ ≤ 2) →
    (∀ γ ∈ Γ', 0 ≤ ρ' γ ∧ ρ' γ ≤ 2) →
    (((BohrSet (Γ ∪ Γ') (wedgeRho Γ Γ' ρ ρ')).card : ℝ) ≥ (∏ γ ∈ Γ', (ρ' γ / 4)) * ((BohrSet Γ ρ).card : ℝ) ∧
    ∀ (lam : ℝ), 0 < lam → lam ≤ 1 →
      ∃ C : ℕ, ((BohrSet Γ (fun γ => lam * ρ γ)).card : ℝ) ≥ lam ^ (C * Γ.card) * ((BohrSet Γ ρ).card : ℝ))

end Audit.A3491s8

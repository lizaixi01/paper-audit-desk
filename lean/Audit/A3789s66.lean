import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s66

set_option maxHeartbeats 100000 in
def rhoStep (ρ ρ' : ℕ →₀ ℚ) : Prop :=
  (∀ i, 0 ≤ ρ i) ∧
  ∃ h : (ρ.support.erase 0).Nonempty,
    let δ := (ρ.support.erase 0).min' h
    let Δ := (ρ.support.erase 0).max' h
    (((δ : ℚ) * ρ δ ≤ (Δ : ℚ) * ρ Δ ∧
      ρ' = ρ - (ρ δ) • Finsupp.single δ (1 : ℚ) - (((δ : ℚ) / (Δ : ℚ)) * ρ δ) • Finsupp.single Δ (1 : ℚ)) ∨
     ((Δ : ℚ) * ρ Δ ≤ (δ : ℚ) * ρ δ ∧
      ρ' = ρ - (((Δ : ℚ) / (δ : ℚ)) * ρ Δ) • Finsupp.single δ (1 : ℚ) - (ρ Δ) • Finsupp.single Δ (1 : ℚ)))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  (∀ ρ ρ' : ℕ →₀ ℚ, rhoStep ρ ρ' → ρ'.support ⊂ ρ.support) ∧
  (∀ ρ : ℕ →₀ ℚ, (∀ i, 0 ≤ ρ i) →
    ∃ ρ₀ : ℕ →₀ ℚ, Relation.ReflTransGen (fun r s => rhoStep r s ∧ ∀ i, 0 ≤ s i) ρ ρ₀ ∧ ρ₀.support.erase 0 = ∅)

end Audit.A3789s66

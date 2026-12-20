import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8808s5

def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] (γ : ℕ)
    (H₀ : Set (Set X))
    (H : Fin (γ + 1) → Set (Set X))
    (Wᵢ : Fin γ → Set X)
    (Uᵢ : Fin γ → Set (Set X)),
    H 0 = H₀ →
    (H (Fin.last γ) = ∅ ∨ H (Fin.last γ) = {∅}) →
    (∀ S ∈ H₀,
      (∃ i : Fin γ, ∃ U : Set X, U ∈ Uᵢ i ∧ U ⊆ S) ∨
      (∃ T : Set X, T ∈ H (Fin.last γ) ∧ T ⊆ S)) →
    (∀ T ∈ H (Fin.last γ), T = ∅ →
      ∃ S ∈ H₀, S ⊆ ⋃ i : Fin γ, Wᵢ i) →
    (∃ S ∈ H₀, S ⊆ ⋃ i : Fin γ, Wᵢ i) ∨
    (∀ S ∈ H₀, ∃ i : Fin γ, ∃ U : Set X, U ∈ Uᵢ i ∧ U ⊆ S)

end Audit.A8808s5

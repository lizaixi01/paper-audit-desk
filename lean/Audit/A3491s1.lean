import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s1

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def charSum (s : Finset (AddChar G ℂ)) : AddChar G ℂ :=
  ∑ γ ∈ s, γ

open Classical in
noncomputable def IsDissoc (Γ Δ : Finset (AddChar G ℂ)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x : AddChar G ℂ,
    (((Δ.powerset ×ˢ Δ.powerset).filter
      (fun p => Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).card = k ∧
        charSum p.1 - charSum p.2 ∈ Γ.image (· + x))).card ≤ 2 ^ k)

noncomputable def HasDim (Γ : Finset (AddChar G ℂ)) (S : Finset (AddChar G ℂ)) (d : ℕ) : Prop :=
  ∃ D : Finset (AddChar G ℂ), D ⊆ S ∧ IsDissoc Γ D ∧ D.card = d ∧
    ∀ D' : Finset (AddChar G ℂ), D' ⊆ S → IsDissoc Γ D' → D'.card ≤ d

open Classical in
noncomputable def restrEnergy (t₁ t₂ : ℕ) (S Γ : Finset (AddChar G ℂ)) : ℕ :=
  (((S.powerset ×ˢ S.powerset).filter
    (fun p => p.1.card = t₁ ∧ p.2.card = t₂ ∧ Disjoint p.1 p.2 ∧
      charSum p.1 - charSum p.2 ∈ Γ)).card)

def claim_1 : Prop :=
  ∀ (G : Type*) [AddCommGroup G] [Fintype G]
    (S Γ : Finset (AddChar G ℂ)) (k : ℕ),
    HasDim Γ S (S.card - k) →
    ∀ m t₁ t₂ : ℕ, t₁ ≤ m → t₂ ≤ m →
      restrEnergy t₁ t₂ S Γ ≤ 4 ^ (k + m)

end Audit.A3491s1

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s5

def inTernarySpan {H : Type} [AddCommGroup H] (Λ : Finset H) (t : H) : Prop :=
  ∃ e : H → ℤ, (∀ x ∈ Λ, e x = -1 ∨ e x = 0 ∨ e x = 1) ∧
    (∀ x ∉ Λ, e x = 0) ∧ t = ∑ x ∈ Λ, (e x) • x

def coveredBy {H : Type} [AddCommGroup H] (S Γ : Finset H) (d : ℕ) : Prop :=
  ∃ Λ : Finset H, Λ.card ≤ d ∧ ∀ s ∈ S, ∃ g₁ ∈ Γ, ∃ g₂ ∈ Γ, ∃ t : H,
    inTernarySpan Λ t ∧ s = g₁ - g₂ + t

def dissociated {H : Type} [AddCommGroup H] [DecidableEq H] (Γ Δ : Finset H) : Prop := by
  classical
  exact ∀ k : ℕ, 1 ≤ k → ∀ lam : H,
    (Finset.filter
      (fun p : Finset H × Finset H =>
        Disjoint p.1 p.2 ∧ p.1 ⊆ Δ ∧ p.2 ⊆ Δ ∧ (p.1 ∪ p.2).card = k ∧
          ((∑ γ ∈ p.1, γ) - (∑ γ ∈ p.2, γ) - lam) ∈ Γ)
      (Δ.powerset ×ˢ Δ.powerset)).card ≤ 2 ^ k

def hasGammaDimension {H : Type} [AddCommGroup H] [DecidableEq H]
    (Γ Δ : Finset H) (r : ℕ) : Prop :=
  (∀ D : Finset H, D ⊆ Δ → dissociated Γ D → D.card ≤ r) ∧
    ∃ D : Finset H, D ⊆ Δ ∧ dissociated Γ D ∧ D.card = r

def symmetricSet {H : Type} [AddCommGroup H] (Γ : Finset H) : Prop :=
  ∀ γ : H, γ ∈ Γ → -γ ∈ Γ

def claim_1 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H]
    (Γ Δ : Finset H) (r : ℕ),
    symmetricSet Γ → hasGammaDimension Γ Δ r →
    ∃ L0 L1 : Finset H,
      L0 ∪ L1 = Finset.univ ∧ Disjoint L0 L1 ∧ coveredBy L0 Γ (2 * r) ∧
        ∀ γ ∈ L1, hasGammaDimension Γ (insert γ Δ) (r + 1)

end Audit.A3491s5

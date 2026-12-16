import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s1

def IsGammaDissociated {H : Type*} [AddCommGroup H] [DecidableEq H] (Gamma Delta : Finset H) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ lam : H,
    Nat.card { p : Finset H × Finset H //
      p.1 ⊆ Delta ∧ p.2 ⊆ Delta ∧ Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).card = k ∧
      ∃ γ ∈ Gamma, (∑ x ∈ p.1, x) - (∑ x ∈ p.2, x) = γ + lam } ≤ 2 ^ k

def HasGammaDimension {H : Type*} [AddCommGroup H] [DecidableEq H] (Gamma S : Finset H) (d : ℕ) : Prop :=
  (∃ Delta ⊆ S, IsGammaDissociated Gamma Delta ∧ Delta.card = d) ∧
  ∀ Delta ⊆ S, IsGammaDissociated Gamma Delta → Delta.card ≤ d

def Esharp {H : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H] (Gamma S : Finset H) (t1 t2 : ℕ) : ℝ :=
  ∑ Delta1 ∈ Finset.univ.powersetCard t1,
    ∑ Delta2 ∈ Finset.univ.powersetCard t2,
      if Disjoint Delta1 Delta2 then
        (∏ γ ∈ Delta1 ∪ Delta2, if γ ∈ S then (1 : ℝ) else 0) *
        (if (∑ x ∈ Delta1, x) - (∑ x ∈ Delta2, x) ∈ Gamma then (1 : ℝ) else 0)
      else 0

def claim_1 : Prop :=
  ∀ {H : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]
    (Gamma S : Finset H) (k : ℕ),
    HasGammaDimension Gamma S (S.card - k) →
    ∀ m t1 t2 : ℕ, t1 ≤ m → t2 ≤ m → Esharp Gamma S t1 t2 ≤ (4 : ℝ) ^ (k + m)

end Audit.A3491s1

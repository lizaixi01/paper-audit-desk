import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s2

def inBall {G : Type*} [Group G] (S : Finset G) (R : ℝ) (g : G) : Prop :=
  ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.prod = g ∧ (l.length : ℝ) ≤ R

def ballSet {G : Type*} [Group G] (S : Finset G) (R : ℝ) : Set G :=
  {g | inBall S R g}

def prodSet {G : Type*} [Group G] (A B : Set G) : Set G :=
  {g | ∃ a ∈ A, ∃ b ∈ B, a * b = g}

def claim_1 : Prop :=
  ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧
    ∀ (G : Type*) [Group G] (S : Finset G) (d κ R₀ : ℝ),
      d ≥ 1 → 0 < κ → κ < 1 → R₀ ≥ 100 ^ (1 / κ) →
      S.Nonempty →
      (∀ s ∈ S, s⁻¹ ∈ S) →
      Subgroup.closure (S : Set G) = ⊤ →
      ((ballSet S R₀).ncard : ℝ) ≤ R₀ ^ d →
      ∃ (H : Subgroup G) (T : Finset H),
        T.Nonempty ∧
        (∀ t ∈ T, t⁻¹ ∈ T) ∧
        Subgroup.closure (T : Set H) = ⊤ ∧
        (∀ t ∈ T, (t : G) ∈ ballSet S (R₀ ^ κ)) ∧
        ballSet S (R₀ ^ κ + 1) ⊆
          prodSet (ballSet S (R₀ ^ κ)) ((fun h : H => (h : G)) '' ballSet T (R₀ ^ κ)) ∧
        (T.card : ℝ) ≤ C * B ^ (d / κ) ∧
        ((ballSet T (R₀ ^ (1 - κ))).ncard : ℝ) ≤ (R₀ ^ (1 - κ)) ^ (d / (1 - κ)) ∧
        (Set.univ : Set G) = prodSet (H : Set G) (ballSet S (R₀ ^ κ))

end Audit.A2948s2

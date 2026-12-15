import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s3

universe u

def wordBall {G : Type u} [Group G] (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ (l.length : ℝ) ≤ R ∧ l.prod = g}

def HasGrowth {G : Type u} [Group G] (S : Set G) (R₀ d : ℝ) : Prop :=
  ∃ T : Finset G, (T : Set G) = wordBall S R₀ ∧ (T.card : ℝ) ≤ R₀ ^ d

def commutatorSub (G : Type u) [Group G] : Subgroup G :=
  Subgroup.closure {z | ∃ a b : G, z = a * b * a⁻¹ * b⁻¹}

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type u) [Group G] (S : Finset G) (d κ R₀ : ℝ),
      S.Nonempty →
      (∀ s ∈ S, s⁻¹ ∈ S) →
      Subgroup.closure (S : Set G) = ⊤ →
      1 ≤ d →
      0 < κ →
      κ < 1 →
      R₀ ≥ C * d ^ (C / κ) →
      HasGrowth (S : Set G) R₀ d →
      ∃ S' : Finset G,
        S'.Nonempty ∧
        (∀ s ∈ S', s⁻¹ ∈ S') ∧
        Subgroup.closure (S' : Set G) = commutatorSub G ∧
        (∀ s ∈ S', ∃ g e e' : G, e ∈ S ∧ e' ∈ S ∧
          g ∈ wordBall (S : Set G) ((1 / 2 : ℝ) * R₀ ^ κ - 4) ∧
          s = g * (e * e' * e⁻¹ * e'⁻¹) * g⁻¹) ∧
        (S' : Set G) ⊆ wordBall (S : Set G) (R₀ ^ κ) ∧
        HasGrowth (S' : Set G) (R₀ ^ (1 - κ)) (d / (1 - κ))

end Audit.A2948s3

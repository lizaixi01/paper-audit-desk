import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s3

def WordBall {G : Type} [Group G] (S : Set G) (R : ℝ) : Set G :=
  {g : G | ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.prod = g ∧ (l.length : ℝ) ≤ R}

def FGPair {G : Type} [Group G] (S : Set G) : Prop :=
  S.Finite ∧ S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure S = ⊤

def IsGrowthGroup {G : Type} [Group G] (S : Set G) (R₀ d : ℝ) : Prop :=
  FGPair S ∧ (Nat.card {g : G // g ∈ WordBall S R₀} : ℝ) ≤ R₀ ^ d

def CommSubgroup (G : Type) [Group G] : Subgroup G :=
  Subgroup.closure {x : G | ∃ g h : G, x = g * h * g⁻¹ * h⁻¹}

def InfRSubgroup {G : Type} [Group G] (A : Set G) (H : Subgroup G) (S : Set G) (R : ℝ) : Prop :=
  S ⊆ WordBall A R

def IsSubGrowthGroup {G : Type} [Group G] (H : Subgroup G) (S : Set G) (R d : ℝ) : Prop :=
  S.Finite ∧ S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure S = H ∧
    (Nat.card {g : G // g ∈ H ∧ g ∈ WordBall S R} : ℝ) ≤ R ^ d

def claim_1 : Prop :=
  ∃ C : ℝ, ∀ (d κ R₀ : ℝ) (G : Type) [Group G] (S : Set G),
    1 ≤ d → 0 < κ → κ < 1 → C * d ^ (C / κ) ≤ R₀ →
    IsGrowthGroup S R₀ d →
    ∃ S' : Set G,
      Subgroup.closure S' = CommSubgroup G ∧
      (∀ s' ∈ S', ∃ g e e' : G, e ∈ S ∧ e' ∈ S ∧
        g ∈ WordBall S ((1 / 2 : ℝ) * R₀ ^ κ - 4) ∧
        s' = g * (e * e' * e⁻¹ * e'⁻¹) * g⁻¹) ∧
      InfRSubgroup S (CommSubgroup G) S' (R₀ ^ κ) ∧
      IsSubGrowthGroup (CommSubgroup G) S' (R₀ ^ (1 - κ)) (d / (1 - κ))

end Audit.A2948s3

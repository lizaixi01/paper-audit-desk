import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s2

def mulSet {G : Type} [Mul G] (E F : Set G) : Set G :=
  {g : G | ∃ e ∈ E, ∃ f ∈ F, g = e * f}

def powSet {G : Type} [MulOneClass G] (S : Set G) : ℕ → Set G
  | 0 => {1}
  | (n + 1) => mulSet S (powSet S n)

def ball {G : Type} [Group G] (S : Set G) (R : ℝ) : Set G :=
  {g : G | ∃ n : ℕ, (n : ℝ) ≤ R ∧ g ∈ powSet S n}

def IsFG {G : Type} [Group G] (S : Set G) : Prop :=
  S.Finite ∧ S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ ⋃ n, powSet S n = Set.univ

def IsGrowth {G : Type} [Group G] (R d : ℝ) (S : Set G) : Prop :=
  (Set.ncard (ball S R) : ℝ) ≤ R ^ d

def IsFGSub {G : Type} [Group G] (S' : Set G) (G' : Subgroup G) : Prop :=
  S' ⊆ (G' : Set G) ∧ S'.Finite ∧ S'.Nonempty ∧ (∀ s ∈ S', s⁻¹ ∈ S') ∧
    ⋃ n, powSet S' n = (G' : Set G)

def IsKSubgroup {G : Type} [Group G] (K R : ℝ) (S S' : Set G) (G' : Subgroup G) : Prop :=
  IsFGSub S' G' ∧ S' ⊆ ball S R ∧
    ball S (K + 1) ⊆ mulSet (ball S K) (ball S' K)

def claim_1 : Prop :=
  ∀ (d κ R0 : ℝ), 1 ≤ d → 0 < κ → κ < 1 → 100 ^ (1 / κ) ≤ R0 →
    ∀ (G : Type) [Group G] (S : Set G), IsFG S → IsGrowth R0 d S →
      ∃ (G' : Subgroup G) (S' : Set G),
        IsKSubgroup (R0 ^ κ) (R0 ^ κ) S S' G' ∧
        ∃ (C b : ℝ), 1 ≤ b ∧ (Set.ncard S' : ℝ) ≤ C * b ^ (d / κ) ∧
        IsGrowth (R0 ^ (1 - κ)) (d / (1 - κ)) S' ∧
        ∀ g : G, ∃ g' ∈ (G' : Set G), ∃ x ∈ ball S (R0 ^ κ), g = g' * x

end Audit.A2948s2

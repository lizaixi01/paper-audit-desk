import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s5

def generatingSet {G : Type*} [Group G] (S : Finset G) : Prop :=
  S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤

def wordBall {G : Type*} [Group G] (S : Finset G) (R : ℝ) : Set G :=
  {g | ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ (l.length : ℝ) ≤ R ∧ l.prod = g}

def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] (S : Finset G) (R d : ℝ),
    0 < d → d < 1 → 1 < R → generatingSet S →
    Set.ncard (wordBall S R) ≤ R ^ d →
    (∀ g : G, g ∈ wordBall S R) ∧ Finite G ∧ Nat.card G ≤ R ^ d

end Audit.A2948s5

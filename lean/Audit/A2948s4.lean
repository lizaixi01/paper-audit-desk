import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s4

universe u

def wordBall {G : Type u} [Group G] (S : Set G) (n : ℕ) : Set G :=
  {g | ∃ w : List G, w.length ≤ n ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = g}

def setProduct {G : Type u} [Group G] (A B : Set G) : Set G :=
  {g | ∃ a ∈ A, ∃ b ∈ B, g = a * b}

def IsKRSubgroup {G : Type u} [Group G] (S : Set G)
    (H : Subgroup G) (S' : Set G) (K R : ℝ) : Prop :=
  S' ⊆ wordBall S ⌈R⌉₊ ∧
  wordBall S (⌈K⌉₊ + 1) ⊆ setProduct (wordBall S ⌈K⌉₊) (wordBall S' ⌈K⌉₊)

def claim_1 : Prop :=
  ∀ (d I : ℝ), 1 ≤ d → 1 ≤ I →
    ∀ (G : Type u) [Group G] (S : Set G),
      S.Finite → S.Nonempty →
      (∀ s ∈ S, s⁻¹ ∈ S) →
      Subgroup.closure S = ⊤ →
      ∀ (H : Subgroup G), H.FiniteIndex →
        (Nat.card (G ⧸ H) : ℝ) ≤ I →
        ∃ S' : Set G,
          S' ⊆ wordBall S ⌈2 * I + 1⌉₊ ∧
          Subgroup.closure S' = H ∧
          IsKRSubgroup S H S' (2 * I + 1) (2 * I + 1)

end Audit.A2948s4

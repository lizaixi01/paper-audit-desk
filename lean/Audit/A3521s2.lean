import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3521s2

def FormsKSunflower (k : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  F.card = k ∧
    ∃ core : Finset ℕ, ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B = core

def IsKSunflowerFree (k : ℕ) (S : Finset (Finset ℕ)) : Prop :=
  ¬ ∃ F : Finset (Finset ℕ), F ⊆ S ∧ FormsKSunflower k F

def claim_1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ cₖ : ℝ, cₖ < 2 ∧
      ∀ (n : ℕ) (S : Finset (Finset ℕ)),
        S ⊆ (Finset.Icc 1 n).powerset →
        IsKSunflowerFree k S →
        (S.card : ℝ) < cₖ ^ n

end Audit.A3521s2

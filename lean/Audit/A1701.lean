import Mathlib

set_option autoImplicit false

namespace Audit.A1701

/-- Lemma: submodular four-set inequality -/
def claim_1 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α],
    ∀ f : Finset α → ℝ,
      (∀ A, 0 ≤ f A) →
      (∀ A B, A ⊆ B → f A ≤ f B) →
      (∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) →
      ∀ A B C : Finset α,
        f (A ∩ C) * f (B ∪ C) + f (A ∪ C) * f (B ∩ C) ≤ f C * (f A + f B)

/-- Corollary: submodular two-set inequality -/
def claim_2 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α],
    ∀ f : Finset α → ℝ,
      (∀ A, 0 ≤ f A) →
      (∀ A B, A ⊆ B → f A ≤ f B) →
      (∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) →
      ∀ S T : Finset α,
        f (S ∩ T) * f (S ∪ T) ≤ f S * f T

/-- Theorem: triangle inequality for J_delta_f (modular case) -/
def claim_3 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α],
    ∀ f : Finset α → ℝ,
      (∀ A, 0 ≤ f A) →
      (∀ A B, A ⊆ B → f A ≤ f B) →
      (∀ A B, f (A ∪ B) + f (A ∩ B) = f A + f B) →
      let J := fun A B : Finset α =>
        if f (A ∪ B) = 0 then 0 else 1 - f (A ∩ B) / f (A ∪ B)
      ∀ A B C : Finset α, J A B ≤ J A C + J C B

/-- Theorem: triangle inequality for J_delta_f_Delta (submodular case) -/
def claim_4 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α],
    ∀ f : Finset α → ℝ,
      (∀ A, 0 ≤ f A) →
      (∀ A B, A ⊆ B → f A ≤ f B) →
      (∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) →
      let J := fun A B : Finset α =>
        if f (A ∪ B) = 0 then 0 else
          (f ((A \ B) ∪ (B \ A)) - f ∅) / f (A ∪ B)
      ∀ A B C : Finset α, J A B ≤ J A C + J C B

end Audit.A1701

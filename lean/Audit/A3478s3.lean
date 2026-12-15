import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s3

universe u v

noncomputable def marginalMass {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (w : α → β → ℝ) (y : β) : ℝ :=
  ∑ x, w x y

noncomputable def conditionalMass {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (w : α → β → ℝ) (x : α) (y : β) : ℝ :=
  w x y / ∑ x', w x' y

noncomputable def shannonEntropy {β : Type v} [Fintype β] (p : β → ℝ) : ℝ :=
  -∑ y, p y * Real.log (p y)

noncomputable def conditionalEntropy {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (w : α → β → ℝ) (x : α) : ℝ :=
  shannonEntropy (conditionalMass w x)

noncomputable def claim_1 : Prop :=
  ∀ (eps : ℝ), 0 < eps →
  ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β],
  ∀ (Hm : ℕ → ℕ) (H : ℕ → ℕ) (m : ℕ),
    (∀ j, 0 < H j) →
    (∀ j, Hm j ≤ H j) →
    (∀ j, 1 ≤ Hm j) →
    ∀ (w : ∀ j, α → β → ℝ),
      (∀ j x y, 0 ≤ w j x y) →
      (∀ j x, 0 < marginalMass (w j) x) →
      (∀ j, ∑ x, ∑ y, w j x y = 1) →
      ∀ (x : α),
        (∀ c : ℝ, 0 < c →
          ∃ M : ℕ, ∀ j, M ≤ j →
            shannonEntropy (marginalMass (w j)) -
              conditionalEntropy (w j) x <
                c * (H j : ℝ) / Real.log (H j)) →
        ∀ (E : Finset β),
          (E.card : ℝ) ≤
            Real.exp (-(eps ^ 7) * (H m : ℝ) / Real.log (H m)) *
              (Fintype.card β : ℝ) →
        ∀ c : ℝ, 0 < c →
          ∃ M : ℕ, ∀ j, M ≤ j →
            (∑ y ∈ E, conditionalMass (w j) x y) < c

end Audit.A3478s3

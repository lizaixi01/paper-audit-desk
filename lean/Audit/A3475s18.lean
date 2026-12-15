import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s18

open scoped BigOperators

noncomputable def cDer {α : Type*} [Ring α] (F : α → α) (c a x : α) : α :=
  F (x + a) - c * F x

noncomputable def cDelta {α : Type*} [Field α] [Fintype α] [DecidableEq α]
    (F : α → α) (c : α) : ℕ :=
  Finset.sup (Finset.univ : Finset (α × α)) fun ab =>
    ((Finset.univ : Finset α).filter fun x => cDer F c ab.1 x = ab.2).card

def claim_1 : Prop :=
  ∀ (α : Type*) [Field α] [Fintype α] [DecidableEq α],
    Fintype.card α = 256 →
    ∀ ω : α, IsPrimitiveRoot ω 255 →
    let u : α := ω
    let l : α := 3
    let D0 : α → Prop := fun y => ∃ j : ℕ, y = (ω ^ 3) ^ j
    let F : α → α := fun x => x * ((Finset.Icc 1 2).sum fun i => x ^ (85 * i) + u)
    ∀ c : α, c ≠ 1 →
      ((D0 (1 - l / ((1 - c) * (u + l - 1))) ∧ D0 (1 + l / ((1 - c) * (u - 1)))) ∨
       (D0 (1 + c * l / ((1 - c) * (u + l - 1))) ∧ D0 (1 - c * l / ((1 - c) * (u - 1))))) →
      ((c = 0 ∧ cDelta F c = 1) ∨ (c ≠ 0 ∧ cDelta F c = 2))

end Audit.A3475s18

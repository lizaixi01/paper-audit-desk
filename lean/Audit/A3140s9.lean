import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s9

noncomputable def trm {F : Type} [Field F] (x : F) : F :=
  ∑ i : Fin 6, x ^ (3 ^ (i : ℕ))

noncomputable def dq {F : Type} [Field F] (Q : F → F) : Set F :=
  {x : F | x ≠ 0 ∧ Q x = 0}

noncomputable def wtD {F : Type} [Field F] [Fintype F] (Q : F → F) (b : F) : ℕ :=
  {x : F | x ∈ dq Q ∧ trm (b * x) ≠ 0}.ncard

noncomputable def dimInj {F : Type} [Field F] (Q : F → F) : Prop :=
  ∀ b1 b2 : F, (∀ x : F, x ∈ dq Q → trm (b1 * x) = trm (b2 * x)) → b1 = b2

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F = 3 ^ 6 →
    let Q1 : F → F := fun x => trm (x ^ (3 ^ 2 + 1))
    (dq Q1).ncard = 224 ∧
    dimInj Q1 ∧
    {b : F | b ≠ 0 ∧ wtD Q1 b = 144}.ncard = 504 ∧
    {b : F | b ≠ 0 ∧ wtD Q1 b = 162}.ncard = 224 ∧
    (∀ b : F, b ≠ 0 → wtD Q1 b = 144 ∨ wtD Q1 b = 162) ∧
    ∀ β : F,
      (∀ x : F, x ≠ 0 → ∃ k : ℕ, β ^ k = x) →
      let Q2 : F → F := fun x => trm (β * x ^ (3 ^ 2 + 1))
      (dq Q2).ncard = 260 ∧
      dimInj Q2 ∧
      {b : F | b ≠ 0 ∧ wtD Q2 b = 162}.ncard = 260 ∧
      {b : F | b ≠ 0 ∧ wtD Q2 b = 180}.ncard = 468 ∧
      (∀ b : F, b ≠ 0 → wtD Q2 b = 162 ∨ wtD Q2 b = 180)

end Audit.A3140s9

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s16

open Finset

private noncomputable def countSolutions {F : Type} [Field F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  Nat.card {s : Finset F // s ⊆ D ∧ s.card = k ∧ ∑ x ∈ s, x = b}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) (p q : ℕ) [Field F] [Fintype F] [DecidableEq F] [CharP F p],
    Fintype.card F = q → ∀ D : Finset F, D.card = q - 1 → 4 < D.card →
      (Odd p → ∀ k : ℕ, 1 < k → k < q - 2 → ∀ b : F, 0 < countSolutions k b D) ∧
      (p = 2 → ∀ k : ℕ, 2 < k → k < q - 3 → ∀ b : F, 0 < countSolutions k b D)

end Audit.A4030s16

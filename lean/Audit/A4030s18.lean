import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s18

open Finset

private noncomputable def countSolutions {F : Type} [Field F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  Nat.card {s : Finset F // s ⊆ D ∧ s.card = k ∧ ∑ x ∈ s, x = b}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) (p q : ℕ) [Field F] [Fintype F] [DecidableEq F] [CharP F p],
    Fintype.card F = q → 4 < q - 1 → Odd p →
      let D : Finset F := univ.erase 0
      let Z : ℕ := countSolutions 2 0 D
      let O : ℕ := countSolutions 2 1 D
      (q : ℤ) * Z = ((q - 1).choose 2 : ℤ) + ((q : ℤ) - 1) ∧
      (2 : ℤ) * Z = (q : ℤ) - 1 ∧ 0 < Z ∧
      (q : ℤ) * O = ((q - 1).choose 2 : ℤ) - 1 ∧
      (2 : ℤ) * O = (q : ℤ) - 3 ∧ 0 < O

end Audit.A4030s18

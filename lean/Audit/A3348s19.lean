import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s19

open Finset

private noncomputable def countSolutions {F : Type} [Field F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  Nat.card {s : Finset F // s ⊆ D ∧ s.card = k ∧ ∑ x ∈ s, x = b}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) (q : ℕ) [Field F] [Fintype F] [DecidableEq F] [CharP F 2],
    Fintype.card F = q → 4 < q - 1 →
      let D : Finset F := univ.erase 0
      let Z : ℕ := countSolutions 3 0 D
      let O : ℕ := countSolutions 3 1 D
      (q : ℤ) * Z = ((q - 1).choose 3 : ℤ) + ((q : ℤ) - 1) * ((q / 2 : ℕ) - 1 : ℤ) ∧
      (6 : ℤ) * Z = ((q : ℤ) - 1) * ((q : ℤ) - 2) ∧ 0 < Z ∧
      (q : ℤ) * O = ((q - 1).choose 3 : ℤ) - ((q / 2 : ℕ) - 1 : ℤ) ∧
      (6 : ℤ) * O = ((q : ℤ) - 2) * ((q : ℤ) - 4) ∧ 0 < O

end Audit.A3348s19

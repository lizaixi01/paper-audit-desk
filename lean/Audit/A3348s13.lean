import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s13

open Finset

noncomputable def countOfSum {F : Type} [Field F] [DecidableEq F]
    (D : Finset F) (b : F) (j : ℕ) : ℕ :=
  Nat.card {U : Finset F // U ⊆ D ∧ U.card = j ∧ (∑ x ∈ U, x) = b}

def risesThenFalls (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ m ∈ Set.Icc 1 n, MonotoneOn f (Set.Icc 1 m) ∧ AntitoneOn f (Set.Icc m n)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (b : F),
    let D : Finset F := univ.erase 0
    risesThenFalls (countOfSum D b) D.card

end Audit.A3348s13

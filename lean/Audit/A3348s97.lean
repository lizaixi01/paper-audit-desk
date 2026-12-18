import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s97

open Finset

noncomputable def countOfSum {F : Type} [Field F] [DecidableEq F]
    (D : Finset F) (b : F) (j : ℕ) : ℕ :=
  Nat.card {U : Finset F // U ⊆ D ∧ U.card = j ∧ (∑ x ∈ U, x) = b}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (b : F)
    (j : Fin (Fintype.card F - 1)),
    countOfSum univ b (j.val + 1) =
      countOfSum univ b ((Fintype.card F - 1) - j.val + 1)

end Audit.A3348s97

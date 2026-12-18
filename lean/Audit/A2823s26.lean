import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s26

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 4 →
    let count (r h : ℕ) : ℕ :=
      Nat.card
        { M : Matrix (Fin 3) (Fin 4) F //
          M.rank = r ∧
          (h = 0 ∨ (∑ i : Fin 3, if hi : (i : ℕ) < h ∧ (i : ℕ) < 4 then M i ⟨(i : ℕ), hi.2⟩ else 0) = 0) }
    count 0 1 = 1 ∧ count 1 1 = 2283 ∧ count 2 1 = 381780 ∧ count 3 1 = 3810240 ∧
    count 0 2 = 1 ∧ count 1 2 = 1515 ∧ count 2 2 = 336468 ∧ count 3 2 = 3856320 ∧
    count 0 3 = 1 ∧ count 1 3 = 132 ∧ count 2 3 = 337428 ∧ count 3 3 = 3855552

end Audit.A2823s26

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5108s15

def tableEntry (n : ℕ) (b : Fin n → Bool) (i j : ℕ) : Bool :=
  if j ≤ (Finset.univ.filter (fun k : Fin n => k.val < i ∧ b k = true)).card
    then true else false

def descendingPermutation (n : ℕ) (b a : Fin n → Bool) : Prop :=
  (∃ p : Equiv.Perm (Fin n), ∀ i, a i = b (p i)) ∧
    ∀ i j : Fin n, i ≤ j → a j = true → a i = true

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ b a : Fin n → Bool, descendingPermutation n b a →
    ∀ i : Fin n, a i = tableEntry n b (i.val+1) n

end Audit.A5108s15

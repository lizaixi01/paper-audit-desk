import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false

namespace Audit.A1760

abbrev JoinVertex (k : Nat) := Fin (k-1) ⊕ Fin k

def joinAdj {k : Nat} (u v : JoinVertex k) : Prop :=
  match u, v with
  | .inl _, .inl _ => False
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr i, .inr j => i ≠ j ∧ i.val/2 = j.val/2

def staysInMatchingPart {k : Nat} (next : Equiv.Perm (JoinVertex k)) (i : Fin k) : Prop :=
  ∃ endpoint : Fin k, next (.inr i) = .inr endpoint

def claim_1 : Prop :=
  ∀ (k : Nat), 2 ≤ k → k%2 = 0 →
    ∀ next : Equiv.Perm (JoinVertex k),
      (∀ u v, ∃ j : Nat, (next^j) u = v) → (∀ u, joinAdj u (next u)) →
      ∀ i j : Fin k, i ≠ j → ¬ (staysInMatchingPart next i ∧ staysInMatchingPart next j)

end Audit.A1760

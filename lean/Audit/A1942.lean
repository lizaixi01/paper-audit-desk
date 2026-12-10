import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1942

def colorsAt (n v : Nat) : Finset Nat :=
  ((Finset.range (n+1)).erase v).image (fun w => min v w)

def edgeCount (n : Nat) : Nat := ∑ v ∈ Finset.range (n+1), v

def usedColor (n c : Nat) : Prop := ∃ u v : Nat, u < v ∧ v ≤ n ∧ c = min u v

def claim_1 : Prop :=
  ∀ n : Nat,
    (∀ c, usedColor n c ↔ c < n) ∧
    (∀ u v w : Nat, u < v → v < w → w ≤ n → min u v = min u w) ∧
    (∑ v ∈ Finset.range (n+1), (colorsAt n v).card) = edgeCount n + n ∧
    2*(edgeCount n+n)+2 = (n+1)*(n+2)

end Audit.A1942

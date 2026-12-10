import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Audit.A1766

open scoped BigOperators

abbrev WordTail (d q : Nat) := Fin d → Fin q

def differOne {d q : Nat} (x y : WordTail d q) : Prop :=
  ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def hammingAdjacent {d q : Nat} (x y : Fin q × WordTail d q) : Prop :=
  (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ differOne x.2 y.2)

abbrev FiberWords (d q : Nat) (symbol : Fin q) :=
  {x : Fin q × WordTail d q // x.1 = symbol}

def claim_1 : Prop :=
  ∀ (d q : Nat) (symbol : Fin q), 2 ≤ q →
    (∃ iso : WordTail d q ≃ FiberWords d q symbol,
      ∀ x y : WordTail d q, hammingAdjacent (iso x).val (iso y).val ↔ differOne x y) ∧
    Nat.card (Fin q × WordTail d q) = q * Nat.card (FiberWords d q symbol) ∧
    (∀ x : WordTail d q, Nat.card {y : WordTail d q // differOne x y} = d*(q-1))

end Audit.A1766

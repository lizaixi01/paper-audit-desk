import Mathlib.Order.Atoms
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9812s2

open Set

def atom {L : Type} [Lattice L] [OrderBot L] (x : L) : Prop :=
  x ≠ ⊥ ∧ ∀ y, y < x → y = ⊥

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [OrderBot L],
    (∀ a : L, atom a →
      a ≠ ⊥ ∧ ∀ x y : L, a = x ⊔ y → a = x ∨ a = y) ∧
    ((∀ x : L, ∃ A : Set L, (∀ p ∈ A, atom p) ∧ IsLUB A x) →
      ∀ x : L, IsLUB {a : L | atom a ∧ a ≤ x} x)

end Audit.A9812s2

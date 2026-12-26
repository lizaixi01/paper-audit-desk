import Mathlib.Order.Atoms
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9812s1

open Set
variable {L : Type} [Lattice L] [BoundedOrder L]

def longEnough (K : Type) [Lattice K] [BoundedOrder K] :=
  ∃ x : K, ⊥ < x ∧ x < ⊤

def pointAtom (x : L) : Prop :=
  x ≠ ⊥ ∧ ∀ y, y < x → y = ⊥

def core (x : L) : Prop := pointAtom x ∨ x = ⊥ ∨ x = ⊤

def internalAtom (x : L) : Prop :=
  core x ∧ x ≠ ⊥ ∧ ∀ y, core y → y < x → y = ⊥

def lubCore (A : Set L) (x : L) : Prop :=
  core x ∧ (∀ a ∈ A, a ≤ x) ∧ ∀ y, core y → (∀ a ∈ A, a ≤ y) → x ≤ y

def glbCore (A : Set L) (x : L) : Prop :=
  core x ∧ (∀ a ∈ A, x ≤ a) ∧ ∀ y, core y → (∀ a ∈ A, y ≤ a) → y ≤ x

def properties (K : Type) [Lattice K] [BoundedOrder K] : Prop :=
  (∀ x y : K, core x → core y →
    (∃ z, lubCore {x,y} z) ∧ (∃ z, glbCore {x,y} z)) ∧
  (∀ x : K, core x → ∃ A : Set K, (∀ a ∈ A, internalAtom a) ∧ lubCore A x) ∧
  ((⊥ : K) < ⊤) ∧
  (¬ ∃ x y : K, core x ∧ core y ∧ ⊥ < x ∧ x < y ∧ y < ⊤) ∧
  ((∃ x : K, core x ∧ ⊥ < x ∧ x < ⊤) → ∃ a : K, pointAtom a) ∧
  (∀ x : K, x ≠ ⊤ →
    {u : K | core u ∧ u ≠ ⊥ ∧ u ≤ x} = {u : K | pointAtom u ∧ u ≤ x})

def claim_1 : Prop :=
  (∀ (K : Type) [Lattice K] [BoundedOrder K], longEnough K → properties K) ∧
  ∃ (K : Type) (_ : Lattice K) (_ : BoundedOrder K), longEnough K ∧
    ∃ x y : K, core x ∧ core y ∧ (¬ core (x ⊔ y) ∨ ¬ core (x ⊓ y))

end Audit.A9812s1

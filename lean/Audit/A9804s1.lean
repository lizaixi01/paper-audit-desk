import Mathlib.Order.Atoms
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9804s1

open Set
variable {L : Type} [Lattice L] [BoundedOrder L]

def coreT (x : L) : Prop := x = ⊥ ∨ x = ⊤ ∨ IsAtom x

def kappa (x u : L) : Prop := coreT u ∧ u ≠ ⊥ ∧ u ≤ x

def coreNorm (T : L → L → L) : Prop :=
  (∀ x y, coreT x → coreT y → coreT (T x y)) ∧
  (∀ x, coreT x → T x ⊤ = x) ∧
  (∀ x y, coreT x → coreT y → T x y = T y x) ∧
  (∀ x y z, coreT x → coreT y → coreT z → T (T x y) z = T x (T y z)) ∧
  ∀ x y z, coreT x → coreT y → coreT z → y ≤ z → T x y ≤ T x z

def fromCore (S : L → L → L) : Prop :=
  ∃ T : L → L → L, coreNorm T ∧ ∀ x y : L,
    ∃ f : L → L, (∀ u, kappa x u → IsLUB (T u '' {v | kappa y v}) (f u)) ∧
      IsLUB (f '' {u | kappa x u}) (S x y)

def claim_1 : Prop :=
  ∀ (K : Type) [Lattice K] [BoundedOrder K],
    (∃ a : K, ⊥ < a ∧ a < ⊤) →
    (∀ x : K, ∃ A : Set K, (∀ u ∈ A, IsAtom u) ∧ IsLUB A x) →
    Nonempty ({S : K → K → K // fromCore S} ≃o Set {a : K // IsAtom a})

end Audit.A9804s1

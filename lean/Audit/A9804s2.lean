import Mathlib.Order.Atoms
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9804s2

open Set
open scoped Classical
variable {L : Type} [Lattice L] [BoundedOrder L]

def smallCore (x : L) : Prop := x = ⊥ ∨ x = ⊤ ∨ IsAtom x
def kap (x u : L) : Prop := smallCore u ∧ u ≠ ⊥ ∧ u ≤ x

def triangularOn (C : L → Prop) (T : L → L → L) : Prop :=
  (∀ x y, C x → C y → C (T x y)) ∧
  (∀ x, C x → T x ⊤ = x) ∧
  (∀ x y, C x → C y → T x y = T y x) ∧
  (∀ x y z, C x → C y → C z → T x (T y z) = T (T x y) z) ∧
  ∀ x y z, C x → C y → C z → y ≤ z → T x y ≤ T x z

noncomputable def atomTable (A : Set L) (x y : L) : L :=
  if x = ⊤ ∨ y = ⊤ then x ⊓ y else if x = y ∧ x ∈ A then x else ⊥

def extendedBy (T S : L → L → L) : Prop :=
  ∀ x y, ∃ v : L → L, (∀ u, kap x u → IsLUB (T u '' {b | kap y b}) (v u)) ∧
    IsLUB (v '' {u | kap x u}) (S x y)

def generated (S : L → L → L) : Prop :=
  ∃ T, triangularOn smallCore T ∧ extendedBy T S

def longAtomic (K : Type) [Lattice K] [BoundedOrder K] : Prop :=
  (∃ a : K, ⊥ < a ∧ a < ⊤) ∧
  ∀ x : K, ∃ A : Set K, (∀ a ∈ A, IsAtom a) ∧ IsLUB A x

def coreLE (T S : L → L → L) : Prop :=
  ∀ x y, smallCore x → smallCore y → T x y ≤ S x y

def meetJoinComplement {D : Type} (member : D → Prop) (R : D → D → Prop)
    (x y lo hi : D) : Prop :=
  member x ∧ member y ∧ member lo ∧ member hi ∧
  (∀ z, member z → R lo z ∧ R z hi) ∧
  (∀ z, member z → R z x → R z y → R z lo) ∧
   ∀ z, member z → R x z → R y z → R hi z

def claim_1 : Prop :=
  ∀ (K : Type) [Lattice K] [BoundedOrder K], longAtomic K →
    ∀ A B : Set K, Disjoint A B → A ∪ B = {a : K | IsAtom a} →
      meetJoinComplement (triangularOn smallCore) coreLE
        (atomTable A) (atomTable B) (atomTable (A ∩ B)) (atomTable (A ∪ B)) ∧
      ∃ U V W Z : K → K → K,
        extendedBy (atomTable A) U ∧ extendedBy (atomTable B) V ∧
        extendedBy (atomTable (A ∩ B)) W ∧ extendedBy (atomTable (A ∪ B)) Z ∧
        meetJoinComplement generated (· ≤ ·) U V W Z

end Audit.A9804s2

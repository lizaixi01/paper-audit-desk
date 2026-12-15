import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s1

abbrev I (L : Type*) [Lattice L] (a b : L) := {x : L // a ≤ x ∧ x ≤ b}

def subTop {L : Type*} [Lattice L] {a b : L} (hab : a ≤ b) : I L a b :=
  ⟨b, hab, le_rfl⟩

def subBot {L : Type*} [Lattice L] {a b : L} (hab : a ≤ b) : I L a b :=
  ⟨a, le_rfl, hab⟩

def IsTNorm (L : Type*) [Lattice L] (a b : L) (hab : a ≤ b)
    (T : I L a b → I L a b → I L a b) : Prop :=
  (∀ x y, T x y = T y x) ∧
  (∀ x y z, T (T x y) z = T x (T y z)) ∧
  (∀ x y z, x.1 ≤ y.1 → (T x z).1 ≤ (T y z).1) ∧
  (∀ x, T (subTop hab) x = x)

noncomputable def tM (L : Type*) [Lattice L] (a b : L) (hab : a ≤ b)
    (x y : I L a b) : I L a b :=
  ⟨x.1 ⊓ y.1, le_inf x.2.1 y.2.1, le_trans inf_le_left x.2.2⟩

noncomputable def tD (L : Type*) [Lattice L] (a b : L) (hab : a ≤ b)
    (x y : I L a b) : I L a b :=
  @ite (I L a b) (x.1 = b ∨ y.1 = b) (Classical.propDecidable _)
    ⟨x.1 ⊓ y.1, le_inf x.2.1 y.2.1, le_trans inf_le_left x.2.2⟩
    (subBot hab)

def claim_1 : Prop :=
  ∀ (L : Type*) [Lattice L] [BoundedOrder L] (a b : L) (hab : a ≤ b),
    IsTNorm L a b hab (tM L a b hab) ∧
    IsTNorm L a b hab (tD L a b hab) ∧
    (∀ T : I L a b → I L a b → I L a b, IsTNorm L a b hab T →
      (∀ x y, (tD L a b hab x y).1 ≤ (T x y).1) ∧
      (∀ x y, (T x y).1 ≤ (tM L a b hab x y).1))

end Audit.A4150s1

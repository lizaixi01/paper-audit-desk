import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s19

def interval (L : Type) [Lattice L] (a b x : L) : Prop := a ≤ x ∧ x ≤ b

def tnormOn (L : Type) [Lattice L] (a b : L) (T : L → L → L) : Prop :=
  (∀ x y, interval L a b x → interval L a b y → interval L a b (T x y)) ∧
  (∀ x y, interval L a b x → interval L a b y → T x y = T y x) ∧
  (∀ x y z, interval L a b x → interval L a b y → interval L a b z →
    T (T x y) z = T x (T y z)) ∧
  (∀ x y z, interval L a b x → interval L a b y → interval L a b z →
    x ≤ y → T x z ≤ T y z) ∧
  (∀ x, interval L a b x → T b x = x)

noncomputable def ordinalSum (L : Type) [Lattice L] [BoundedOrder L] (a : L) (f g : L → L → L) (x y : L) : L := by
  classical
  exact if interval L a ⊤ x ∧ interval L a ⊤ y then f x y
    else if interval L ⊥ a x ∧ interval L ⊥ a y then g x y
    else x ⊓ y

def tnorm (L : Type) [Lattice L] [BoundedOrder L] (T : L → L → L) : Prop :=
  (∀ x y, T x y = T y x) ∧
  (∀ x y z, T (T x y) z = T x (T y z)) ∧
  (∀ x y z, x ≤ y → T x z ≤ T y z) ∧
  (∀ x, T ⊤ x = x)

def claim_1 : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (a : L) (f g : L → L → L),
    a ≠ ⊥ → a ≠ ⊤ →
    tnormOn L a ⊤ f → tnormOn L ⊥ a g →
    ¬ tnorm L (ordinalSum L a f g)

end Audit.A4150s19

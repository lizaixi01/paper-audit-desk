import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s3

open scoped Classical

universe u

def ClosedOn {X : Type u} [Lattice X] (f : X → X → X) (lo hi : X) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∀ y, lo ≤ y → y ≤ hi → lo ≤ f x y ∧ f x y ≤ hi

def CommOn {X : Type u} [Lattice X] (f : X → X → X) (lo hi : X) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∀ y, lo ≤ y → y ≤ hi → f x y = f y x

def AssocOn {X : Type u} [Lattice X] (f : X → X → X) (lo hi : X) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∀ y, lo ≤ y → y ≤ hi → ∀ z, lo ≤ z → z ≤ hi →
    f (f x y) z = f x (f y z)

def IncrOne {X : Type u} [Lattice X] (f : X → X → X) (lo hi : X) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∀ y, lo ≤ y → y ≤ hi → ∀ z, lo ≤ z → z ≤ hi →
    x ≤ y → f x z ≤ f y z

def IsTNormOn {X : Type u} [Lattice X] (f : X → X → X) (lo hi : X) : Prop :=
  ClosedOn f lo hi ∧ CommOn f lo hi ∧ AssocOn f lo hi ∧ IncrOne f lo hi ∧
  (∀ x, lo ≤ x → x ≤ hi → f hi x = x)

def Incomp {X : Type u} [Lattice X] (x y : X) : Prop := ¬ x ≤ y ∧ ¬ y ≤ x

def Separated {X : Type u} [Lattice X] [BoundedOrder X] (a : X) : Prop :=
  ∀ x, Incomp x a →
    (∀ y, a ≤ y → y < ⊤ → Incomp x y) ∧
    (∀ y, ⊥ < y → y ≤ a → Incomp x y)

noncomputable def sum31 {X : Type u} [Lattice X] [BoundedOrder X] (a : X)
    (f g : X → X → X) (x y : X) : X :=
  if a ≤ x ∧ a ≤ y then f x y
  else if x ≤ a ∧ y ≤ a then g x y
  else x ⊓ y

def claim_1 : Prop :=
  ∀ (X : Type u) [Lattice X] [BoundedOrder X] (a : X),
    a ≠ ⊥ → a ≠ ⊤ →
    ∀ (f g : X → X → X),
      IsTNormOn f a ⊤ → IsTNormOn g ⊥ a →
      (IsTNormOn (sum31 a f g) ⊥ ⊤ ↔ Separated a)

end Audit.A4150s3

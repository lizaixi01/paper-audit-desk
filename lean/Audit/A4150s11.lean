import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s11

open scoped Classical

universe u

def ClosedOn {X : Type u} [Lattice X] (f : X → X → X) (lo hi : X) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∀ y, lo ≤ y → y ≤ hi → lo ≤ f x y ∧ f x y ≤ hi

def CommOn {X : Type u} [Lattice X] (f : X → X → X) (lo hi : X) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∀ y, lo ≤ y → y ≤ hi → f x y = f y x

def AssocOn {X : Type u} [Lattice X] (f : X → X → X) (lo hi : X) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∀ y, lo ≤ y → y ≤ hi → ∀ z, lo ≤ z → z ≤ hi →
    f (f x y) z = f x (f y z)

def IncrOn {X : Type u} [Lattice X] (f : X → X → X) (lo hi : X) : Prop :=
  (∀ x₁, lo ≤ x₁ → x₁ ≤ hi → ∀ x₂, lo ≤ x₂ → x₂ ≤ hi → ∀ y, lo ≤ y → y ≤ hi →
    x₁ ≤ x₂ → f x₁ y ≤ f x₂ y) ∧
  (∀ x, lo ≤ x → x ≤ hi → ∀ y₁, lo ≤ y₁ → y₁ ≤ hi → ∀ y₂, lo ≤ y₂ → y₂ ≤ hi →
    y₁ ≤ y₂ → f x y₁ ≤ f x y₂)

def OpLawsOn {X : Type u} [Lattice X] (f : X → X → X) (lo hi : X) : Prop :=
  ClosedOn f lo hi ∧ CommOn f lo hi ∧ AssocOn f lo hi ∧ IncrOn f lo hi

def IsTNormL {X : Type u} [Lattice X] [BoundedOrder X] (T : X → X → X) : Prop :=
  (∀ x y, T x y = T y x) ∧
  (∀ x y z, T (T x y) z = T x (T y z)) ∧
  (∀ x y z, x ≤ y → T x z ≤ T y z) ∧
  (∀ x, T ⊤ x = x)

noncomputable def sum32 {X : Type u} [Lattice X] [BoundedOrder X] (a : X)
    (f g : X → X → X) : X → X → X :=
  fun x y =>
    if a ≤ x ∧ x < ⊤ ∧ a ≤ y ∧ y < ⊤ then f x y
    else if x < a ∧ y < a then g x y
    else if (x < a ∧ a ≤ y ∧ y < ⊤) ∨ (a ≤ x ∧ x < ⊤ ∧ y < a) ∨ y = ⊤ ∨ x = ⊤ then x ⊓ y
    else g (x ⊓ a) (y ⊓ a)

def claim_1 : Prop :=
  ∀ (X : Type u) [Lattice X] [BoundedOrder X] (a : X),
    a ≠ ⊥ → a ≠ ⊤ →
    ∀ (f g : X → X → X),
      OpLawsOn f a ⊤ → OpLawsOn g ⊥ a → IsTNormL (sum32 a f g)

end Audit.A4150s11

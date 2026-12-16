import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s16

open scoped Classical

universe u

def ClosedOn {X : Type u} [Lattice X] (f : X → X → X) (lo hi : X) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∀ y, lo ≤ y → y ≤ hi → lo ≤ f x y ∧ f x y ≤ hi

def CommOn {X : Type u} [Lattice X] (f : X → X → X) (lo hi : X) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∀ y, lo ≤ y → y ≤ hi → f x y = f y x

def MeetBoundedOn {X : Type u} [Lattice X] (f : X → X → X) (lo hi : X) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∀ y, lo ≤ y → y ≤ hi → f x y ≤ x ⊓ y

def IncrSet {X : Type u} [Lattice X] (f : X → X → X) (s : Set X) : Prop :=
  (∀ x₁, x₁ ∈ s → ∀ x₂, x₂ ∈ s → ∀ y, y ∈ s → x₁ ≤ x₂ → f x₁ y ≤ f x₂ y) ∧
  (∀ x, x ∈ s → ∀ y₁, y₁ ∈ s → ∀ y₂, y₂ ∈ s → y₁ ≤ y₂ → f x y₁ ≤ f x y₂)

def IncrBoth {X : Type u} [Lattice X] (T : X → X → X) : Prop :=
  (∀ x₁ x₂ y, x₁ ≤ x₂ → T x₁ y ≤ T x₂ y) ∧
  (∀ x y₁ y₂, y₁ ≤ y₂ → T x y₁ ≤ T x y₂)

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
      ClosedOn f a ⊤ → CommOn f a ⊤ → MeetBoundedOn f a ⊤ →
      ClosedOn g ⊥ a → CommOn g ⊥ a → MeetBoundedOn g ⊥ a →
      (IncrBoth (sum32 a f g) ↔ IncrSet f (Set.Ico a ⊤) ∧ IncrSet g (Set.Ico ⊥ a))

end Audit.A4150s16

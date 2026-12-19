import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s11

/-!
Blind formalization of Theorem 3.1 from arXiv:2211.17105v1:
Constructing 2-uninorms on bounded lattices using increasing additive generators.
-/

def isIncomp {L : Type} [LE L] (x y : L) : Prop :=
  ¬ (x ≤ y) ∧ ¬ (y ≤ x)

def isComp {L : Type} [LE L] (x y : L) : Prop :=
  x ≤ y ∨ y ≤ x

def isSummand (A : Set EReal) (x s : EReal) : Prop :=
  x ≠ 0 ∧ s ≠ 0 ∧ x ∈ A ∧ s ∈ A ∧ ∃ b ∈ A, x = s + b ∧ 0 < s * b

noncomputable def pinvInc {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (y : EReal) : L :=
  open Classical in
  if h : ∃ x : L, f x = y then Classical.choose h
  else if h' : ∃ z : L, IsGLB {x : L | y < f x} z then Classical.choose h'
  else ⊥

def faSet {L : Type} [LE L] (f : L → EReal) (a : L) : Set EReal :=
  {r : EReal | ∃ x : L, 0 < f x ∧ f x < f a ∧ isIncomp x a ∧ r = f x}

def isTwoUninorm {L : Type} [Lattice L] [BoundedOrder L] (e₁ a e₂ : L) (U : L → L → L) : Prop :=
  (∀ x y : L, U x y = U y x) ∧
  (∀ x y z : L, U (U x y) z = U x (U y z)) ∧
  (∀ x₁ x₂ y₁ y₂ : L, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
  (∀ x : L, x ≤ a → U e₁ x = x) ∧
  (∀ x : L, a ≤ x → U e₂ x = x)

noncomputable def twoUninormU {L : Type} [Lattice L] [BoundedOrder L]
    (f : L → EReal) (a e₂ : L) (x y : L) : L :=
  open Classical in
  if f x ≤ 0 ∧ f y ≤ 0 then
    pinvInc f (f x + f y)
  else if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ ¬ isIncomp x a ∧ ¬ isIncomp y a then
    pinvInc f (min (f x + f y) (f a))
  else if (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ faSet f a) ∨
          (f x ∈ faSet f a ∧ 0 ≤ f y ∧ f y ≤ f a) then
    a
  else if (f e₂ < f x ∧ f e₂ < f y) ∨
          (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
          (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y) then
    pinvInc f (max (f x) (f y))
  else
    pinvInc f (min (f x) (f y))

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L]
    (e₁ a e₂ : L),
    e₁ ≤ a → a ≤ e₂ →
    ∀ (f : L → EReal),
    Function.Injective f →
    Monotone f →
    f e₁ = 0 →
    (∀ x y : L,
      ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
      min (f x + f y) (f a) ∈ Set.range f ∨ min (f x + f y) (f a) < f ⊥) →
    (∀ x y : L,
      ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
      (∃ z : L, isSummand (Set.range f) (f x) (f z) ∧ isSummand (Set.range f) (f y) (f z)) →
      isComp x y) →
    (∀ x y : L,
      f x < 0 → 0 < f y → f y ≤ f a → x < e₁ → isComp x y) →
    (∀ x y : L,
      ((f a ≤ f x ∧ f x < f y) ∨ (f x < 0 ∧ 0 < f a ∧ f a ≤ f y)) →
      isComp x y) →
    (∀ x y : L,
      0 < f x → f x < f a → 0 < f y → f y < f a →
      f x + f y ∈ Set.range f → 0 < f x + f y → f x + f y ≤ f a →
      isComp (pinvInc f (f x + f y)) a) →
    isTwoUninorm e₁ a e₂ (twoUninormU f a e₂)

end Audit.A5169s11

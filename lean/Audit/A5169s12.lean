import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s12

/-!
Blind formalization of Theorem 3.2 from arXiv:2211.17105v1:
Constructing 2-uninorms on bounded lattices using decreasing additive generators.
-/

def isIncomp {L : Type} [LE L] (x y : L) : Prop :=
  ¬ (x ≤ y) ∧ ¬ (y ≤ x)

def isComp {L : Type} [LE L] (x y : L) : Prop :=
  x ≤ y ∨ y ≤ x

def isSummand (A : Set EReal) (x s : EReal) : Prop :=
  x ≠ 0 ∧ s ≠ 0 ∧ x ∈ A ∧ s ∈ A ∧ ∃ b ∈ A, x = s + b ∧ 0 < s * b

noncomputable def pinvDec {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (y : EReal) : L :=
  open Classical in
  if h : ∃ x : L, f x = y then Classical.choose h
  else if h' : ∃ z : L, IsLUB {x : L | y < f x} z then Classical.choose h'
  else ⊥

def gaSet {L : Type} [LE L] (f : L → EReal) (a : L) : Set EReal :=
  {r : EReal | ∃ x : L, f a < f x ∧ f x < 0 ∧ isIncomp x a ∧ r = f x}

def isTwoUninorm {L : Type} [Lattice L] [BoundedOrder L] (e₁ a e₂ : L) (U : L → L → L) : Prop :=
  (∀ x y : L, U x y = U y x) ∧
  (∀ x y z : L, U (U x y) z = U x (U y z)) ∧
  (∀ x₁ x₂ y₁ y₂ : L, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
  (∀ x : L, x ≤ a → U e₁ x = x) ∧
  (∀ x : L, a ≤ x → U e₂ x = x)

noncomputable def twoUninormUd {L : Type} [Lattice L] [BoundedOrder L]
    (f : L → EReal) (a e₂ : L) (x y : L) : L :=
  open Classical in
  if 0 ≤ f x ∧ 0 ≤ f y then
    pinvDec f (f x + f y)
  else if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ ¬ isIncomp x a ∧ ¬ isIncomp y a then
    pinvDec f (max (f x + f y) (f a))
  else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ gaSet f a) ∨
          (f x ∈ gaSet f a ∧ f a ≤ f y ∧ f y ≤ 0) then
    a
  else if (f x < f e₂ ∧ f y < f e₂) ∨
          (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
          (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂) then
    pinvDec f (min (f x) (f y))
  else
    pinvDec f (max (f x) (f y))

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L]
    (e₁ a e₂ : L),
    e₁ ≤ a → a ≤ e₂ →
    ∀ (f : L → EReal),
    Function.Injective f →
    Antitone f →
    f e₁ = 0 →
    (∀ x y : L,
      ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
      max (f x + f y) (f a) ∈ Set.range f ∨ f ⊥ < max (f x + f y) (f a)) →
    (∀ x y : L,
      ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
      (∃ z : L, isSummand (Set.range f) (f x) (f z) ∧ isSummand (Set.range f) (f y) (f z)) →
      isComp x y) →
    (∀ x y : L,
      f a ≤ f x → f x < 0 → 0 < f y → e₁ < y → isComp x y) →
    (∀ x y : L,
      ((f y < f x ∧ f x ≤ f a) ∨ (f x ≤ f a ∧ f a < 0 ∧ 0 < f y)) →
      isComp x y) →
    (∀ x y : L,
      f a < f x → f x < 0 → f a < f y → f y < 0 →
      f x + f y ∈ Set.range f → f a ≤ f x + f y → f x + f y < 0 →
      isComp (pinvDec f (f x + f y)) a) →
    isTwoUninorm e₁ a e₂ (twoUninormUd f a e₂)

end Audit.A5169s12

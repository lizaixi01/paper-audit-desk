import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s15

/-!
Blind formalization of Corollary 3.1 (vii) t-conorm construction from arXiv:2211.17105v1:
taking a = 1_L and e_1 = 0_L in Formula (eq-u) with conditions (i), (ii), (iii) of
Theorem 3.1 yields a t-conorm on L.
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

noncomputable def corVIIOp {L : Type} [Lattice L] [BoundedOrder L]
    (f : L → EReal) (x y : L) : L :=
  open Classical in
  if (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) then
    pinvInc f (f x + f y)
  else
    pinvInc f (min (f x) (f y))

def isTConorm {L : Type} [Lattice L] [BoundedOrder L] (S : L → L → L) : Prop :=
  (∀ x y : L, S x y = S y x) ∧
  (∀ x y z : L, S (S x y) z = S x (S y z)) ∧
  (∀ x₁ x₂ y₁ y₂ : L, x₁ ≤ x₂ → y₁ ≤ y₂ → S x₁ y₁ ≤ S x₂ y₂) ∧
  (∀ x : L, S x ⊥ = x)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L]
    (f : L → EReal),
    Function.Injective f →
    Monotone f →
    f ⊥ = 0 →
    (∀ x y : L,
      ((0 ≤ f x ∧ f x ≤ f ⊤ ∧ 0 ≤ f y ∧ f y ≤ f ⊤) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
      min (f x + f y) (f ⊤) ∈ Set.range f ∨ min (f x + f y) (f ⊤) < f ⊥) →
    (∀ x y : L,
      ((0 ≤ f x ∧ f x ≤ f ⊤ ∧ 0 ≤ f y ∧ f y ≤ f ⊤) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
      (∃ z : L, isSummand (Set.range f) (f x) (f z) ∧ isSummand (Set.range f) (f y) (f z)) →
      isComp x y) →
    (∀ x y : L,
      f x < 0 → 0 < f y → f y ≤ f ⊤ → x < ⊥ → isComp x y) →
    isTConorm (corVIIOp f)

end Audit.A5169s15

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s20

/-!
Blind formalization of Remark 3.1 (iii) from arXiv:2211.17105v1:
when L = [0, 1], f only needs condition (i) of Theorem 3.1 and the displayed
operation U on [0, 1] is a 2-uninorm.
-/

abbrev UnitI : Type := Set.Icc (0 : ℝ) 1

noncomputable def pinvIncUnit (f : UnitI → EReal) (y : EReal) : UnitI :=
  open Classical in
  if h : ∃ x : UnitI, f x = y then Classical.choose h
  else if h' : ∃ z : UnitI, IsGLB {x : UnitI | y < f x} z then Classical.choose h'
  else ⟨0, le_rfl, zero_le_one⟩

def isTwoUninormUnit (e₁ a e₂ : UnitI) (U : UnitI → UnitI → UnitI) : Prop :=
  (∀ x y : UnitI, U x y = U y x) ∧
  (∀ x y z : UnitI, U (U x y) z = U x (U y z)) ∧
  (∀ x₁ x₂ y₁ y₂ : UnitI, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
  (∀ x : UnitI, x ≤ a → U e₁ x = x) ∧
  (∀ x : UnitI, a ≤ x → U e₂ x = x)

noncomputable def rem31iiiOp (f : UnitI → EReal) (a e₂ : UnitI) (x y : UnitI) : UnitI :=
  open Classical in
  if (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) then
    pinvIncUnit f (min (f x + f y) (f a))
  else if (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) then
    a
  else if (f e₂ < f x ∧ f e₂ < f y) ∨
          (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
          (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y) then
    pinvIncUnit f (max (f x) (f y))
  else
    pinvIncUnit f (min (f x) (f y))

def claim_1 : Prop :=
  ∀ (e₁ a e₂ : UnitI),
    e₁ ≤ a → a ≤ e₂ →
    ∀ (f : UnitI → EReal),
    Function.Injective f →
    Monotone f →
    f e₁ = 0 →
    (∀ x y : UnitI,
      ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
      min (f x + f y) (f a) ∈ Set.range f ∨ min (f x + f y) (f a) < f ⟨0, le_rfl, zero_le_one⟩) →
    isTwoUninormUnit e₁ a e₂ (rem31iiiOp f a e₂)

end Audit.A5169s20

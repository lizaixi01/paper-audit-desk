import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Interval.Set.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s18

open scoped Classical

variable {L : Type} [Lattice L] [BoundedOrder L]

def incomparableWith (e : L) : Set L := {x | ¬ x ≤ e ∧ ¬ e ≤ x}

-- Definition 2.3 on [0,e]. T is extended arbitrarily off the square of [0,e].
def isLowerTNorm (e : L) (T : L → L → L) : Prop :=
  let D := Set.Icc ⊥ e
  (∀ x ∈ D, ∀ y ∈ D, T x y ∈ D) ∧
  (∀ x ∈ D, ∀ y ∈ D, T x y = T y x) ∧
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, T (T x y) z = T x (T y z)) ∧
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≤ y → T x z ≤ T y z) ∧
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≤ y → T z x ≤ T z y) ∧
  (∀ x ∈ D, T e x = x)

-- Definition 2.6
def isInteriorMap (f : L → L) : Prop :=
  (∀ x, f x ≤ x) ∧ (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧ (∀ x, f (f x) = f x)

-- Definition 2.7
def isUninormAt (e : L) (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x y z, x ≤ y → U x z ≤ U y z) ∧
  (∀ x y z, x ≤ y → U z x ≤ U z y) ∧
  (∀ x, U e x = x)

-- Theorem 3.4, including the open endpoints on the four mixed rectangles.
noncomputable def twoInteriorU (e : L) (T : L → L → L) (f g : L → L) (x y : L) : L :=
  let I := incomparableWith e
  let A := Set.Ioo ⊥ e
  let B := Set.Ioo e ⊤
  if x ∈ Set.Ioc ⊥ e ∧ y ∈ Set.Ioc ⊥ e then T x y
  else if x ∈ I ∪ Set.Ioc e ⊤ ∧ y = e then x
  else if x = e ∧ y ∈ I ∪ Set.Ioc e ⊤ then y
  else if x ∈ B ∧ y ∈ A then f x ⊔ (x ⊓ e)
  else if x ∈ A ∧ y ∈ B then f y ⊔ (y ⊓ e)
  else if x ∈ I ∧ y ∈ A then g x ⊔ (x ⊓ e)
  else if x ∈ A ∧ y ∈ I then g y ⊔ (y ⊓ e)
  else if y = ⊥ ∨ x = ⊥ then ⊥
  else ⊤

-- The class U⁰_max from Section 2.
def inZeroMax (e : L) (U : L → L → L) : Prop :=
  isUninormAt e U ∧
  (∀ x ∈ Set.Ioo ⊥ e, ∀ y : L, y ∉ Set.Icc ⊥ e → U x y = y) ∧
  (∀ y : L, y ∉ Set.Icc ⊥ e → U ⊥ y = ⊥)

-- Proposition 3.9 as printed quantifies over all pairs, including x = y.
-- Restricting to distinct pairs would give a stronger proposition.
def allPairsIncomparable (S : Set L) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ∈ incomparableWith y

def claim_1 : Prop :=
  ∀ (A : Type) [Lattice A] [BoundedOrder A] (e : A) (T : A → A → A) (f g : A → A),
    e ≠ ⊥ → e ≠ ⊤ → isLowerTNorm e T → isInteriorMap f → isInteriorMap g →
    (∀ x : A, x ∉ Set.Icc ⊥ e → g x ≤ f x) →
    let U := twoInteriorU e T f g
    isUninormAt e U →
    ((∃ x y : A, Set.Ioo e ⊤ ⊆ ({x} : Set A) ∧ incomparableWith e ⊆ ({y} : Set A)) ∨
      (allPairsIncomparable (Set.Ioo e ⊤) ∧ allPairsIncomparable (incomparableWith e))) →
    inZeroMax e U

end Audit.A4907s18

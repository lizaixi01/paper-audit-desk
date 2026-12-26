import Mathlib.Data.EReal.Operations
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9817s1

open scoped Classical
variable {L : Type} [Lattice L] [BoundedOrder L]

def cmp (x y : L) : Prop := x ≤ y ∨ y ≤ x

def summ (f : L → EReal) (x z : L) : Prop :=
  f x ≠ 0 ∧ f z ≠ 0 ∧ ∃ b : L, f x = f z + f b ∧ 0 < f z * f b

def sameTerm (f : L → EReal) (x y : L) : Prop :=
  ∃ z, summ f x z ∧ summ f y z

def inBand (l h u : EReal) : Prop := l ≤ u ∧ u ≤ h

def box (l h u v : EReal) : Prop := inBand l h u ∧ inBand l h v

def fa (f : L → EReal) (a : L) (u : EReal) : Prop :=
  0 < u ∧ u < f a ∧ ∃ w, f w = u ∧ ¬ cmp w a

def invValue (f : L → EReal) (s : EReal) (z : L) : Prop :=
  f z = s ∨ (s ∉ Set.range f ∧ IsGLB {w | s < f w} z)

def hypotheses (f : L → EReal) (e a t : L) : Prop :=
  e ≤ a ∧ a ≤ t ∧ Function.Injective f ∧ Monotone f ∧ f e = 0 ∧
  ∀ x y : L,
    let u := f x
    let v := f y
    let reg := box 0 (f a) u v ∨ (u ≤ 0 ∧ v ≤ 0)
    (reg → min (u+v) (f a) ∈ Set.range f ∨ min (u+v) (f a) < f ⊥) ∧
    (reg → sameTerm f x y → cmp x y) ∧
    (u < 0 → 0 < v → v ≤ f a → x < e → cmp x y) ∧
    ((f a ≤ u ∧ u < v) ∨ (u < 0 ∧ 0 < f a ∧ f a ≤ v) → cmp x y) ∧
    (0 < u → u < f a → 0 < v → v < f a → 0 < u+v → u+v ≤ f a →
      ∀ z : L, f z = u+v → cmp z a)

def sourceRow (f : L → EReal) (a t x y z : L) : Prop :=
  let u := f x
  let v := f y
  let b := f a
  let c := f t
  if u ≤ 0 ∧ v ≤ 0 then invValue f (u+v) z
  else if box 0 b u v ∧ cmp x a ∧ cmp y a then invValue f (min (u+v) b) z
  else if (b < u ∧ inBand 0 b v) ∨ (inBand 0 b u ∧ b < v) ∨
    (inBand 0 b u ∧ fa f a v) ∨ (fa f a u ∧ inBand 0 b v) then z = a
  else if (c < u ∧ c < v) ∨ (c < u ∧ b < v ∧ v ≤ c) ∨
    (b < u ∧ u ≤ c ∧ c < v) then invValue f (max u v) z
  else invValue f (min u v) z

def altRow (f : L → EReal) (a t x y z : L) : Prop :=
  let u := f x
  let v := f y
  let b := f a
  let c := f t
  (((u ≤ 0 ∧ v ≤ 0) ∨ (box 0 b u v ∧ u+v ≤ b ∧ cmp x a ∧ cmp y a)) ∧ f z = u+v) ∨
  (u ≤ 0 ∧ v ≤ 0 ∧ u+v < f ⊥ ∧ z = ⊥) ∨
  (((box 0 b u v ∧ b ≤ u+v) ∨ (b ≤ u ∧ inBand 0 b v) ∨
      (inBand 0 b u ∧ b ≤ v) ∨ (inBand 0 b u ∧ fa f a v) ∨
      (fa f a u ∧ inBand 0 b v)) ∧ z = a) ∨
  (((u ≤ 0 ∧ 0 ≤ v) ∨ (c ≤ u ∧ inBand b c v) ∨ (box b c u v ∧ u ≤ v) ∨
      (c ≤ u ∧ c ≤ v ∧ v ≤ u)) ∧ z = x) ∨
  (((0 ≤ u ∧ v ≤ 0) ∨ (inBand b c u ∧ c ≤ v) ∨ (box b c u v ∧ v ≤ u) ∨
      (c ≤ u ∧ c ≤ v ∧ u ≤ v)) ∧ z = y)

def claim_1 : Prop :=
  ∀ (K : Type) [Lattice K] [BoundedOrder K] (f : K → EReal) (e a t : K),
    hypotheses f e a t → ∀ x y : K, ∃ w : K,
      (∀ z : K, sourceRow f a t x y z ↔ z = w) ∧
      (∀ z : K, altRow f a t x y z ↔ z = w)

end Audit.A9817s1

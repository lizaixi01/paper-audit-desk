import Mathlib.Data.EReal.Operations
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9817s2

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
  f z = s ∨ (s ∉ Set.range f ∧ IsLUB {w | s < f w} z)

def ga (f : L → EReal) (a : L) (u : EReal) : Prop :=
  f a < u ∧ u < 0 ∧ ∃ w, f w = u ∧ ¬ cmp w a

def hypotheses (f : L → EReal) (e a t : L) : Prop :=
  e ≤ a ∧ a ≤ t ∧ Function.Injective f ∧ Antitone f ∧ f e = 0 ∧
  ∀ x y : L,
    let u := f x
    let v := f y
    let reg := box (f a) 0 u v ∨ (0 ≤ u ∧ 0 ≤ v)
    (reg → max (u+v) (f a) ∈ Set.range f ∨ f ⊥ < max (u+v) (f a)) ∧
    (reg → sameTerm f x y → cmp x y) ∧
    (f a ≤ u → u < 0 → 0 < v → e < y → cmp x y) ∧
    ((v < u ∧ u ≤ f a) ∨ (u ≤ f a ∧ f a < 0 ∧ 0 < v) → cmp x y) ∧
    (f a < u → u < 0 → f a < v → v < 0 → f a ≤ u+v → u+v < 0 →
      ∀ z : L, f z = u+v → cmp z a)

def sourceRow (f : L → EReal) (a t x y z : L) : Prop :=
  let u := f x
  let v := f y
  let b := f a
  let c := f t
  if 0 ≤ u ∧ 0 ≤ v then invValue f (u+v) z
  else if box b 0 u v ∧ cmp x a ∧ cmp y a then invValue f (max (u+v) b) z
  else if (u < b ∧ inBand b 0 v) ∨ (inBand b 0 u ∧ v < b) ∨
    (inBand b 0 u ∧ ga f a v) ∨ (ga f a u ∧ inBand b 0 v) then z = a
  else if (u < c ∧ v < c) ∨ (u < c ∧ c ≤ v ∧ v < b) ∨
    (c ≤ u ∧ u < b ∧ v < c) then invValue f (min u v) z
  else invValue f (max u v) z

def altRow (f : L → EReal) (e a t x y z : L) : Prop :=
  let u := f x
  let v := f y
  let b := f a
  let c := f t
  (((0 ≤ u ∧ 0 ≤ v) ∨ (box b 0 u v ∧ b ≤ u+v ∧ cmp x a ∧ cmp y a)) ∧ f z = u+v) ∨
  (0 ≤ u ∧ 0 ≤ v ∧ f ⊥ ≤ u+v ∧ u+v < ⊤ ∧ z = ⊥) ∨
  (((inBand b (f e) u ∧ v ≤ b) ∨ (u ≤ b ∧ inBand b (f e) v) ∨
      (box 0 b u v ∧ cmp x a ∧ cmp y a) ∨ (inBand b 0 u ∧ fa f a v) ∨
      (fa f a u ∧ inBand b 0 v)) ∧ z = a) ∨
  (((0 ≤ u ∧ v ≤ 0) ∨ (inBand c b u ∧ v ≤ c) ∨ (box c b u v ∧ v ≤ u) ∨
      (u ≤ c ∧ v ≤ c ∧ v ≤ u)) ∧ z = x) ∨
  (((u ≤ 0 ∧ 0 ≤ v) ∨ (u ≤ c ∧ inBand c b v) ∨ (box c b u v ∧ u ≤ v) ∨
      (u ≤ c ∧ v ≤ c ∧ u ≤ v)) ∧ z = y)

def claim_1 : Prop :=
  ∀ (K : Type) [Lattice K] [BoundedOrder K] (f : K → EReal) (e a t : K),
    hypotheses f e a t → ∀ x y : K, ∃ w : K,
      (∀ z : K, sourceRow f a t x y z ↔ z = w) ∧
      (∀ z : K, altRow f e a t x y z ↔ z = w)

end Audit.A9817s2

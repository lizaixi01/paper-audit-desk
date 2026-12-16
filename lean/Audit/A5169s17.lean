import Mathlib.Data.EReal.Operations
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s17

open scoped Classical

def cmpL {L : Type} [Lattice L] (x y : L) : Prop := x ≤ y ∨ y ≤ x

def addPart {L : Type} (f : L → EReal) (s u : EReal) : Prop :=
  s ≠ 0 ∧ u ≠ 0 ∧ ∃ b, s = u + f b ∧ 0 < u * f b

def loBand (t u : EReal) : Prop := 0 ≤ u ∧ u ≤ t

def bothBand (t u v : EReal) : Prop :=
  (loBand t u ∧ loBand t v) ∨ (u ≤ 0 ∧ v ≤ 0)

def setupA {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (e a : L) : Prop :=
  Function.Injective f ∧ Monotone f ∧ f e = 0 ∧
  ∀ x y, (bothBand (f a) (f x) (f y) →
    (min (f x + f y) (f a) ∈ Set.range f ∨ min (f x + f y) (f a) < f ⊥) ∧
    ((∃ z, addPart f (f x) (f z) ∧ addPart f (f y) (f z)) → cmpL x y)) ∧
  (f x < 0 → 0 < f y → f y ≤ f a → x < e → cmpL x y)

def lawsA {L : Type} [Lattice L] (u : L → L → L) : Prop :=
  (∀ x y, u x y = u y x) ∧ (∀ x y z, u (u x y) z = u x (u y z)) ∧
  (∀ y, Monotone (fun x => u x y)) ∧ (∀ x, Monotone (u x))

noncomputable def backA {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal)
    (s : EReal) : L :=
  if h : ∃ x, f x = s then Classical.choose h
  else if s < f ⊥ then ⊥ else ⊤

def fullA {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (e a : L) : Prop :=
  setupA f e a ∧ ∀ x y,
    ((f a ≤ f x ∧ f x < f y ∨ f x < 0 ∧ 0 < f a ∧ f a ≤ f y) → cmpL x y) ∧
    (0 < f x → f x < f a → 0 < f y → f y < f a →
      0 < f x + f y → f x + f y ≤ f a → ∀ z, f z = f x + f y → cmpL z a)

def extraA {L : Type} [Lattice L] (f : L → EReal) (a x : L) : Prop :=
  0 < f x ∧ f x < f a ∧ ¬ cmpL x a

noncomputable def makeA {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal)
    (a b x y : L) : L :=
  let mid := fun z => loBand (f a) (f z)
  let side := fun z => f a < f z ∨ extraA f a z
  if f x ≤ 0 ∧ f y ≤ 0 then backA f (f x + f y)
  else if mid x ∧ mid y ∧ cmpL x a ∧ cmpL y a then backA f (min (f x + f y) (f a))
  else if side x ∧ mid y ∨ mid x ∧ side y then a
  else if f a < f x ∧ f a < f y ∧ (f b < f x ∨ f b < f y) then backA f (max (f x) (f y))
  else backA f (min (f x) (f y))

def twoA {L : Type} [Lattice L] (u : L → L → L) (e a b : L) : Prop :=
  lawsA u ∧ (∀ x, x ≤ a → u e x = x) ∧ (∀ x, a ≤ x → u b x = x)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e a b : L) (f : L → EReal),
    e ≤ a → a ≤ b → fullA f e a → ∀ x y,
    let r := makeA f a b x y
    let s := f x + f y
    let p := f x
    let q := f y
    let t := f a
    let v := f b
    let mid := loBand t
    let low := p ≤ 0 ∧ q ≤ 0
    let inside := mid p ∧ mid q ∧ cmpL x a ∧ cmpL y a
    (((low ∨ (inside ∧ s ≤ t)) ∧ s ∈ Set.range f) → f r = s) ∧
    (low → s < f ⊥ → r = ⊥) ∧
    ((mid p ∧ mid q ∧ t ≤ s ∨ t ≤ p ∧ mid q ∨ mid p ∧ t ≤ q ∨
      mid p ∧ extraA f a y ∨ extraA f a x ∧ mid q) → r = a) ∧
    ((p ≤ 0 ∧ 0 ≤ q ∨ v ≤ p ∧ t ≤ q ∧ q ≤ v ∨
      t ≤ p ∧ p ≤ q ∧ q ≤ v ∨ v ≤ q ∧ q ≤ p) → r = x) ∧
    ((q ≤ 0 ∧ 0 ≤ p ∨ v ≤ q ∧ t ≤ p ∧ p ≤ v ∨
      t ≤ q ∧ q ≤ p ∧ p ≤ v ∨ v ≤ p ∧ p ≤ q) → r = y)

end Audit.A5169s17

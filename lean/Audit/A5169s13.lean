import Mathlib.Data.EReal.Operations
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s13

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

def loBandD (t u : EReal) : Prop := 0 ≥ u ∧ u ≥ t

def bothBandD (t u v : EReal) : Prop :=
  (loBandD t u ∧ loBandD t v) ∨ (u ≥ 0 ∧ v ≥ 0)

def setupAD {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (e a : L) : Prop :=
  Function.Injective f ∧ Antitone f ∧ f e = 0 ∧
  ∀ x y, (bothBandD (f a) (f x) (f y) →
    (max (f x + f y) (f a) ∈ Set.range f ∨ max (f x + f y) (f a) > f ⊥) ∧
    ((∃ z, addPart f (f x) (f z) ∧ addPart f (f y) (f z)) → cmpL x y)) ∧
  (f y > 0 → 0 > f x → f a ≤ f x → e < y → cmpL x y)

noncomputable def backAD {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal)
    (s : EReal) : L :=
  if h : ∃ x, f x = s then Classical.choose h
  else if s > f ⊥ then ⊥ else ⊤

def fullAD {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal) (e a : L) : Prop :=
  setupAD f e a ∧ ∀ x y,
    ((f a ≥ f x ∧ f x > f y ∨ f y > 0 ∧ 0 > f a ∧ f a ≥ f x) → cmpL x y) ∧
    (0 > f x → f x > f a → 0 > f y → f y > f a →
      0 > f x + f y → f x + f y ≥ f a → ∀ z, f z = f x + f y → cmpL z a)

def extraAD {L : Type} [Lattice L] (f : L → EReal) (a x : L) : Prop :=
  0 > f x ∧ f x > f a ∧ ¬ cmpL x a

noncomputable def makeAD {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal)
    (a b x y : L) : L :=
  let mid := fun z => loBandD (f a) (f z)
  let side := fun z => f a > f z ∨ extraAD f a z
  if f x ≥ 0 ∧ f y ≥ 0 then backAD f (f x + f y)
  else if mid x ∧ mid y ∧ cmpL x a ∧ cmpL y a then backAD f (max (f x + f y) (f a))
  else if side x ∧ mid y ∨ mid x ∧ side y then a
  else if f a > f x ∧ f a > f y ∧ (f b > f x ∨ f b > f y) then backAD f (min (f x) (f y))
  else backAD f (max (f x) (f y))


noncomputable def part1 {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal)
    (a : L) (x y : L) : L :=
  let p := f x
  let q := f y
  let mid := loBand (f a)
  let side := fun z => (f a ≤ f z ∧ f z < ⊤) ∨ extraA f a z
  if p ≤ 0 ∧ q ≤ 0 then backA f (p + q)
  else if mid p ∧ mid q ∧ cmpL x a ∧ cmpL y a then backA f (min (p + q) (f a))
  else if side x ∧ mid q ∨ side y ∧ mid p then a
  else backA f (min p q)

noncomputable def part2 {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal)
    (a : L) (x y : L) : L :=
  let p := f x
  let q := f y
  let mid := loBandD (f a)
  let side := fun z => f z < f a ∨ extraAD f a z
  if 0 < p ∧ 0 < q then backAD f (p + q)
  else if mid p ∧ mid q ∧ cmpL x a ∧ cmpL y a then backAD f (max (p + q) (f a))
  else if side x ∧ mid q ∨ side y ∧ mid p then a
  else backAD f (max p q)

noncomputable def part3 {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal)
    (a : L) (b : L) (x y : L) : L :=
  let p := f x
  let q := f y
  let mid := loBand (f a)
  let side := fun z => (f a ≤ f z ∧ f z < ⊤) ∨ extraA f a z
  if mid p ∧ mid q ∧ cmpL x a ∧ cmpL y a then backA f (min (p + q) (f a))
  else if side x ∧ mid q ∨ side y ∧ mid p then a
  else if f a ≤ p ∧ p ≤ f b ∧ f a ≤ q ∧ q ≤ f b then backA f (min p q)
  else backA f (max p q)

noncomputable def part4 {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal)
    (a : L) (b : L) (x y : L) : L :=
  let p := f x
  let q := f y
  let mid := loBandD (f a)
  let side := fun z => f z < f a ∨ extraAD f a z
  if mid p ∧ mid q ∧ cmpL x a ∧ cmpL y a then backAD f (max (p + q) (f a))
  else if side x ∧ mid q ∨ side y ∧ mid p then a
  else if f b ≤ p ∧ p ≤ f a ∧ f b ≤ q ∧ q ≤ f a then backAD f (max p q)
  else backAD f (min p q)

noncomputable def part5 {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal)
    (a : L) (x y : L) : L :=
  let p := f x
  let q := f y
  let mid := loBand (f a)
  let side := fun z => (f a ≤ f z ∧ f z < ⊤) ∨ extraA f a z
  if mid p ∧ mid q ∧ cmpL x a ∧ cmpL y a then backA f (min (p + q) (f a))
  else if side x ∧ mid q ∨ side y ∧ mid p then a
  else backA f (min p q)

noncomputable def part6 {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal)
    (a : L) (x y : L) : L :=
  let p := f x
  let q := f y
  let mid := loBandD (f a)
  let side := fun z => f z < f a ∨ extraAD f a z
  if mid p ∧ mid q ∧ cmpL x a ∧ cmpL y a then backAD f (max (p + q) (f a))
  else if side x ∧ mid q ∨ side y ∧ mid p then a
  else backAD f (max p q)

noncomputable def part7 {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal)
    (x y : L) : L :=
  let p := f x
  let q := f y
  if (p ≤ 0 ∧ q ≤ 0) ∨ (0 ≤ p ∧ 0 ≤ q) then backA f (p + q)
  else backA f (min p q)

noncomputable def part8 {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal)
    (x y : L) : L :=
  let p := f x
  let q := f y
  if (p ≤ 0 ∧ q ≤ 0) ∨ (0 ≤ p ∧ 0 ≤ q) then backAD f (p + q)
  else backAD f (max p q)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (f : L → EReal),
    (∀ e a, e ≤ a → fullA f e a → e < a ∧ twoA (part1 f a) e a ⊤) ∧
    (∀ e a, e ≤ a → fullAD f e a → e < a ∧ twoA (part2 f a) e a ⊤) ∧
    (∀ a b, a ≤ b → fullA f ⊥ a → twoA (part3 f a b) ⊥ a b) ∧
    (∀ a b, a ≤ b → fullAD f ⊥ a → twoA (part4 f a b) ⊥ a b) ∧
    (∀ a, fullA f ⊥ a → twoA (part5 f a) ⊥ a ⊤) ∧
    (∀ a, fullAD f ⊥ a → twoA (part6 f a) ⊥ a ⊤) ∧
    (∀ e, setupA f e ⊤ → lawsA (part7 f) ∧ ∀ x, part7 f x e = x) ∧
    (∀ e, setupAD f e ⊤ → lawsA (part8 f) ∧ ∀ x, part8 f x e = x)

end Audit.A5169s13

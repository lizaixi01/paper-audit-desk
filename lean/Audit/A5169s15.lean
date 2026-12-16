import Mathlib.Data.EReal.Operations
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s15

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

noncomputable def edgeA {L : Type} [Lattice L] [BoundedOrder L] (f : L → EReal)
    (x y : L) : L :=
  if (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) then backA f (f x + f y)
  else backA f (min (f x) (f y))

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (f : L → EReal),
    setupA f ⊥ ⊤ → lawsA (edgeA f) ∧ ∀ x, edgeA f x ⊥ = x

end Audit.A5169s15

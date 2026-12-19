import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s20

open scoped Classical

universe u
variable {L : Type u} [Lattice L] [BoundedOrder L]

def separate (e x : L) := ¬ x ≤ e ∧ ¬ e ≤ x
def lo (e x : L) := ⊥ < x ∧ x < e
def hi (e x : L) := e < x ∧ x < ⊤

-- Operations on an interval are represented by arbitrary extensions
-- to L. The axioms, including closure, only use the interval.
def combineOn (p : L → Prop) (e : L) (f : L → L → L) : Prop :=
  (∀ x, p x → f e x = x) ∧
  (∀ x y, p x → p y → p (f x y)) ∧
  (∀ x y, p x → p y → f x y = f y x) ∧
  (∀ x y z, p x → p y → p z → f (f x y) z = f x (f y z)) ∧
  ∀ a b c d, p a → p b → p c → p d → a ≤ c → b ≤ d → f a b ≤ f c d

def inside (I : L → L) : Prop :=
  (∀ x, I x ≤ x) ∧ (∀ x y, I (x ⊓ y) = I x ⊓ I y) ∧ ∀ x, I (I x) = I x

def unin (e : L) (f : L → L → L) : Prop :=
  (∀ x, f e x = x) ∧ (∀ x y, f x y = f y x) ∧
  (∀ x y z, f (f x y) z = f x (f y z)) ∧
  ∀ a b c d, a ≤ c → b ≤ d → f a b ≤ f c d

noncomputable def fromInside (e : L) (T : L → L → L) (I : L → L) (x y : L) : L :=
  if (⊥ < x ∧ x ≤ e) ∧ (⊥ < y ∧ y ≤ e) then T x y
  else if ((separate e x ∨ e < x) ∧ y = e) ∨ (hi e x ∧ lo e y) then x
  else if (x = e ∧ (separate e y ∨ e < y)) ∨ (lo e x ∧ hi e y) then y
  else if separate e x ∧ lo e y then I x ⊔ (x ⊓ e)
  else if lo e x ∧ separate e y then I y ⊔ (y ⊓ e)
  else if x = ⊥ ∨ y = ⊥ then ⊥
  else ⊤

def claim_1 : Prop :=
  ∀ (L : Type u) [Lattice L] [BoundedOrder L] (e : L) (T : L → L → L) (I : L → L),
    ⊥ < e → e < ⊤ → combineOn (· ≤ e) e T → inside I →
    let good := ∀ x, separate e x → ¬ I x ≤ e
    let positive := ∀ x y, lo e x → lo e y → ⊥ < T x y
    let U := fromInside e T I
    (good → (unin e U ↔ positive)) ∧
    ((∃ x, lo e x) → (unin e U ↔ positive ∧ good))

end Audit.A4907s20

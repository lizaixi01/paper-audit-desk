import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s41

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

-- Theorem 3.4 with int1 the identity, int2 = I.
noncomputable def specialized (e : L) (T : L → L → L) (I : L → L) (x y : L) : L :=
  if (⊥ < x ∧ x ≤ e) ∧ (⊥ < y ∧ y ≤ e) then T x y
  else if (separate e x ∨ e < x) ∧ y = e then x
  else if x = e ∧ (separate e y ∨ e < y) then y
  else if hi e x ∧ lo e y then x ⊔ (x ⊓ e)
  else if lo e x ∧ hi e y then y ⊔ (y ⊓ e)
  else if separate e x ∧ lo e y then I x ⊔ (x ⊓ e)
  else if lo e x ∧ separate e y then I y ⊔ (y ⊓ e)
  else if x = ⊥ ∨ y = ⊥ then ⊥
  else ⊤

-- Reverse the order in the printed Proposition 3.8, p. 17. The y-row
-- contains ]e,1[ × ]e,1[, so its dual has lo × lo. In the overlap the
-- first applicable row is used. Do not silently swap the second interval.
noncomputable def printedDual (e : L) (T : L → L → L) (I : L → L) (x y : L) : L :=
  if (⊥ < x ∧ x ≤ e) ∧ (⊥ < y ∧ y ≤ e) then T x y
  else if ((e < x ∨ separate e x) ∧ y = e) ∨ (hi e x ∧ lo e y) then x
  else if (x = e ∧ (e < y ∨ separate e y)) ∨ (lo e x ∧ lo e y) then y
  else if separate e x ∧ lo e y then I x ⊔ (x ⊓ e)
  else if lo e x ∧ separate e y then I y ⊔ (y ⊓ e)
  else if x = ⊥ ∨ y = ⊥ then ⊥
  else ⊤

def claim_1 : Prop :=
  ∀ (L : Type u) [Lattice L] [BoundedOrder L] (e : L) (T : L → L → L) (I : L → L),
    ⊥ < e → e < ⊤ → combineOn (· ≤ e) e T → inside I →
    ∀ x y, specialized e T I x y = printedDual e T I x y

end Audit.A4907s41

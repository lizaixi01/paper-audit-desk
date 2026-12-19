import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s22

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

def exterior (c : L → L) : Prop :=
  (∀ x, x ≤ c x) ∧ (∀ x y, c (x ⊔ y) = c x ⊔ c y) ∧ ∀ x, c (c x) = c x

noncomputable def crossVal (e : L) (c d : L → L) (x y : L) : L :=
  if lo e x ∧ e < y then c x ⊓ (x ⊔ e)
  else if e < x ∧ lo e y then c y ⊓ (y ⊔ e)
  else if separate e x ∧ e < y then d x ⊓ (x ⊔ e)
  else if e < x ∧ separate e y then d y ⊓ (y ⊔ e)
  else ⊥

noncomputable def theorem31 (e : L) (S : L → L → L) (c d : L → L) (x y : L) : L :=
  if e ≤ x ∧ e ≤ y then S x y
  else if (separate e x ∨ lo e x) ∧ y = e then x
  else if x = e ∧ (separate e y ∨ lo e y) then y
  else crossVal e c d x y

noncomputable def table31 (e : L) (S : L → L → L) (c d : L → L) (x y : L) : L :=
  if e < x ∧ e < y then S x y
  else if x = e ∧ y = e then e
  else if (x ≠ ⊥ ∧ x ≠ e) ∧ y = e then x
  else if x = e ∧ (y ≠ ⊥ ∧ y ≠ e) then y
  else crossVal e c d x y

-- Identity of the two defining tables on the data of Theorem 3.1.
def claim_1 : Prop :=
  ∀ (L : Type u) [Lattice L] [BoundedOrder L] (e : L) (S : L → L → L) (c d : L → L),
    ⊥ < e → e < ⊤ → combineOn (e ≤ ·) e S → exterior c → exterior d →
    (∀ x, ¬ e ≤ x → c x ≤ d x) → ∀ x y, theorem31 e S c d x y = table31 e S c d x y

end Audit.A4907s22

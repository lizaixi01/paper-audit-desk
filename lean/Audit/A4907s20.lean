import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s20

-- Definitions 2.3 and 2.7 share these laws. For the t-norm the unit
-- is the top of the interval [0,e], represented by the subtype x ≤ e.
def uninormLawsAt {A : Type} [LE A] (a : A) (F : A → A → A) : Prop :=
  (∀ x y, F x y = F y x) ∧
  (∀ x y z, F x (F y z) = F (F x y) z) ∧
  (∀ x y z, x ≤ y → F x z ≤ F y z) ∧
  (∀ x y z, x ≤ y → F z x ≤ F z y) ∧
  (∀ x, F a x = x)

def interiorLaws {L : Type} [Lattice L] (f : L → L) : Prop :=
  (∀ x, f x ≤ x) ∧
  (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧
  (∀ x, f (f x) = f x)

def inIe {L : Type} [Lattice L] (e x : L) : Prop :=
  ¬ x ≤ e ∧ ¬ e ≤ x

open scoped Classical

noncomputable def operation311 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : {x : L // x ≤ e} → {x : L // x ≤ e} → {x : L // x ≤ e})
    (f : L → L) (x y : L) : L :=
  let low := fun a : L => ⊥ < a ∧ a < e
  let high := fun a : L => e < a ∧ a < ⊤
  if h : (⊥ < x ∧ x ≤ e) ∧ (⊥ < y ∧ y ≤ e) then
    (T ⟨x, h.1.2⟩ ⟨y, h.2.2⟩).val
  else if ((inIe e x ∨ e < x) ∧ y = e) ∨ (high x ∧ low y) then x
  else if (x = e ∧ (inIe e y ∨ e < y)) ∨ (low x ∧ high y) then y
  else if inIe e x ∧ low y then f x ⊔ (x ⊓ e)
  else if low x ∧ inIe e y then f y ⊔ (y ⊓ e)
  else if y = ⊥ ∨ x = ⊥ then ⊥
  else ⊤

-- Proposition 3.11, parts (1) and (2).
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L)
    (T : {x : L // x ≤ e} → {x : L // x ≤ e} → {x : L // x ≤ e}) (f : L → L),
    e ≠ ⊥ → e ≠ ⊤ → uninormLawsAt (⟨e, le_rfl⟩ : {x : L // x ≤ e}) T →
    interiorLaws f →
    let U := operation311 e T f
    let outside := ∀ x, inIe e x → ¬ f x ≤ e
    let positive := ∀ x y : {a : L // a ≤ e},
      ⊥ < x.val → x.val < e → ⊥ < y.val → y.val < e → ⊥ < (T x y).val
    (outside → (uninormLawsAt e U ↔ positive)) ∧
    ((∃ x : L, ⊥ < x ∧ x < e) → (uninormLawsAt e U ↔ positive ∧ outside))

end Audit.A4907s20

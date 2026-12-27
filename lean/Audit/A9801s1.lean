import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Hom.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9801s1

open scoped Classical

def neutralLaw {A : Type} [PartialOrder A] (u : A) (V : A → A → A) : Prop :=
  (∀ x y, V x y = V y x) ∧
  (∀ x y z, V (V x y) z = V x (V y z)) ∧
  (∀ x y z, x ≤ y → V x z ≤ V y z) ∧
  (∀ x y z, x ≤ y → V z x ≤ V z y) ∧
  (∀ x, V u x = x)

def apart {L : Type} [PartialOrder L] (x y : L) : Prop :=
  ¬ x ≤ y ∧ ¬ y ≤ x

def separated {L : Type} [Lattice L] [BoundedOrder L] (e : L) : Prop :=
  ∀ x y : L, apart x e → ⊥ < y → y ≤ e → apart x y

abbrev upperPart {L : Type} [PartialOrder L] (e : L) := {x : L // e ≤ x}

noncomputable def eqFiveTwo {L : Type} [Lattice L] [BoundedOrder L] (e : L)
    (S : upperPart e → upperPart e → upperPart e) (x y : L) : L :=
  if h : e ≤ x ∧ e ≤ y then (S ⟨x,h.1⟩ ⟨y,h.2⟩).val
  else if e ≤ x ∧ apart y e then y
  else if apart x e ∧ e ≤ y then x
  else if (x < e ∧ apart y e) ∨ (apart x e ∧ y < e) then ⊥
  else if (x < e ∧ e ≤ y) ∨ (e ≤ x ∧ y < e) ∨ (apart x e ∧ apart y e) then x ⊓ y
  else x ⊔ y

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L),
    e ≠ ⊥ → e ≠ ⊤ → separated e →
    ∀ S : upperPart e → upperPart e → upperPart e,
      neutralLaw (⟨e,le_rfl⟩ : upperPart e) S →
      neutralLaw e (eqFiveTwo e S)

end Audit.A9801s1

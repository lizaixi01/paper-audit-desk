import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s41

-- Lower operation of Theorem 3.6 with int₁ equal to the identity.
noncomputable def lowerId {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (i : L → L) (x y : L) : L := by
  classical
  let inc := fun z => ¬ z ≤ e ∧ ¬ e ≤ z
  let lo := fun z => ⊥ < z ∧ z < e
  let hi := fun z => e < z ∧ z < ⊤
  exact if (⊥ < x ∧ x ≤ e) ∧ (⊥ < y ∧ y ≤ e) then T x y
    else if (inc x ∨ e < x) ∧ y = e then x
    else if x = e ∧ (inc y ∨ e < y) then y
    else if hi x ∧ lo y then x ⊔ (x ⊓ e)
    else if lo x ∧ hi y then y ⊔ (y ⊓ e)
    else if inc x ∧ lo y then i x ⊔ (x ⊓ e)
    else if lo x ∧ inc y then i y ⊔ (y ⊓ e)
    else if x = ⊥ ∨ y = ⊥ then ⊥ else ⊤

-- Upper operation in the cited proposition, in the printed case order.
noncomputable def upperPrinted {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (S : L → L → L) (c : L → L) (x y : L) : L := by
  classical
  let inc := fun z => ¬ z ≤ e ∧ ¬ e ≤ z
  let lo := fun z => ⊥ < z ∧ z < e
  let hi := fun z => e < z ∧ z < ⊤
  exact if (e ≤ x ∧ x < ⊤) ∧ (e ≤ y ∧ y < ⊤) then S x y
    else if ((x < e ∨ inc x) ∧ y = e) ∨ (lo x ∧ hi y) then x
    else if (x = e ∧ (y < e ∨ inc y)) ∨ (hi x ∧ hi y) then y
    else if inc x ∧ hi y then c x ⊓ (x ⊔ e)
    else if hi x ∧ inc y then c y ⊓ (y ⊔ e)
    else if x = ⊤ ∨ y = ⊤ then ⊤ else ⊥

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L), ⊥ < e → e < ⊤ →
    ∀ (T : L → L → L),
    (∀ x ≤ e, ∀ y ≤ e, T x y ≤ e) →
    (∀ x ≤ e, ∀ y ≤ e, T x y = T y x) →
    (∀ x ≤ e, ∀ y ≤ e, ∀ z ≤ e, T (T x y) z = T x (T y z)) →
    (∀ x ≤ e, ∀ y ≤ e, ∀ z ≤ e, x ≤ y → T x z ≤ T y z) →
    (∀ x ≤ e, T e x = x) →
    ∀ (i : L → L), (∀ x, i x ≤ x) →
    (∀ x y, i (x ⊓ y) = i x ⊓ i y) → (∀ x, i (i x) = i x) →
    lowerId e T i = upperPrinted (L := Lᵒᵈ) e T i

end Audit.A4907s41

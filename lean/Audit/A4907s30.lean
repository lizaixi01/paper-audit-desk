import Mathlib.Order.Defs.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s30

open scoped Classical

def r310Inc {L : Type} [Lattice L] (e x : L) : Prop :=
  ¬ x ≤ e ∧ ¬ e ≤ x

def r310Interior {L : Type} [Lattice L] (i : L → L) : Prop :=
  (∀ x, i x ≤ x) ∧
  (∀ x y, i (x ⊓ y) = i x ⊓ i y) ∧
  (∀ x, i (i x) = i x)

-- Only the restriction of T to [0,e] is used.
def r310Norm {L : Type} [Lattice L] (e : L) (T : L → L → L) : Prop :=
  (∀ x y, x ≤ e → y ≤ e → T x y ≤ e) ∧
  (∀ x y, x ≤ e → y ≤ e → T x y = T y x) ∧
  (∀ x y z, x ≤ e → y ≤ e → z ≤ e → T (T x y) z = T x (T y z)) ∧
  (∀ x y z, x ≤ y → y ≤ e → z ≤ e → T x z ≤ T y z ∧ T z x ≤ T z y) ∧
  (∀ x, x ≤ e → T e x = x)

def r310Uninorm {L : Type} [Lattice L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x y z, x ≤ y → U x z ≤ U y z ∧ U z x ≤ U z y) ∧
  (∀ x, U e x = x)

-- Theorem 3.4, including the half-open square ]0,e]².
noncomputable def r310Construct {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (int₁ int₂ : L → L) (x y : L) : L :=
  if ⊥ < x ∧ x ≤ e ∧ ⊥ < y ∧ y ≤ e then T x y
  else if (r310Inc e x ∨ e < x) ∧ y = e then x
  else if x = e ∧ (r310Inc e y ∨ e < y) then y
  else if e < x ∧ x < ⊤ ∧ ⊥ < y ∧ y < e then int₁ x ⊔ (x ⊓ e)
  else if ⊥ < x ∧ x < e ∧ e < y ∧ y < ⊤ then int₁ y ⊔ (y ⊓ e)
  else if r310Inc e x ∧ ⊥ < y ∧ y < e then int₂ x ⊔ (x ⊓ e)
  else if ⊥ < x ∧ x < e ∧ r310Inc e y then int₂ y ⊔ (y ⊓ e)
  else if y = ⊥ ∨ x = ⊥ then ⊥
  else ⊤

-- The six columns of Figure 7, from left to right.
def r310Row {L : Type} [Lattice L] [BoundedOrder L]
    (e x value atBot below atE above atTop inc : L) : Prop :=
  (x = ⊥ → value = atBot) ∧
  (⊥ < x ∧ x < e → value = below) ∧
  (x = e → value = atE) ∧
  (e < x ∧ x < ⊤ → value = above) ∧
  (x = ⊤ → value = atTop) ∧
  (r310Inc e x → value = inc)

-- Remark 3.10. Read the rows from top to bottom, with the legend of Remark 3.6.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (T : L → L → L) (int₁ int₂ : L → L),
    e ≠ ⊥ → e ≠ ⊤ → r310Norm e T → r310Interior int₁ → r310Interior int₂ →
    (∀ x, ¬ x ≤ e → int₂ x ≤ int₁ x) →
    r310Uninorm e (r310Construct e T int₁ int₂) →
    ∀ x y : L,
      let row := r310Row e x (r310Construct e T int₁ int₂ x y)
      (r310Inc e y → row ⊥ (int₂ y ⊔ (y ⊓ e)) y ⊤ ⊤ ⊤) ∧
      (y = ⊤ → row ⊥ ⊤ ⊤ ⊤ ⊤ ⊤) ∧
      (e < y ∧ y < ⊤ → row ⊥ (int₁ y ⊔ (y ⊓ e)) y ⊤ ⊤ ⊤) ∧
      (y = e → row x x e x ⊤ x) ∧
      (⊥ < y ∧ y < e → row ⊥ (T x y) y (int₁ x ⊔ (x ⊓ e)) ⊤ (int₂ x ⊔ (x ⊓ e))) ∧
      (y = ⊥ → row ⊥ ⊥ y ⊥ ⊥ ⊥)

end Audit.A4907s30

import Mathlib.Order.BoundedOrder.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s23

open scoped Classical

def rmInc {L : Type} [Lattice L] (e x : L) : Prop :=
  ¬ x ≤ e ∧ ¬ e ≤ x

def rmInterior {L : Type} [Lattice L] (i : L → L) : Prop :=
  (∀ x, i x ≤ x) ∧
  (∀ x y, i (x ⊓ y) = i x ⊓ i y) ∧
  (∀ x, i (i x) = i x)

-- T is extended arbitrarily outside [⊥,e]². Only its restriction is used.
def rmTnorm {L : Type} [Lattice L] (e : L) (T : L → L → L) : Prop :=
  (∀ x y, x ≤ e → y ≤ e → T x y ≤ e) ∧
  (∀ x y, x ≤ e → y ≤ e → T x y = T y x) ∧
  (∀ x y z, x ≤ e → y ≤ e → z ≤ e → T (T x y) z = T x (T y z)) ∧
  (∀ x y z, x ≤ e → y ≤ e → z ≤ e → x ≤ y → T x z ≤ T y z ∧ T z x ≤ T z y) ∧
  (∀ x, x ≤ e → T e x = x)

def rmUninorm {L : Type} [Lattice L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x y z, x ≤ y → U x z ≤ U y z ∧ U z x ≤ U z y) ∧
  (∀ x, U e x = x)

def rmUpper {L : Type} [Lattice L] [BoundedOrder L] (e x : L) : Prop :=
  e < x ∧ x < ⊤

noncomputable def rmThm32 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (i₁ i₂ : L → L) (x y : L) : L :=
  if x ≤ e ∧ y ≤ e then T x y
  else if (rmInc e x ∨ rmUpper e x) ∧ y = e then x
  else if x = e ∧ (rmInc e y ∨ rmUpper e y) then y
  else if rmInc e x ∧ y < e then i₂ x ⊔ (x ⊓ e)
  else if x < e ∧ rmInc e y then i₂ y ⊔ (y ⊓ e)
  else if rmUpper e x ∧ y < e then i₁ x ⊔ (x ⊓ e)
  else if x < e ∧ rmUpper e y then i₁ y ⊔ (y ⊓ e)
  else ⊤

-- Remark 3.5, including the explicit union of the cells with value ⊤ in Fig. 4.
def rmFig4 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (i₁ i₂ : L → L) (U : L → L → L) : Prop :=
  ∀ x y,
    (x < e ∧ y < e → U x y = T x y) ∧
    (x = e ∧ y = e → U x y = e) ∧
    ((x ≠ e ∧ x ≠ ⊤) ∧ y = e → U x y = x) ∧
    (x = e ∧ (y ≠ e ∧ y ≠ ⊤) → U x y = y) ∧
    (rmInc e x ∧ y < e → U x y = i₂ x ⊔ (x ⊓ e)) ∧
    (x < e ∧ rmInc e y → U x y = i₂ y ⊔ (y ⊓ e)) ∧
    (rmUpper e x ∧ y < e → U x y = i₁ x ⊔ (x ⊓ e)) ∧
    (x < e ∧ rmUpper e y → U x y = i₁ y ⊔ (y ⊓ e)) ∧
    (x = ⊤ ∨ y = ⊤ ∨ (rmInc e x ∧ rmInc e y) ∨
      ((rmInc e x ∨ rmUpper e x) ∧ rmUpper e y) ∨
      (rmUpper e x ∧ (rmInc e y ∨ rmUpper e y)) → U x y = ⊤)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (T : L → L → L) (i₁ i₂ : L → L),
    e ≠ ⊥ → e ≠ ⊤ → rmTnorm e T → rmInterior i₁ → rmInterior i₂ →
    (∀ x, ¬ x ≤ e → i₂ x ≤ i₁ x) →
    rmUninorm e (rmThm32 e T i₁ i₂) →
    rmFig4 e T i₁ i₂ (rmThm32 e T i₁ i₂)

end Audit.A4907s23

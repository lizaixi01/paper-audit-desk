import Mathlib.Order.BoundedOrder.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s26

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

def rmRegion {L : Type} [Lattice L] [BoundedOrder L] (e x : L) : Prop :=
  rmInc e x ∨ (e < x ∧ x < ⊤)

noncomputable def rmProp34 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (i : L → L) (x y : L) : L :=
  if x ≤ e ∧ y ≤ e then T x y
  else if rmRegion e x ∧ y = e then x
  else if x = e ∧ rmRegion e y then y
  else if rmRegion e x ∧ y < e then i x ⊔ (x ⊓ e)
  else if x < e ∧ rmRegion e y then i y ⊔ (y ⊓ e)
  else ⊤

noncomputable def rmUt {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (x y : L) : L :=
  if x ≤ e ∧ y ≤ e then T x y
  else if (rmInc e x ∨ e < x) ∧ y ≤ e then x
  else if x ≤ e ∧ (rmInc e y ∨ e < y) then y
  else ⊤

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (T : L → L → L) (i : L → L),
    e ≠ ⊥ → e ≠ ⊤ → rmTnorm e T → rmInterior i → (∀ x, i x = x) →
    (∀ x, rmRegion e x → i x ⊔ (x ⊓ e) = x ∧ i x = x ∧ ¬ i x ≤ e) ∧
    rmUninorm e (rmProp34 e T i) ∧
    rmProp34 e T i = rmUt e T

end Audit.A4907s26

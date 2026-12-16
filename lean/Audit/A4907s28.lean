import Mathlib.Order.BoundedOrder.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s28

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

noncomputable def rmProp35 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (i : L → L) (x y : L) : L :=
  if x ≤ e ∧ y ≤ e then T x y
  else if (e < x ∧ y ≤ e) ∨ (rmInc e x ∧ y = e) then x
  else if (x ≤ e ∧ e < y) ∨ (x = e ∧ rmInc e y) then y
  else if rmInc e x ∧ y < e then i x ⊔ (x ⊓ e)
  else if x < e ∧ rmInc e y then i y ⊔ (y ⊓ e)
  else ⊤

def rmMax {L : Type} [Lattice L] (e : L) (U : L → L → L) : Prop :=
  rmUninorm e U ∧ ∀ x y, x < e → ¬ y ≤ e → U x y = y

def rmRevMin {L : Type} [Lattice L] (e : L) (U : L → L → L) : Prop :=
  rmUninorm e U ∧ ∀ x y, e < x → ¬ e ≤ y → U x y = x

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (T : L → L → L) (i : L → L),
    e ≠ ⊥ → e ≠ ⊤ → rmTnorm e T → rmInterior i →
    let U := rmProp35 e T i
    rmUninorm e U → ¬ (rmMax e U ∨ rmRevMin e U)

end Audit.A4907s28

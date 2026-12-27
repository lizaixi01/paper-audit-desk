import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9796s1

variable {L : Type} [Lattice L] [BoundedOrder L]

def apart (a b : L) : Prop := ¬ a ≤ b ∧ ¬ b ≤ a

def uniBelow (t e : L) (U : L → L → L) : Prop :=
  e ≤ t ∧ (∀ x, x ≤ t → U e x = x ∧ U x e = x) ∧
  (∀ x y, x ≤ t → y ≤ t → U x y ≤ t ∧ U x y = U y x) ∧
  (∀ x y z, x ≤ t → y ≤ t → z ≤ t → U (U x y) z = U x (U y z)) ∧
  ∀ x y z, x ≤ t → y ≤ z → z ≤ t → U x y ≤ U x z ∧ U y x ≤ U z x

def lowerClass (t e : L) (U : L → L → L) : Prop :=
  uniBelow t e U ∧ ∀ x y, x ≤ t → y ≤ t → U x y ≤ e → x ≤ e ∧ y ≤ e

def maxClass (t e : L) (U : L → L → L) : Prop :=
  uniBelow t e U ∧ e ≠ ⊥ ∧ e ≠ t ∧
    ∀ x y, x < e → y ≤ t → ¬ y ≤ e → U x y = y

open scoped Classical in
noncomputable def extendU (r e q : L) (V : L → L → L) (x y : L) : L :=
  if x ≤ r ∧ y ≤ r then V x y
  else if ¬ x ≤ r ∧ y ≤ e then x
  else if x ≤ e ∧ ¬ y ≤ r then y
  else if (apart x e ∧ apart x r) ∧ (apart y e ∧ apart y r) then x ⊔ y ⊔ q
  else ⊤

def claim_1 : Prop :=
  ∀ (K : Type) [Lattice K] [BoundedOrder K] (r e q : K) (V : K → K → K),
    r ≠ ⊥ → uniBelow r e V →
    ((⊥ < q ∧ q < e) ∨ (apart q e ∧ (q ≤ r ∨ r ≤ q))) →
    let U := extendU r e q V
    (r = ⊤ → U = V) ∧
    (lowerClass r e V → lowerClass ⊤ e U) ∧
    (maxClass ⊤ e U ↔ maxClass r e V)

end Audit.A9796s1

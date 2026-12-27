import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9795s1

variable {L : Type} [Lattice L] [BoundedOrder L]

def apart (a b : L) : Prop := ¬ a ≤ b ∧ ¬ b ≤ a

def closedMap (c : L → L) : Prop :=
  (∀ x, x ≤ c x) ∧ (∀ x y, c (x ⊔ y) = c x ⊔ c y) ∧ (∀ x, c (c x) = c x)

def uniOnTop (t e : L) (U : L → L → L) : Prop :=
  t ≤ e ∧ (∀ x, t ≤ x → U e x = x ∧ U x e = x) ∧
  (∀ x y, t ≤ x → t ≤ y → t ≤ U x y ∧ U x y = U y x) ∧
  (∀ x y z, t ≤ x → t ≤ y → t ≤ z → U (U x y) z = U x (U y z)) ∧
  ∀ x y z, t ≤ x → t ≤ y → y ≤ z → U x y ≤ U x z ∧ U y x ≤ U z x

def small (P : L → Prop) : Prop := ∃ w, ∀ x, P x → x = w
def anti (P : L → Prop) : Prop := ∀ x y, P x → P y → x ≠ y → apart x y

def midLow (e x : L) : Prop := ⊥ < x ∧ x < e
def midHigh (e x : L) : Prop := e < x ∧ x < ⊤

def separated (e : L) : Prop :=
  (small (midLow e) ∧ small (fun x => apart x e)) ∨
  (anti (midLow e) ∧ anti (fun x => apart x e))

def minOne (e : L) (U : L → L → L) : Prop :=
  e ≠ ⊥ ∧ e ≠ ⊤ ∧ uniOnTop ⊥ e U ∧
  (∀ x y, midHigh e x → ¬ e ≤ y → U x y = y) ∧
  (∀ y, ¬ e ≤ y → U ⊤ y = ⊤)

open scoped Classical in
noncomputable def combine (e : L) (c d : L → L) (S : L → L → L) (x y : L) : L :=
  if e ≤ x ∧ e ≤ y then S x y
  else if (x < e ∨ apart x e) ∧ y = e then x
  else if x = e ∧ (y < e ∨ apart y e) then y
  else if midLow e x ∧ midHigh e y then c x ⊓ (x ⊔ e)
  else if midHigh e x ∧ midLow e y then c y ⊓ (y ⊔ e)
  else if apart x e ∧ midHigh e y then d x ⊓ (x ⊔ e)
  else if midHigh e x ∧ apart y e then d y ⊓ (y ⊔ e)
  else if x = ⊤ ∨ y = ⊤ then ⊤
  else ⊥

def claim_1 : Prop :=
  ∀ (K : Type) [Lattice K] [BoundedOrder K] (e : K)
    (S : K → K → K) (c d : K → K),
    e ≠ ⊥ → e ≠ ⊤ → uniOnTop e e S → closedMap c → closedMap d →
    (∀ x, ¬ e ≤ x → c x ≤ d x) →
    let U := combine e c d S
    uniOnTop ⊥ e U → separated e → minOne e U

end Audit.A9795s1

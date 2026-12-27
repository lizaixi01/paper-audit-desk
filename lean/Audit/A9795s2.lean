import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9795s2

variable {L : Type} [Lattice L] [BoundedOrder L]

def apart (a b : L) : Prop := ¬ a ≤ b ∧ ¬ b ≤ a

def closedMap (c : L → L) : Prop :=
  (∀ x, x ≤ c x) ∧ (∀ x y, c (x ⊔ y) = c x ⊔ c y) ∧ (∀ x, c (c x) = c x)

def uniOnTop (t e : L) (U : L → L → L) : Prop :=
  t ≤ e ∧ (∀ x, t ≤ x → U e x = x ∧ U x e = x) ∧
  (∀ x y, t ≤ x → t ≤ y → t ≤ U x y ∧ U x y = U y x) ∧
  (∀ x y z, t ≤ x → t ≤ y → t ≤ z → U (U x y) z = U x (U y z)) ∧
  ∀ x y z, t ≤ x → t ≤ y → y ≤ z → U x y ≤ U x z ∧ U y x ≤ U z x

def midLow (e x : L) : Prop := ⊥ < x ∧ x < e
def midHigh (e x : L) : Prop := e < x ∧ x < ⊤

def printedRows (e : L) (S : L → L → L) (cl : L → L) (x y z : L) : Prop :=
  let p := (e ≤ x ∧ x < ⊤) ∧ (e ≤ y ∧ y < ⊤)
  let q := ((x < e ∨ apart x e) ∧ y = e) ∨ (midLow e x ∧ midHigh e y)
  let r := (x = e ∧ (y < e ∨ apart y e)) ∨ (midHigh e x ∧ midHigh e y)
  let a := apart x e ∧ midHigh e y
  let b := midHigh e x ∧ apart y e
  let t := x = ⊤ ∨ y = ⊤
  (p → z = S x y) ∧ (q → z = x) ∧ (r → z = y) ∧
    (a → z = cl x ⊓ (x ⊔ e)) ∧ (b → z = cl y ⊓ (y ⊔ e)) ∧
    (t → z = ⊤) ∧ (¬ (p ∨ q ∨ r ∨ a ∨ b ∨ t) → z = ⊥)

def claim_1 : Prop :=
  ∀ (K : Type) [Lattice K] [BoundedOrder K] (e : K) (S : K → K → K) (cl : K → K),
    e ≠ ⊥ → e ≠ ⊤ → uniOnTop e e S → closedMap cl →
    let noTop := ∀ x y : K, midHigh e x → midHigh e y → S x y < ⊤
    let side := ∀ x : K, apart x e → ¬ e ≤ cl x
    ∃ U : K → K → K, (∀ x y, printedRows e S cl x y (U x y)) ∧
      (side → (uniOnTop ⊥ e U ↔ noTop)) ∧
      ((∃ x, midHigh e x) → (uniOnTop ⊥ e U ↔ noTop ∧ side))

end Audit.A9795s2

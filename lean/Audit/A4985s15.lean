import Mathlib.Order.Defs.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s15

open scoped Classical

variable {L : Type} [Lattice L] [BoundedOrder L]

def qhiInc (x y : L) : Prop := ¬ x ≤ y ∧ ¬ y ≤ x

def qhiBoth (e σ x : L) : Prop := qhiInc x e ∧ qhiInc x σ

-- Operations on [a, ⊤] are represented by total functions with closure and
-- all laws restricted to that interval. Their other values are immaterial.
def qhiUninorm (a e : L) (U : L → L → L) : Prop :=
  a ≤ e ∧
  (∀ x y, a ≤ x → a ≤ y → a ≤ U x y) ∧
  (∀ x y, a ≤ x → a ≤ y → U x y = U y x) ∧
  (∀ x y z, a ≤ x → a ≤ y → a ≤ z → U (U x y) z = U x (U y z)) ∧
  (∀ x y z, a ≤ x → a ≤ y → a ≤ z → x ≤ y →
    U x z ≤ U y z ∧ U z x ≤ U z y) ∧
  (∀ x, a ≤ x → U x e = x ∧ U e x = x)

def qhiUt (a e : L) (U : L → L → L) : Prop :=
  qhiUninorm a e U ∧
  ∀ x y, a ≤ x → a ≤ y → e ≤ U x y → e ≤ x ∧ e ≤ y

-- Equation (2), with parameter p.
noncomputable def qhiExtend (σ e p : L) (U : L → L → L) (x y : L) : L :=
  if σ ≤ x ∧ σ ≤ y then U x y
  else if ¬ σ ≤ x ∧ e ≤ y then x
  else if e ≤ x ∧ ¬ σ ≤ y then y
  else if qhiBoth e σ x ∧ qhiBoth e σ y then x ⊓ y ⊓ p
  else ⊥

-- Definition 2.6 uses a neutral element interior to the given interval.
def qhiUmin (a e : L) (U : L → L → L) : Prop :=
  a < e ∧ e < ⊤ ∧ qhiUninorm a e U ∧
  ∀ x y, a ≤ x → a ≤ y → e < x → ¬ e ≤ y → U x y = y

-- Remark 3.12(1) specializes the construction itself at σ = ⊥,
-- outside Theorem 3.3. Parts (2) and (3) retain its hypotheses.
def claim_1 : Prop :=
  ∀ (α : Type) [Lattice α] [BoundedOrder α] (σ e p : α) (U : α → α → α),
    qhiUninorm σ e U →
    let V := qhiExtend σ e p U
    (σ = ⊥ → V = U) ∧
    (σ ≠ ⊥ → σ ≠ ⊤ →
      ((e < p ∧ p < ⊤) ∨ (qhiInc p e ∧ (p ≤ σ ∨ σ ≤ p))) →
      (∀ x y, qhiBoth e σ x → qhiBoth e σ y → x ≠ y → x ⊓ y = ⊥) →
      (∀ x, qhiBoth e σ x → qhiInc x p → x ⊓ p = ⊥) →
      qhiUninorm ⊥ e V →
      (qhiUt σ e U → qhiUt ⊥ e V) ∧
      (σ < e → e < ⊤ → (qhiUmin ⊥ e V ↔ qhiUmin σ e U)))

end Audit.A4985s15

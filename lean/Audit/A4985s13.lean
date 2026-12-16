import Mathlib.Order.Defs.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s13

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

def qhiTnorm (a : L) (U : L → L → L) : Prop :=
  qhiUninorm a ⊤ U

-- T in Theorem 2.1.
noncomputable def qhiT (σ : L) (U : L → L → L) (x y : L) : L :=
  if σ ≤ x ∧ σ ≤ y then U x y
  else if x = ⊤ ∨ y = ⊤ then x ⊓ y
  else ⊥

-- The condition uses I^p (comparable with p) and I_e^σ.
def qhiSeparation (e σ p : L) : Prop :=
  ∀ x y, qhiBoth e σ x → (x ≤ p ∨ p ≤ x) →
    qhiInc y e → (y ≤ σ ∨ σ ≤ y) → qhiInc x y

-- Remark 3.10. At e = ⊤ both (e, ⊤) and I_e^σ are empty. Specialize
-- equation (2) itself for arbitrary p, since the p-branch disappears.
-- The subsequent word t-conorm conflicts with neutral element ⊤
-- and the paper's identification with the t-norm T of Theorem 2.1.
def claim_1 : Prop :=
  ∀ (α : Type) [Lattice α] [BoundedOrder α] (σ p : α) (U : α → α → α),
    σ ≠ ⊥ → σ ≠ ⊤ → qhiUninorm σ ⊤ U →
    let V := qhiExtend σ ⊤ p U
    qhiTnorm σ U ∧
    (∀ x : α, ¬ qhiInc x ⊤) ∧
    qhiUt σ ⊤ U ∧
    (∀ x y, qhiBoth ⊤ σ x → qhiBoth ⊤ σ y → x ≠ y → x ⊓ y = ⊥) ∧
    (∀ x, qhiBoth ⊤ σ x → qhiInc x p → x ⊓ p = ⊥) ∧
    qhiSeparation ⊤ σ p ∧
    V = qhiT σ U ∧
    qhiTnorm ⊥ V

end Audit.A4985s13

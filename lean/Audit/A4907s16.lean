import Mathlib.Order.BoundedOrder.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s16

def paperIncomp {L : Type} [Lattice L] (x y : L) : Prop :=
  ¬ x ≤ y ∧ ¬ y ≤ x

-- Def. 2.4 on [e,1]. Only the restriction of S to this interval is used.
def paperTConorm {L : Type} [Lattice L] (e : L) (S : L → L → L) : Prop :=
  (∀ x y, e ≤ x → e ≤ y → e ≤ S x y) ∧
  (∀ x y, e ≤ x → e ≤ y → S x y = S y x) ∧
  (∀ x y z, e ≤ x → e ≤ y → e ≤ z → S (S x y) z = S x (S y z)) ∧
  (∀ x y z, e ≤ x → e ≤ y → e ≤ z → x ≤ y → S x z ≤ S y z) ∧
  (∀ x y z, e ≤ x → e ≤ y → e ≤ z → x ≤ y → S z x ≤ S z y) ∧
  (∀ x, e ≤ x → S e x = x)

-- Def. 2.5, including preservation of binary joins.
def paperClosure {L : Type} [Lattice L] (cl : L → L) : Prop :=
  (∀ x, x ≤ cl x) ∧
  (∀ x y, cl (x ⊔ y) = cl x ⊔ cl y) ∧
  (∀ x, cl (cl x) = cl x)

-- Def. 2.7.
def paperUninorm {L : Type} [Lattice L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x y z, x ≤ y → U x z ≤ U y z) ∧
  (∀ x y z, x ≤ y → U z x ≤ U z y) ∧
  (∀ x, U e x = x)

def paperLower {L : Type} [Lattice L] [BoundedOrder L] (e x : L) : Prop :=
  ⊥ < x ∧ x < e

def paperUpper {L : Type} [Lattice L] [BoundedOrder L] (e x : L) : Prop :=
  e < x ∧ x < ⊤

-- Proposition 3.8, page 17. Row 3 prints (e,1) × (e,1), overlapping row 1.
-- All rows must hold simultaneously. The reversed upper/lower pair falls
-- under otherwise. No priority or correction of the printed rows is assumed.
def paperGraph38 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (S : L → L → L) (cl : L → L) (U : L → L → L) : Prop :=
  ∀ x y : L,
    let a : Prop := e ≤ x ∧ x < ⊤ ∧ e ≤ y ∧ y < ⊤
    let b : Prop := ((x < e ∨ paperIncomp x e) ∧ y = e) ∨
      (paperLower e x ∧ paperUpper e y)
    let c : Prop := (x = e ∧ (y < e ∨ paperIncomp y e)) ∨
      (paperUpper e x ∧ paperUpper e y)
    let d : Prop := paperIncomp x e ∧ paperUpper e y
    let f : Prop := paperUpper e x ∧ paperIncomp y e
    let g : Prop := y = ⊤ ∨ x = ⊤
    (a → U x y = S x y) ∧
    (b → U x y = x) ∧
    (c → U x y = y) ∧
    (d → U x y = cl x ⊓ (x ⊔ e)) ∧
    (f → U x y = cl y ⊓ (y ⊔ e)) ∧
    (g → U x y = ⊤) ∧
    (¬ (a ∨ b ∨ c ∨ d ∨ f ∨ g) → U x y = ⊥)

-- Requiring a function satisfying the full table tests well-definedness
-- even when the overlapping rows prescribe different outputs.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (S : L → L → L) (cl : L → L),
    e ≠ ⊥ → e ≠ ⊤ → paperTConorm e S → paperClosure cl →
    ∃ U : L → L → L, paperGraph38 e S cl U ∧
      (let avoids : Prop := ∀ x, paperIncomp x e → ¬ e ≤ cl x
       let belowTop : Prop := ∀ x y, paperUpper e x → paperUpper e y → S x y < ⊤
       (avoids → (paperUninorm e U ↔ belowTop)) ∧
       ((∃ z, paperUpper e z) → (paperUninorm e U ↔ belowTop ∧ avoids)))

end Audit.A4907s16

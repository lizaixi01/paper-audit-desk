import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s11

-- An ambient operation represents U* by restriction to [0,b].
-- Closure is explicit and values off the square are immaterial.
def qloUninormOn {L : Type} [Lattice L] (b e : L) (U : L → L → L) : Prop :=
  e ≤ b ∧
  (∀ x y : L, x ≤ b → y ≤ b → U x y ≤ b) ∧
  (∀ x y : L, x ≤ b → y ≤ b → U x y = U y x) ∧
  (∀ x y z : L, x ≤ b → y ≤ b → z ≤ b → U (U x y) z = U x (U y z)) ∧
  (∀ x y z : L, x ≤ b → y ≤ b → z ≤ b → x ≤ y →
    U x z ≤ U y z ∧ U z x ≤ U z y) ∧
  (∀ x : L, x ≤ b → U e x = x ∧ U x e = x)

-- Definition 2.4 on [0,b], including b = 1 for the whole lattice.
def qloTConormOn {L : Type} [Lattice L] [BoundedOrder L]
    (b : L) (U : L → L → L) : Prop :=
  qloUninormOn b ⊥ U

def qloCmp {L : Type} [Lattice L] (x y : L) : Prop :=
  x ≤ y ∨ y ≤ x

def qloBoth {L : Type} [Lattice L] (e r x : L) : Prop :=
  ¬ qloCmp x e ∧ ¬ qloCmp x r

-- Formula (1), before specializing the neutral element.
open Classical in
noncomputable def qloExtend {L : Type} [Lattice L] [BoundedOrder L]
    (r e q : L) (U : L → L → L) (x y : L) : L :=
  if x ≤ r ∧ y ≤ r then U x y
  else if ¬ x ≤ r ∧ y ≤ e then x
  else if x ≤ e ∧ ¬ y ≤ r then y
  else if qloBoth e r x ∧ qloBoth e r y then (x ⊔ y) ⊔ q
  else ⊤

-- Theorem 2.1, operation S with W = U*.
open Classical in
noncomputable def qloS {L : Type} [Lattice L] [BoundedOrder L]
    (r : L) (U : L → L → L) (x y : L) : L :=
  if x ≤ r ∧ y ≤ r then U x y
  else if x = ⊥ ∨ y = ⊥ then x ⊔ y
  else ⊤

-- The U_b implication and the incomparability criterion at e = 0.
def qloBottomClass {L : Type} [Lattice L] [BoundedOrder L]
    (r : L) (U : L → L → L) : Prop :=
  ∀ x y : L, x ≤ r → y ≤ r → U x y ≤ ⊥ → x ≤ ⊥ ∧ y ≤ ⊥

def qloCriterion {L : Type} [Lattice L] [BoundedOrder L] (r q : L) : Prop :=
  ∀ i k : L, qloBoth ⊥ r i → qloCmp i q →
    ¬ qloCmp k ⊥ → qloCmp k r → ¬ qloCmp i k

-- Remark 3.3, p. 9. At e = 0 the q range of Theorem 3.1 is empty.
-- Interpret the remark by specializing (1) directly. Its q branch
-- disappears, so the join conditions and the equality hold for any q.
-- The extra nonemptiness in part (2) is not implied or needed here.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (r : L) (U : L → L → L),
    ⊥ < r → r < ⊤ → qloUninormOn r ⊥ U →
    qloTConormOn r U ∧
    (¬ ∃ i : L, ¬ qloCmp i ⊥) ∧
    qloBottomClass r U ∧
    qloTConormOn ⊤ (qloS r U) ∧
    (∀ i k : L, qloBoth ⊥ r i → qloBoth ⊥ r k → i ≠ k → i ⊔ k = ⊤) ∧
    (∀ q : L,
      (∀ i : L, qloBoth ⊥ r i → ¬ qloCmp i q → i ⊔ q = ⊤) ∧
      qloCriterion r q ∧
      qloExtend r ⊥ q U = qloS r U)

end Audit.A4985s11

import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Interval.Set.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4800s48

open scoped Classical

/-- Incomparability x ∥ y in a lattice. -/
def Incomp {L : Type} [Lattice L] (x y : L) : Prop :=
  ¬ (x ≤ y) ∧ ¬ (y ≤ x)

/-- A uninorm on a bounded lattice L with neutral element e (Definition 2.4). -/
def IsUninorm {L : Type} [Lattice L] [BoundedOrder L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y : L, U x y = U y x) ∧
  (∀ x y z : L, U (U x y) z = U x (U y z)) ∧
  (∀ x y z : L, x ≤ y → U x z ≤ U y z) ∧
  (∀ x y z : L, y ≤ z → U x y ≤ U x z) ∧
  (∀ x : L, U e x = x)

/-- A t-norm on the subinterval [⊥, e]. -/
def IsTNormOnBot {L : Type} [Lattice L] [BoundedOrder L] (e : L)
    (T : Set.Icc (⊥ : L) e → Set.Icc (⊥ : L) e → Set.Icc (⊥ : L) e) : Prop :=
  (∀ x y, T x y = T y x) ∧
  (∀ x y z, T (T x y) z = T x (T y z)) ∧
  (∀ x y z, x.1 ≤ y.1 → (T x z).1 ≤ (T y z).1) ∧
  (∀ x y z, y.1 ≤ z.1 → (T x y).1 ≤ (T x z).1) ∧
  (∀ x, T ⟨e, bot_le, le_rfl⟩ x = x)

/-- A t-subconorm on a bounded lattice L (Definition 2.5 (ii)). -/
def IsTSubconorm {L : Type} [Lattice L] [BoundedOrder L] (R : L → L → L) : Prop :=
  (∀ x y : L, R x y = R y x) ∧
  (∀ x y z : L, R (R x y) z = R x (R y z)) ∧
  (∀ x y z : L, x ≤ y → R x z ≤ R y z) ∧
  (∀ x y z : L, y ≤ z → R x y ≤ R x z) ∧
  (∀ x y : L, x ⊔ y ≤ R x y)

/-- The set D(e) from Definition 2.2 of arXiv:2208.06254v2. -/
def InDe {L : Type} [Lattice L] [BoundedOrder L] (e x y : L) : Prop :=
  (Incomp x e ∧ y = ⊤) ∨
  (x = ⊤ ∧ Incomp y e) ∨
  (x ≤ e ∧ y = ⊤) ∨
  (x = ⊤ ∧ y ≤ e) ∨
  (e ≤ x ∧ y = e) ∨
  (x = e ∧ e ≤ y)

/-- Operation U_R^e defined in Theorem 4.2 (i) of arXiv:2208.06254v2. -/
noncomputable def URe {L : Type} [Lattice L] [BoundedOrder L] (e : L)
    (Te : Set.Icc (⊥ : L) e → Set.Icc (⊥ : L) e → Set.Icc (⊥ : L) e)
    (R : L → L → L) (x y : L) : L :=
  if h1 : x ≤ e ∧ y ≤ e then
    (Te ⟨x, bot_le, h1.1⟩ ⟨y, bot_le, h1.2⟩).1
  else if Incomp x e ∧ (y ≤ e ∨ (e ≤ y ∧ y < ⊤)) then
    x
  else if (x ≤ e ∨ (e ≤ x ∧ x < ⊤)) ∧ Incomp y e then
    y
  else if (Incomp x e ∧ Incomp y e) ∨ (e < x ∧ e < y) then
    R x y
  else if InDe e x y then
    x ⊔ y
  else
    x ⊓ y

/-- Necessity argument in Theorem 4.2 (i) of arXiv:2208.06254v2, with z ∈ I_e:
If U_R^e is a uninorm with neutral element e and there exists z incomparable to e,
then R(x, y) < 1 for all x, y ∈ (e, 1). -/
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L),
    e ≠ ⊥ → e ≠ ⊤ →
    ∀ (Te : Set.Icc (⊥ : L) e → Set.Icc (⊥ : L) e → Set.Icc (⊥ : L) e) (R : L → L → L),
      IsTNormOnBot e Te →
      IsTSubconorm R →
      (∀ x y : L, Incomp x e → e ≤ y → y < ⊤ → Incomp x y) →
      (∃ z : L, Incomp z e) →
      IsUninorm e (URe e Te R) →
      ∀ x y : L, e < x → x < ⊤ → e < y → y < ⊤ → R x y < ⊤

end Audit.A4800s48

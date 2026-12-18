import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4800s56

open scoped Classical

/-- Incomparability x ∥ y in a lattice. -/
def Incomp {L : Type} [Lattice L] (x y : L) : Prop :=
  ¬ (x ≤ y) ∧ ¬ (y ≤ x)

/-- A t-norm on a bounded lattice L. -/
def IsTNorm {L : Type} [Lattice L] [BoundedOrder L] (T : L → L → L) : Prop :=
  (∀ x y : L, T x y = T y x) ∧
  (∀ x y z : L, T (T x y) z = T x (T y z)) ∧
  (∀ x y z : L, x ≤ y → T x z ≤ T y z) ∧
  (∀ x y z : L, y ≤ z → T x y ≤ T x z) ∧
  (∀ x : L, T ⊤ x = x)

/-- A t-conorm on a bounded lattice L. -/
def IsTConorm {L : Type} [Lattice L] [BoundedOrder L] (S : L → L → L) : Prop :=
  (∀ x y : L, S x y = S y x) ∧
  (∀ x y z : L, S (S x y) z = S x (S y z)) ∧
  (∀ x y z : L, x ≤ y → S x z ≤ S y z) ∧
  (∀ x y z : L, y ≤ z → S x y ≤ S x z) ∧
  (∀ x : L, S ⊥ x = x)

/-- A uninorm on a bounded lattice L with neutral element e. -/
def IsUninorm {L : Type} [Lattice L] [BoundedOrder L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y : L, U x y = U y x) ∧
  (∀ x y z : L, U (U x y) z = U x (U y z)) ∧
  (∀ x y z : L, x ≤ y → U x z ≤ U y z) ∧
  (∀ x y z : L, y ≤ z → U x y ≤ U x z) ∧
  (∀ x : L, U e x = x)

/-- Second construction U_c of Theorem 2.6 of arXiv:2208.06254v2 using global
t-norm T and global t-conorm S on L. -/
noncomputable def UcGlobal {L : Type} [Lattice L] [BoundedOrder L] (e : L)
    (T S : L → L → L) (x y : L) : L :=
  if x < e ∧ y < e then
    T x y
  else if e ≤ x ∧ e ≤ y then
    S x y
  else if (Incomp x e ∨ x < e) ∧ e ≤ y then
    x
  else if e ≤ x ∧ (Incomp y e ∨ y < e) then
    y
  else
    T (x ⊓ e) (y ⊓ e)

/-- Theorem 2.6, second construction with global operations (arXiv:2208.06254v2):
Given global t-norm T and global t-conorm S on L and e ∈ L \ {0, 1}, U_c is a
uninorm on L with neutral element e. -/
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (T S : L → L → L) (e : L),
    IsTNorm T →
    IsTConorm S →
    e ≠ ⊥ →
    e ≠ ⊤ →
    IsUninorm e (UcGlobal e T S)

end Audit.A4800s56

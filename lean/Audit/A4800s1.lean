import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4800s1

/-- A t-norm on a bounded lattice L (Definition 2.3 (i) of arXiv:2208.06254v2). -/
def IsTNorm {L : Type} [Lattice L] [BoundedOrder L] (T : L → L → L) : Prop :=
  (∀ x y : L, T x y = T y x) ∧
  (∀ x y z : L, T (T x y) z = T x (T y z)) ∧
  (∀ x y z : L, x ≤ y → T x z ≤ T y z) ∧
  (∀ x y z : L, y ≤ z → T x y ≤ T x z) ∧
  (∀ x : L, T ⊤ x = x)

/-- A t-conorm on a bounded lattice L (Definition 2.3 (ii) of arXiv:2208.06254v2). -/
def IsTConorm {L : Type} [Lattice L] [BoundedOrder L] (S : L → L → L) : Prop :=
  (∀ x y : L, S x y = S y x) ∧
  (∀ x y z : L, S (S x y) z = S x (S y z)) ∧
  (∀ x y z : L, x ≤ y → S x z ≤ S y z) ∧
  (∀ x y z : L, y ≤ z → S x y ≤ S x z) ∧
  (∀ x : L, S ⊥ x = x)

/-- Definition 2.3 (i)-(ii), extremal operations of arXiv:2208.06254v2:
On any bounded lattice L, T_∧(x, y) = x ⊓ y is the greatest t-norm and
S_∨(x, y) = x ⊔ y is the smallest t-conorm. -/
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L],
    (IsTNorm (fun x y : L => x ⊓ y) ∧
      ∀ T : L → L → L, IsTNorm T → ∀ x y : L, T x y ≤ x ⊓ y) ∧
    (IsTConorm (fun x y : L => x ⊔ y) ∧
      ∀ S : L → L → L, IsTConorm S → ∀ x y : L, x ⊔ y ≤ S x y)

end Audit.A4800s1

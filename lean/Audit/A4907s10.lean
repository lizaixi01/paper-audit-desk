import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4907s10

open scoped Classical

-- [0,e] is exactly {x | x ≤ e}. Only this restriction of T is constrained
-- or used, and the first clause requires its values to stay in [0,e].
def tNormBelow {L : Type} [Lattice L] (e : L) (T : L → L → L) : Prop :=
  (∀ x y, x ≤ e → y ≤ e → T x y ≤ e) ∧
  (∀ x y, x ≤ e → y ≤ e → T x y = T y x) ∧
  (∀ x y z, x ≤ e → y ≤ e → z ≤ e → T (T x y) z = T x (T y z)) ∧
  (∀ x y z, x ≤ e → y ≤ e → z ≤ e → x ≤ y → T x z ≤ T y z) ∧
  (∀ x y z, x ≤ e → y ≤ e → z ≤ e → x ≤ y → T z x ≤ T z y) ∧
  (∀ x, x ≤ e → T e x = x)

def interiorLaws {L : Type} [Lattice L] (i : L → L) : Prop :=
  (∀ x, i x ≤ x) ∧
  (∀ x y, i (x ⊓ y) = i x ⊓ i y) ∧
  (∀ x, i (i x) = i x)

def uninormAt {L : Type} [Lattice L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y, U x y = U y x) ∧
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x y z, x ≤ y → U x z ≤ U y z) ∧
  (∀ x y z, x ≤ y → U z x ≤ U z y) ∧
  (∀ x, U e x = x)

def incomparablePair {L : Type} [Lattice L] (x y : L) : Prop :=
  ¬ x ≤ y ∧ ¬ y ≤ x

-- I_e ∪ ]e,1[
def mixedRegion {L : Type} [Lattice L] [BoundedOrder L] (e x : L) : Prop :=
  incomparablePair x e ∨ (e < x ∧ x < ⊤)

-- Theorem 3.2
noncomputable def construction32 {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (i₁ i₂ : L → L) (x y : L) : L :=
  if x ≤ e ∧ y ≤ e then T x y
  else if mixedRegion e x ∧ y = e then x
  else if x = e ∧ mixedRegion e y then y
  else if incomparablePair x e ∧ y < e then i₂ x ⊔ (x ⊓ e)
  else if x < e ∧ incomparablePair y e then i₂ y ⊔ (y ⊓ e)
  else if (e < x ∧ x < ⊤) ∧ y < e then i₁ x ⊔ (x ⊓ e)
  else if x < e ∧ (e < y ∧ y < ⊤) then i₁ y ⊔ (y ⊓ e)
  else ⊤

def inStarMax {L : Type} [Lattice L] (e : L) (U : L → L → L) : Prop :=
  uninormAt e U ∧ (∀ x y, x < e → e < y → U x y = y)

-- Proposition 3.3
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (e : L) (T : L → L → L) (i₁ i₂ : L → L),
    e ≠ ⊥ → e ≠ ⊤ → tNormBelow e T →
    interiorLaws i₁ → interiorLaws i₂ →
    (∀ x, ¬ x ≤ e → i₂ x ≤ i₁ x) →
    let U := construction32 e T i₁ i₂
    uninormAt e U →
    ((∃ a : L, ∀ x, e < x → x < ⊤ → x = a) ∨
      (∀ x y, e < x → x < ⊤ → e < y → y < ⊤ → incomparablePair x y)) →
    inStarMax e U

end Audit.A4907s10

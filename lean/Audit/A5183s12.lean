import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5183s12

open scoped BigOperators

def IsTwoUninorm (U : ℝ → ℝ → ℝ) (e f a : ℝ) : Prop :=
  0 ≤ e ∧ e ≤ a ∧ a ≤ f ∧ f ≤ 1 ∧
  (∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ U x y ∧ U x y ≤ 1) ∧
  (∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → U x y = U y x) ∧
  (∀ x y z, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
    U (U x y) z = U x (U y z)) ∧
  (∀ x₁ x₂ y, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 1 → 0 ≤ y → y ≤ 1 → U x₁ y ≤ U x₂ y) ∧
  (∀ x y₁ y₂, 0 ≤ x → x ≤ 1 → 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 1 → U x y₁ ≤ U x y₂) ∧
  (∀ x, 0 ≤ x → x ≤ a → U e x = x) ∧
  (∀ x, a ≤ x → x ≤ 1 → U f x = x)

def Migrative (U1 U2 : ℝ → ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    U1 (U2 α x) y = U1 x (U2 α y)

def claim_1 : Prop :=
  ∀ (U1 U2 : ℝ → ℝ → ℝ) (e1 f1 a1 e2 f2 a2 α : ℝ),
    IsTwoUninorm U1 e1 f1 a1 → IsTwoUninorm U2 e2 f2 a2 →
    e2 = 1 → a1 = 1 → 0 ≤ α → α ≤ 1 →
    (IsTwoUninorm U1 e1 1 1 ∧ IsTwoUninorm U2 1 1 1) ∧
    (Migrative U1 U2 α ↔ ∀ x, 0 ≤ x → x ≤ 1 → U1 (U2 α e1) x = U2 α x) ∧
    ((∀ x, 0 ≤ x → x ≤ 1 → U1 1 x = 1 ∨ U1 1 x = x) →
      Migrative U1 U2 α → α < 1 → U2 α e1 = α)

end Audit.A5183s12

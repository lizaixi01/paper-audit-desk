import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2587s1

def InUnit (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

def IsTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, InUnit x → InUnit y → InUnit (T x y)) ∧
  (∀ x y : ℝ, InUnit x → InUnit y → T x y = T y x) ∧
  (∀ x y z : ℝ, InUnit x → InUnit y → InUnit z →
    T x (T y z) = T (T x y) z) ∧
  (∀ x y z : ℝ, InUnit x → InUnit y → InUnit z → y ≤ z →
    T x y ≤ T x z) ∧
  (∀ x : ℝ, InUnit x → T x 1 = x)

def IsBinaryFunction (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, InUnit x → InUnit y → InUnit (F x y)

def IsGeneralPseudoHomogeneous (T F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y lam : ℝ, InUnit x → InUnit y → InUnit lam →
    T (lam * x) (lam * y) = F lam (T x y)

def Alt1 (T F : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, InUnit x → InUnit y → T x y = min x y) ∧
  (∀ x y : ℝ, InUnit x → InUnit y → F x y = x * y)

def Alt2 (T F : ℝ → ℝ → ℝ) : Prop :=
  ∃ β : ℝ, β > 0 ∧
    (∀ x y : ℝ, InUnit x → InUnit y →
      T x y = if 0 < x ∧ 0 < y then
        (max (x ^ β + y ^ β - 1) 0) ^ (1 / β) else 0) ∧
    (∀ x y : ℝ, InUnit x → InUnit y →
      F x y = if 0 < x ∧ 0 < y then
        (max (x ^ β + (x * y) ^ β - 1) 0) ^ (1 / β) else 0)

def Alt3 (T F : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, InUnit x → InUnit y → T x y = x * y) ∧
  (∀ x y : ℝ, InUnit x → InUnit y → F x y = x ^ 2 * y)

def Alt4 (T F : ℝ → ℝ → ℝ) : Prop :=
  ∃ β : ℝ, β < 0 ∧
    (∀ x y : ℝ, InUnit x → InUnit y →
      T x y = if 0 < x ∧ 0 < y then
        (x ^ β + y ^ β - 1) ^ (1 / β) else 0) ∧
    (∀ x y : ℝ, InUnit x → InUnit y →
      F x y = if 0 < x ∧ 0 < y then
        (x ^ β + (x * y) ^ β - 1) ^ (1 / β) else 0)

def Alt5 (T F : ℝ → ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    (∀ x y : ℝ, InUnit x → InUnit y →
      T x y = if
        0 < x ∧ 0 < y ∧
          ¬ (c ≤ x ∧ c ≤ y ∧ x < 1 ∧ y < 1)
      then 0 else min x y) ∧
    (∀ x y : ℝ, InUnit x → InUnit y →
      F x y = if
        0 < x ∧ 0 < x * y ∧
          ¬ (c ≤ x ∧ c ≤ x * y ∧ x < 1 ∧ x * y < 1)
      then 0 else x * y)

def Alt6 (T F : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, InUnit x → InUnit y →
    T x y = if x < 1 ∧ y < 1 then 0 else min x y) ∧
  (∀ x y : ℝ, InUnit x → InUnit y →
    F x y = if x = 1 then y else 0)

def claim_1 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ,
    IsTNorm T → IsBinaryFunction F →
      (IsGeneralPseudoHomogeneous T F ↔
        Alt1 T F ∨
        Alt2 T F ∨
        Alt3 T F ∨
        Alt4 T F ∨
        Alt5 T F ∨
        Alt6 T F)

end Audit.A2587s1

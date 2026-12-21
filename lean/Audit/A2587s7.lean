import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2587s7

def unitOne : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

def unitMul (a b : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨a.1 * b.1, mul_nonneg a.2.1 b.2.1,
    le_trans (mul_le_mul_of_nonneg_right a.2.2 b.2.1) (by rw [one_mul]; exact b.2.2)⟩

def IsTNorm (T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) : Prop :=
  (∀ x y, T x y = T y x) ∧
  (∀ x y z, T x (T y z) = T (T x y) z) ∧
  (∀ x y z, y ≤ z → T x y ≤ T x z) ∧
  (∀ x, T x unitOne = x)

def IsGenPseudoHomog
    (T F : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) : Prop :=
  IsTNorm T ∧ ∀ x y lam, T (unitMul lam x) (unitMul lam y) = F lam (T x y)

def claim_1 : Prop :=
  ∀ T F : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
    IsGenPseudoHomog T F →
    Filter.Tendsto (fun x : Set.Icc (0 : ℝ) 1 => (T x x : ℝ))
      (nhdsWithin unitOne (Set.Iio unitOne)) (nhds (1 : ℝ)) ∨
    Filter.Tendsto (fun x : Set.Icc (0 : ℝ) 1 => (T x x : ℝ))
      (nhdsWithin unitOne (Set.Iio unitOne)) (nhds (0 : ℝ))

end Audit.A2587s7

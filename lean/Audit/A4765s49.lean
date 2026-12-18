import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s49

/-- A t-norm on a real subinterval [a, b] (Definition 1.1 applied to [a, b]). -/
def IsTNormOnIcc (a b : ℝ) (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, T x y ∈ Set.Icc a b) ∧
  (∀ x ∈ Set.Icc a b, T b x = x) ∧
  (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b, y ≤ z → T x y ≤ T x z) ∧
  (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, T x y = T y x) ∧
  (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b, T (T x y) z = T x (T y z))

/-- Theorem 1.1 of arXiv:2601.07146v1 (stated subinterval domains with displayed rescaling):
Let T_i be a t-norm on [a_i, b_i] for each i ∈ I, where {(a_i, b_i) | i ∈ I} is a family of
nonempty, pairwise disjoint open subintervals of [0, 1] and I is a totally ordered index set.
Then T : [0, 1]^2 → [0, 1] defined by Equation (1) is a t-norm on [0, 1]. -/
def claim_1 : Prop :=
  ∀ (I : Type) [LinearOrder I] (a b : I → ℝ) (Ti : I → ℝ → ℝ → ℝ) (T : ℝ → ℝ → ℝ),
    (∀ i : I, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1) →
    (∀ i j : I, i ≠ j → Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) →
    (∀ i : I, IsTNormOnIcc (a i) (b i) (Ti i)) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (∀ i : I, x ∈ Set.Icc (a i) (b i) → y ∈ Set.Icc (a i) (b i) →
        T x y = a i + (b i - a i) * Ti i ((x - a i) / (b i - a i)) ((y - a i) / (b i - a i))) ∧
      ((∀ i : I, ¬ (x ∈ Set.Icc (a i) (b i) ∧ y ∈ Set.Icc (a i) (b i))) →
        T x y = min x y)) →
    IsTNormOnIcc 0 1 T

end Audit.A4765s49

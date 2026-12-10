import Mathlib

set_option autoImplicit false

namespace Audit.A1652

/-- Auxiliary predicate: t-norm axioms on the unit interval, for total functions. -/
def IsTNorm (T : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y ∈ Set.Icc 0 1) ∧
  (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = T y x) ∧
  (∀ x y z : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
    T x (T y z) = T (T x y) z) ∧
  (∀ x y z : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 → y ≤ z →
    T x y ≤ T x z) ∧
  (∀ x : ℝ, x ∈ Set.Icc 0 1 → T x 1 = x)

/-- Auxiliary predicate: T is general pseudo-homogeneous with respect to F. -/
def GenPseudoHomog (T F : ℝ → ℝ → ℝ) : Prop :=
  IsTNorm T ∧
  (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y ∈ Set.Icc 0 1) ∧
  (∀ x y lam : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → lam ∈ Set.Icc 0 1 →
    T (lam * x) (lam * y) = F lam (T x y))

/-- Auxiliary predicate: continuity on the unit square. -/
def ContOnSq (G : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)

/-- Theorem 3.1: characterization of general pseudo-homogeneous t-norms. -/
def claim_1 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, GenPseudoHomog T F ↔
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = min x y) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = x * y)) ∨
    (∃ β : ℝ, 0 < β ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → T x y = (max (x ^ β + y ^ β - 1) 0) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → T x y = 0)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → F x y = (max (x ^ β + (x * y) ^ β - 1) 0) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → F x y = 0))) ∨
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = x * y) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = x ^ 2 * y)) ∨
    (∃ β : ℝ, β < 0 ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → T x y = (x ^ β + y ^ β - 1) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → T x y = 0)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → F x y = (x ^ β + (x * y) ^ β - 1) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → F x y = 0))) ∨
    (∃ c ∈ Set.Ioo (0 : ℝ) 1,
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        ((0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
            ¬ (c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1)) → T x y = 0) ∧
        ((¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1) ∨
            (c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1)) → T x y = min x y)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        ((0 < x ∧ x < 1 ∧ 0 < x * y ∧ x * y < 1 ∧
            ¬ (c ≤ x ∧ x < 1 ∧ c ≤ x * y ∧ x * y < 1)) → F x y = 0) ∧
        ((¬ (0 < x ∧ x < 1 ∧ 0 < x * y ∧ x * y < 1) ∨
            (c ≤ x ∧ x < 1 ∧ c ≤ x * y ∧ x * y < 1)) → F x y = x * y))) ∨
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (x < 1 ∧ y < 1 → T x y = 0) ∧ (¬ (x < 1 ∧ y < 1) → T x y = min x y)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (x < 1 → F x y = 0) ∧ (x = 1 → F x y = y)))

/-- Proposition 3.2: continuity of T and F are equivalent under general pseudo-homogeneity. -/
def claim_2 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, GenPseudoHomog T F → (ContOnSq T ↔ ContOnSq F)

/-- Proposition 3.3: four characterizations of the case T is the minimum. -/
def claim_3 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, GenPseudoHomog T F →
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → T x y = min x y) ↔
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = x * y)) ∧
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = x * y) ↔
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = F y x)) ∧
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → F x y = F y x) ↔
      (∀ x : ℝ, x ∈ Set.Icc 0 1 → F x 1 = x))

end Audit.A1652

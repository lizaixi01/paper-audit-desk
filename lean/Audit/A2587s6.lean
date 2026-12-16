import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2587s6

noncomputable def unitInt : Set ℝ := Set.Icc 0 1

noncomputable def unitInt0 : ↥unitInt := ⟨0, by norm_num [unitInt]⟩

noncomputable def unitInt1 : ↥unitInt := ⟨1, by norm_num [unitInt]⟩

noncomputable def unitIntMul (x y : ↥unitInt) : ↥unitInt :=
  ⟨x.1 * y.1, mul_nonneg x.2.1 y.2.1,
    by nlinarith [x.2.1, x.2.2, y.2.1, y.2.2,
      mul_nonneg (sub_nonneg.mpr x.2.2) y.2.1]⟩

def IsTNorm (T : ↥unitInt → ↥unitInt → ↥unitInt) : Prop :=
  (∀ x y : ↥unitInt, T x y = T y x) ∧
  (∀ x y z : ↥unitInt, T x (T y z) = T (T x y) z) ∧
  (∀ x y z : ↥unitInt, y ≤ z → T x y ≤ T x z) ∧
  (∀ x : ↥unitInt, T x unitInt1 = x)

def IsGeneralPseudoHomogeneous (T F : ↥unitInt → ↥unitInt → ↥unitInt) : Prop :=
  ∀ x y l : ↥unitInt, T (unitIntMul l x) (unitIntMul l y) = F l (T x y)

noncomputable def diagonalFn (T : ↥unitInt → ↥unitInt → ↥unitInt) (x : ↥unitInt) : ↥unitInt :=
  T x x

noncomputable def tnormM (x y : ↥unitInt) : ↥unitInt := min x y

def claim_1 : Prop :=
  ∀ (T F : ↥unitInt → ↥unitInt → ↥unitInt),
    IsTNorm T →
    IsGeneralPseudoHomogeneous T F →
    ∀ x₀ : ↥unitInt, (0 : ℝ) < x₀.1 → x₀.1 < 1 →
      Filter.Tendsto (fun x : ↥unitInt => (diagonalFn T x).1)
        (nhdsWithin x₀ (Set.Ioi x₀)) (nhds x₀.1) →
      ((∀ x : ↥unitInt, x₀.1 < x.1 → x.1 < 1 → diagonalFn T x = x) ∧
       (∀ x y : ↥unitInt, x₀.1 < x.1 → x₀.1 < y.1 → T x y = min x y) ∧
       (T = tnormM ∨
        (T x₀ x₀ = x₀ ∧
         ∃ c : ℝ, 0 < c ∧ c < 1 ∧
           ∀ x y : ↥unitInt,
             ((x.1, y.1) ∈
                (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) \
                (Set.Ico c 1 ×ˢ Set.Ico c 1) → T x y = unitInt0) ∧
             ((x.1, y.1) ∉
                (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) \
                (Set.Ico c 1 ×ˢ Set.Ico c 1) → T x y = min x y))))

end Audit.A2587s6

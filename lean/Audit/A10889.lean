import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10889

open scoped ComplexOrder
open MeasureTheory

-- [REPAIR] IMPLICIT_GUARD 正维数来自文中的系数向量长度及第零条对角和。
def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ c : Fin n → ℂ,
    (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      ‖∑ k : Fin n, c k * Complex.exp (Complex.I * 2 * Real.pi * (k.val : ℂ) * t)‖ ≤ 1) ↔
    ∃ Q : Matrix (Fin n) (Fin n) ℂ, Q.IsHermitian ∧
      (Matrix.fromBlocks Q (Matrix.replicateCol Unit c)
        (Matrix.replicateRow Unit (fun i => star (c i))) (1 : Matrix Unit Unit ℂ)).PosSemidef ∧
      ∀ j : Fin n, (∑ i : Fin n,
        if h : i.val + j.val < n then Q i ⟨i.val + j.val, h⟩ else 0) =
        if j.val = 0 then 1 else 0

noncomputable def lowSample {N : ℕ} (x : Fin N → ℂ) (k : ℤ) : ℂ :=
  ∑ t : Fin N, x t * Complex.exp (-Complex.I * 2 * Real.pi * (k : ℂ) * (t.val : ℂ) / N)

noncomputable def lOne {N : ℕ} (x : Fin N → ℂ) : ℝ :=
  ∑ i : Fin N, ‖x i‖

def gridGap {N : ℕ} (f : ℕ) (x : Fin N → ℂ) : Prop :=
  ∀ i j : Fin N, x i ≠ 0 → x j ≠ 0 → i ≠ j →
    2 / (f : ℝ) ≤ dist ((i.val / (N : ℝ) : ℝ) : UnitAddCircle)
      ((j.val / (N : ℝ) : ℝ) : UnitAddCircle)

-- [REPAIR] IMPLICIT_GUARD 网格和截止频率取正以定义两种间距。按推论原陈述不额外限制截止频率。
def claim_2 : Prop :=
  ∀ N f : ℕ, 0 < N → 0 < f → ∀ x : Fin N → ℂ, gridGap f x →
    ∀ u : Fin N → ℂ, (∀ k : ℤ, |k| ≤ (f : ℤ) → lowSample u k = lowSample x k) →
      lOne u ≤ lOne x → u = x

noncomputable def lowProject {N : ℕ} (f : ℕ) (x : Fin N → ℂ) (t : Fin N) : ℂ :=
  (1 / (N : ℂ)) * ∑ k ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
    Complex.exp (Complex.I * 2 * Real.pi * (k : ℂ) * (t.val : ℂ) / N) * lowSample x k

noncomputable def resolutionRatio (N f : ℕ) : ℝ := (N : ℝ) / (2 * (f : ℝ) + 1)

-- [REPAIR] IMPLICIT_GUARD 截止频率为正且频点数不超过网格大小，保证文中的正交投影和分辨率有定义。
def claim_3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N f : ℕ, 0 < f → 2*f + 1 ≤ N →
    ∀ (x z s : Fin N → ℂ) (δ : ℝ), gridGap f x → 0 ≤ δ →
      s = lowProject f x + lowProject f z → lOne (lowProject f z) ≤ δ →
      ∀ u : Fin N → ℂ, lOne (lowProject f u - s) ≤ δ →
        (∀ w : Fin N → ℂ, lOne (lowProject f w - s) ≤ δ → lOne u ≤ lOne w) →
        lOne (u - x) ≤ C * resolutionRatio N f ^ 2 * δ

def nullBound {N : ℕ} (f : ℕ) (x : Fin N → ℂ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧
    ∀ h : Fin N → ℂ, (∀ k : ℤ, |k| ≤ (f : ℤ) → lowSample h k = 0) →
      (∑ t : Fin N, if x t ≠ 0 then ‖h t‖ else 0) ≤
        ρ * ∑ t : Fin N, if x t = 0 then ‖h t‖ else 0

-- [REPAIR] IMPLICIT_GUARD 沿用稳定性模型的正截止频率及正交投影所需的频点数上界。
def claim_4 : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ N f : ℕ, 0 < f → 2*f + 1 ≤ N →
    ∀ x : Fin N → ℂ, gridGap f x →
      nullBound f x (1 - α / resolutionRatio N f ^ 2) ∧
      (3.03 ≤ resolutionRatio N f →
        nullBound f x (1 - 0.0883 / resolutionRatio N f ^ 2))

def separatedOnCircle (T : Finset UnitAddCircle) (g : ℝ) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, s ≠ t → g ≤ dist s t

def interpolatesPhases (f : ℕ) (T : Finset UnitAddCircle) : Prop :=
  ∀ v : UnitAddCircle → ℂ, (∀ t ∈ T, ‖v t‖ = 1) →
    ∃ c : ℤ → ℂ,
      let q := fun t : UnitAddCircle =>
        ∑ k ∈ Finset.Icc (-(f : ℤ)) (f : ℤ), c k * fourier k t
      (∀ t ∈ T, q t = v t) ∧ ∀ t : UnitAddCircle, t ∉ T → ‖q t‖ < 1

def uniquelyRecovered (f : ℕ) (T : Finset UnitAddCircle) (a : UnitAddCircle → ℂ) : Prop :=
  let x : ComplexMeasure UnitAddCircle := ∑ t ∈ T, VectorMeasure.dirac t (a t)
  ∀ μ : ComplexMeasure UnitAddCircle, μ.variation Set.univ < ⊤ →
    (∀ k : ℤ, |k| ≤ (f : ℤ) →
      μ.integral (fun t => fourier (-k) t) (ContinuousLinearMap.mul ℝ ℂ) =
        x.integral (fun t => fourier (-k) t) (ContinuousLinearMap.mul ℝ ℂ)) →
    μ.variation Set.univ ≤ x.variation Set.univ → μ = x

def claim_5 : Prop :=
  ∀ f : ℕ, 128 ≤ f → ∀ (T : Finset UnitAddCircle) (a : UnitAddCircle → ℂ),
    (∀ t ∈ T, a t ≠ 0) →
    (separatedOnCircle T (2 / (f : ℝ)) → uniquelyRecovered f T a) ∧
    ((∀ t ∈ T, (a t).im = 0) → separatedOnCircle T (1.87 / (f : ℝ)) →
      uniquelyRecovered f T a)

def claim_6 : Prop :=
  ∀ f : ℕ, 128 ≤ f → ∀ T : Finset UnitAddCircle,
    separatedOnCircle T (2 / (f : ℝ)) → interpolatesPhases f T

def claim_7 : Prop :=
  ∀ (f : ℕ) (T : Finset UnitAddCircle) (a : UnitAddCircle → ℂ),
    (∀ t ∈ T, a t ≠ 0) → interpolatesPhases f T → uniquelyRecovered f T a

def separatedOnTorus (T : Finset (UnitAddCircle × UnitAddCircle)) (g : ℝ) : Prop :=
  ∀ r ∈ T, ∀ s ∈ T, r ≠ s → g ≤ max (dist r.1 s.1) (dist r.2 s.2)

-- [REPAIR] TYPO_FIX 末式的 t 和 t_j 指同一二维变量 r 和 r_j。
def claim_8 : Prop :=
  ∀ f : ℕ, 512 ≤ f → ∀ T : Finset (UnitAddCircle × UnitAddCircle),
    separatedOnTorus T (2.38 / (f : ℝ)) →
    ∀ v : UnitAddCircle × UnitAddCircle → ℝ, (∀ r ∈ T, |v r| = 1) →
      ∃ c : ℤ → ℤ → ℂ,
        let q := fun r : UnitAddCircle × UnitAddCircle =>
          ∑ k ∈ Finset.Icc (-(f : ℤ)) (f : ℤ), ∑ l ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
            c k l * fourier k r.1 * fourier l r.2
        (∀ r ∈ T, q r = (v r : ℂ)) ∧ ∀ r : UnitAddCircle × UnitAddCircle, r ∉ T → ‖q r‖ < 1

def torusRecovery (f : ℕ) (T : Finset (UnitAddCircle × UnitAddCircle))
    (a : UnitAddCircle × UnitAddCircle → ℂ) (realOnly : Bool) : Prop :=
  let x : ComplexMeasure (UnitAddCircle × UnitAddCircle) :=
    ∑ r ∈ T, VectorMeasure.dirac r (a r)
  ∀ μ : ComplexMeasure (UnitAddCircle × UnitAddCircle), μ.variation Set.univ < ⊤ →
    (realOnly = true → μ.im = 0) →
    (∀ k l : ℤ, |k| ≤ (f : ℤ) → |l| ≤ (f : ℤ) →
      μ.integral (fun r => fourier (-k) r.1 * fourier (-l) r.2) (ContinuousLinearMap.mul ℝ ℂ) =
        x.integral (fun r => fourier (-k) r.1 * fourier (-l) r.2) (ContinuousLinearMap.mul ℝ ℂ)) →
    μ.variation Set.univ ≤ x.variation Set.univ → μ = x

-- [REPAIR] IMPLICIT_GUARD 截止频率为正以定义分辨率。定理正文未给附录证明的频率下界。
def claim_9 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ, 0 < f → ∀ (T : Finset (UnitAddCircle × UnitAddCircle))
    (a : UnitAddCircle × UnitAddCircle → ℂ), (∀ r ∈ T, a r ≠ 0) →
    ((∀ r ∈ T, (a r).im = 0) → separatedOnTorus T (2.38 / (f : ℝ)) →
      torusRecovery f T a true) ∧
    (separatedOnTorus T (C / (f : ℝ)) → torusRecovery f T a false)

noncomputable def periodCoeff (u : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ t in Set.Ico (0 : ℝ) 1, u t * fourier (-k) (t : UnitAddCircle)

def periodDerivative (u : ℝ → ℂ) (m : ℕ) (μ : ComplexMeasure UnitAddCircle) : Prop :=
  μ.variation Set.univ < ⊤ ∧
    ∀ k : ℤ, μ.integral (fun t => fourier (-k) t) (ContinuousLinearMap.mul ℝ ℂ) =
      (Complex.I * 2 * Real.pi * (k : ℂ)) ^ (m + 1) * periodCoeff u k

def periodicSpline (T : Finset UnitAddCircle) (m : ℕ) (x : ℝ → ℂ) : Prop :=
  Function.Periodic x 1 ∧ IntegrableOn x (Set.Ico (0 : ℝ) 1) ∧
  (∀ j : ℕ, j < m → ContDiff ℝ j x) ∧
  ∀ a b : ℝ, a < b → (∀ t ∈ Set.Ioo a b, (t : UnitAddCircle) ∉ T) →
    ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧ ∀ t ∈ Set.Ioo a b, x t = P.eval (t : ℂ)

-- [REPAIR] IMPLICIT_GUARD 正频率定义间距。按周期分布表达求导及相等，零阶跳点的单点取值不影响恢复。
-- [REPAIR] SAFE_GENERALIZATION 各段允许次数至多为 m，包含论文所写的 m 次情形。
def claim_10 : Prop :=
  ∀ (f m : ℕ), 0 < f → ∀ (T : Finset UnitAddCircle) (x : ℝ → ℂ),
    periodicSpline T m x → separatedOnCircle T (2 / (f : ℝ)) →
    ∃ μ : ComplexMeasure UnitAddCircle, periodDerivative x m μ ∧
      ∀ (u : ℝ → ℂ) (ν : ComplexMeasure UnitAddCircle),
        Function.Periodic u 1 → IntegrableOn u (Set.Ico (0 : ℝ) 1) →
        periodDerivative u m ν →
        (∀ k : ℤ, |k| ≤ (f : ℤ) → periodCoeff u k = periodCoeff x k) →
        ν.variation Set.univ ≤ μ.variation Set.univ →
        u =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] x

end Audit.A10889

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11488s12

-- 二元测量系综定义：矩阵元素由独立同分布对称伯努利随机变量按维数平方根归一化生成
def IsBinaryEnsemble {K N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀)
    (X : Fin K → Fin N → Ω₀ → ℝ)
    (F : Ω₀ → Matrix (Fin K) (Fin N) ℝ) : Prop :=
  (∀ k : Fin K, ∀ t : Fin N, Measurable (X k t)) ∧
  ProbabilityTheory.iIndepFun (fun p : Fin K × Fin N => X p.1 p.2) μ ∧
  (∀ k : Fin K, ∀ t : Fin N,
    μ {ω : Ω₀ | X k t ω = 1} = (1 : ENNReal) / 2 ∧
    μ {ω : Ω₀ | X k t ω = -1} = (1 : ENNReal) / 2) ∧
  (∀ ω : Ω₀, ∀ k : Fin K, ∀ t : Fin N,
    F ω k t = (1 / Real.sqrt (N : ℝ)) * X k t ω)

-- 精确重构原理中的对偶向量条件：在支撑集上等于符号向量，属于测量矩阵行空间，且在补集上绝对值不超过二分之一
def HasERPVector {K N : ℕ} (M : Matrix (Fin K) (Fin N) ℝ)
    (T : Finset (Fin N)) (σ : Fin N → ℝ) : Prop :=
  ∃ P : Fin N → ℝ,
    (∀ t ∈ T, P t = σ t) ∧
    (∃ V : Fin K → ℝ, ∀ t : Fin N, P t = ∑ k : Fin K, M k t * V k) ∧
    (∀ t : Fin N, t ∉ T → |P t| ≤ 1 / 2)

-- [REPAIR] IMPLICIT_GUARD: 补充 2 ≤ N 以保证过采样因子 log N > 0，避免 N = 1 时 K / log N 出现除以零退化
def claim_1 : Prop :=
  ∃ α₀ : ℝ, 0 < α₀ ∧
  ∃ ρ : ℝ, 0 < ρ ∧
  ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C : ℝ, 0 < C ∧
    ∀ (N K : ℕ), 2 ≤ N → 1 ≤ K → K ≤ N →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (μ : MeasureTheory.Measure Ω₀)
      [MeasureTheory.IsProbabilityMeasure μ]
      (X : Fin K → Fin N → Ω₀ → ℝ)
      (F : Ω₀ → Matrix (Fin K) (Fin N) ℝ),
      IsBinaryEnsemble μ X F →
      ∀ (T : Finset (Fin N)),
        (T.card : ℝ) ≤ α * (K : ℝ) / Real.log (N : ℝ) →
        ∀ (σ : Fin N → ℝ), (∀ t ∈ T, |σ t| = 1) →
          1 - C * (N : ℝ) ^ (-ρ / α) ≤
            (μ {ω : Ω₀ | HasERPVector (F ω) T σ}).toReal

end Audit.A11488s12

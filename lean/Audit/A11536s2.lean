import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11536s2

-- 离散信号支撑集定义
noncomputable def signalSupp {N : ℕ} (f : Fin N → ℂ) : Finset (Fin N) :=
  Finset.univ.filter (fun t => f t ≠ 0)

-- 离散信号符号向量定义
noncomputable def sgnVec {N : ℕ} (f : Fin N → ℂ) (t : Fin N) : ℂ :=
  if f t ≠ 0 then f t / (‖f t‖ : ℂ) else 0

-- 随机频率子集定义
def freqSet {N : ℕ} {Ω_prob : Type}
    (I : Fin N → Ω_prob → ℕ) (ω : Ω_prob) : Finset (Fin N) :=
  Finset.univ.filter (fun j => I j ω = 1)

-- 限制算子定义
def iotaRestrict {N : ℕ} (T : Finset (Fin N)) (g : Fin N → ℂ) :
    {t : Fin N // t ∈ T} → ℂ :=
  fun t => g t.1

-- 辅助线性算子定义
noncomputable def opH {N : ℕ} (T : Finset (Fin N)) (Ω : Finset (Fin N))
    (u : {t : Fin N // t ∈ T} → ℂ) (t : Fin N) : ℂ :=
  - ∑ j ∈ Ω, ∑ t' : {x : Fin N // x ∈ T},
      if t'.1 ≠ t then
        Complex.exp (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / (N : ℝ)) *
          ((t.1 : ℝ) - (t'.1 : ℝ)))) * u t'
      else 0

-- 复合算子单步迭代定义
noncomputable def stepHIota {N : ℕ} (T : Finset (Fin N)) (Ω : Finset (Fin N))
    (g : Fin N → ℂ) : Fin N → ℂ :=
  opH T Ω (iotaRestrict T g)

-- 截断诺伊曼级数单项向量定义
noncomputable def vecXm {N : ℕ} (T : Finset (Fin N)) (Ω : Finset (Fin N))
    (f : Fin N → ℂ) (m : ℕ) : Fin N → ℂ :=
  ((stepHIota T Ω)^[m]) (sgnVec f)

-- 黄金分割比常数定义
noncomputable def goldenRatio : ℝ :=
  (1 + Real.sqrt 5) / 2

-- 采样率对数参数定义
noncomputable def cTau (τ : ℝ) : ℝ :=
  Real.exp 1 * Real.log ((1 - τ) / τ)

-- 矩估计第一项定义
noncomputable def termA (N : ℕ) (cardT : ℕ) (τ : ℝ) (n : ℕ) : ℝ :=
  ((2 * (n : ℝ) - 1) ^ (2 * n)) * ((cTau τ) ^ (-(2 * (n : ℤ) - 1))) *
    (N : ℝ) * ((cardT : ℝ) ^ (2 * n))

-- 矩估计第二项定义
noncomputable def termB (N : ℕ) (cardT : ℕ) (τ : ℝ) (n : ℕ) : ℝ :=
  ((Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) * ((2 : ℝ) ^ n))) *
    ((τ / (1 - τ)) ^ n) * ((N : ℝ) ^ n) * ((cardT : ℝ) ^ (n + 1))

-- 矩估计渐近常数定义
noncomputable def gammaParam (τ : ℝ) : ℝ :=
  Real.sqrt (2 * (goldenRatio ^ 2) / (1 - τ))

-- [REPAIR] IMPLICIT_GUARD: 补充离散傅里叶变换信号长度正性条件 N > 0 及非零信号支撑集非空条件以排除除以零退化；补充级数项阶数 m > 0 与偶矩半阶数 k > 0（使 n = k * m >= 1）；结合第四节证明所用收敛域将采样参数限制在 0 < τ < 1 / 2 以保证对数项为正且分母非零；对随机变量补充可测性与结论中的可积性断言以防止博赫纳积分退化为零；第二条估计式按文中引用的前置命题显式附带对应的条件不等式。
def claim_1 : Prop :=
  ∀ (N : ℕ), 0 < N →
  ∀ (f : Fin N → ℂ), (signalSupp f).Nonempty →
  ∀ (τ : ℝ), 0 < τ → τ < 1 / 2 →
  ∀ (Ω_prob : Type) [MeasurableSpace Ω_prob]
    (μ : MeasureTheory.Measure Ω_prob) [MeasureTheory.IsProbabilityMeasure μ]
    (I : Fin N → Ω_prob → ℕ),
    (∀ j : Fin N, Measurable (I j)) →
    ProbabilityTheory.iIndepFun I μ →
    (∀ (j : Fin N) (ω : Ω_prob), I j ω = 0 ∨ I j ω = 1) →
    (∀ j : Fin N, μ {ω : Ω_prob | I j ω = 1} = ENNReal.ofReal τ) →
    (∀ j : Fin N, μ {ω : Ω_prob | I j ω = 0} = ENNReal.ofReal (1 - τ)) →
  ∀ (m k n : ℕ), 0 < m → 0 < k → n = k * m →
  ∀ (t_0 : Fin N),
    let T := signalSupp f
    let rv : Ω_prob → ℝ := fun ω =>
      ‖vecXm T (freqSet I ω) f m t_0‖ ^ (2 * k)
    MeasureTheory.Integrable rv μ ∧
    (∫ ω, rv ω ∂μ ≤
      (1 / (T.card : ℝ)) * (n : ℝ) * (goldenRatio ^ (2 * n)) *
        max (termA N T.card τ n) (termB N T.card τ n)) ∧
    (termA N T.card τ n ≤
      ((2 : ℝ) ^ (n + 1)) * Real.exp (-(n : ℝ)) * ((n : ℝ) ^ n) *
        ((τ / (1 - τ)) ^ n) * ((N : ℝ) ^ n) * ((T.card : ℝ) ^ n) →
      ∫ ω, rv ω ∂μ ≤
        2 * Real.exp (-(n : ℝ)) * ((gammaParam τ) ^ (2 * n)) *
          ((n : ℝ) ^ (n + 1)) * ((T.card : ℝ) ^ n) * ((|τ * (N : ℝ)|) ^ n))

end Audit.A11536s2

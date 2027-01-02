import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11488s13

-- 复值离散向量的二范数平方与无穷范数
noncomputable def l2NormSq {N : ℕ} (a : Fin N → ℂ) : ℝ :=
  ∑ k : Fin N, ‖a k‖ ^ 2

noncomputable def linfNorm {N : ℕ} (a : Fin N → ℂ) : ℝ :=
  let m : NNReal := (Finset.univ : Finset (Fin N)).sup (fun k : Fin N => ‖a k‖₊)
  (m : ℝ)

-- 参数为 τ 的独立同分布零一伯努利随机变量序列条件
def IsIIDBernoulliSeq {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀) (τ : ℝ) (I : Fin N → Ω₀ → ℝ) : Prop :=
  (∀ k : Fin N, Measurable (I k)) ∧
  ProbabilityTheory.iIndepFun I μ ∧
  (∀ k : Fin N, ∀ ω : Ω₀, I k ω = 0 ∨ I k ω = 1) ∧
  (∀ k : Fin N, μ {ω : Ω₀ | I k ω = 1} = ENNReal.ofReal τ)

-- [REPAIR] IMPLICIT_GUARD: 补充正维数条件 1 ≤ N（对应非空指标集 Z_N）与正阈值条件 0 < lam（原文紧随其后指出该参数为尾概率阈值，负阈值下不等式不成立）
def claim_1 : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
  ∀ (τ : ℝ), 0 < τ → τ < 1 →
  ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (μ : MeasureTheory.Measure Ω₀)
    [MeasureTheory.IsProbabilityMeasure μ]
    (I : Fin N → Ω₀ → ℝ),
    IsIIDBernoulliSeq μ τ I →
    ∀ (a : Fin N → ℂ) (lam : ℝ), 0 < lam →
      let σ_sq : ℝ := τ * (1 - τ) * l2NormSq a
      (μ {ω : Ω₀ | ‖∑ k : Fin N, ((I k ω - τ : ℝ) : ℂ) * a k‖ > lam}).toReal ≤
        4 * Real.exp (- (lam ^ 2 / (4 * (σ_sq + lam * linfNorm a / (3 * Real.sqrt 2)))))

end Audit.A11488s13

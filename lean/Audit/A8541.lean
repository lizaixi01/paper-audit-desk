import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8541

open MeasureTheory

-- 指示函数，原文记号 I(pi(x) = a)，第 2.1 节
def drInd {𝒳 𝒜 : Type*} [DecidableEq 𝒜] (π : 𝒳 → 𝒜) (x : 𝒳) (a : 𝒜) : ℝ :=
  if π x = a then 1 else 0

-- 奖励模型偏差，原文 Delta(a, x) = rhohat_a(x) - rho_a(x)，第 3 节
def drDelta {𝒳 𝒜 : Type*} (ρhat ρ : 𝒜 → 𝒳 → ℝ) (a : 𝒜) (x : 𝒳) : ℝ :=
  ρhat a x - ρ a x

-- 倾向模型偏差，历史依赖版，原文 delta(a, x, h) = 1 - p(a|x,h) / phat(a|x,h)，第 3 节
noncomputable def drDeltaH {𝒳 ℋ 𝒜 : Type*} (p phat : 𝒜 → 𝒳 → ℋ → ℝ) (a : 𝒜) (x : 𝒳) (h : ℋ) : ℝ :=
  1 - p a x h / phat a x h

-- 倾向模型偏差，平稳版，原文第 4 节略去历史依赖
noncomputable def drDeltaS {𝒳 𝒜 : Type*} (p phat : 𝒜 → 𝒳 → ℝ) (a : 𝒜) (x : 𝒳) : ℝ :=
  1 - p a x / phat a x

-- 单条数据上的双重稳健项，式 (1) 的被加项，历史依赖版
noncomputable def drTermH {𝒳 ℋ 𝒜 : Type*} [DecidableEq 𝒜] (π : 𝒳 → 𝒜) (ρhat : 𝒜 → 𝒳 → ℝ)
    (phat : 𝒜 → 𝒳 → ℋ → ℝ) (x : 𝒳) (h : ℋ) (a : 𝒜) (r : 𝒜 → ℝ) : ℝ :=
  (r a - ρhat a x) * drInd π x a / phat a x h + ρhat (π x) x

-- 单条数据上的双重稳健项，平稳版
noncomputable def drTermS {𝒳 𝒜 : Type*} [DecidableEq 𝒜] (π : 𝒳 → 𝒜) (ρhat : 𝒜 → 𝒳 → ℝ)
    (phat : 𝒜 → 𝒳 → ℝ) (x : 𝒳) (a : 𝒜) (r : 𝒜 → ℝ) : ℝ :=
  (r a - ρhat a x) * drInd π x a / phat a x + ρhat (π x) x

-- 原文第 4 节的 epsilon = (r_a - rho_a) I / phat，平稳版
noncomputable def drEps {𝒳 𝒜 : Type*} [DecidableEq 𝒜] (π : 𝒳 → 𝒜) (ρ : 𝒜 → 𝒳 → ℝ)
    (phat : 𝒜 → 𝒳 → ℝ) (x : 𝒳) (a : 𝒜) (r : 𝒜 → ℝ) : ℝ :=
  (r a - ρ a x) * drInd π x a / phat a x

-- 方差 Var[Y] = E[(Y - E Y)^2]
noncomputable def drVar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  ∫ ω, (Y ω - ∫ ω', Y ω' ∂μ) ^ 2 ∂μ

-- 上下文方差 Var_x[f(x)]，其中 x 的分布由 Xc 给出
noncomputable def drVarCtx {Ω 𝒳 : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Xc : Ω → 𝒳)
    (f : 𝒳 → ℝ) : ℝ :=
  ∫ ω, (f (Xc ω) - ∫ ω', f (Xc ω') ∂μ) ^ 2 ∂μ

-- 原文 rho_{pi(x)} + Delta * delta，平稳版，定理 2 第二项的被求方差量
noncomputable def drMeanFun {𝒳 𝒜 : Type*} (π : 𝒳 → 𝒜) (ρ ρhat : 𝒜 → 𝒳 → ℝ)
    (p phat : 𝒜 → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  ρ (π x) x + drDelta ρhat ρ (π x) x * drDeltaS p phat (π x) x

-- 原文 ((1 - p) / p) * Delta^2 * (1 - delta)^2，定理 2 第三项的被积量
noncomputable def drPenFun {𝒳 𝒜 : Type*} (π : 𝒳 → 𝒜) (ρ ρhat : 𝒜 → 𝒳 → ℝ)
    (p phat : 𝒜 → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  (1 - p (π x) x) / p (π x) x * (drDelta ρhat ρ (π x) x) ^ 2
    * (1 - drDeltaS p phat (π x) x) ^ 2

-- 定理 1：双重稳健估计量的偏差公式
def claim_1 : Prop :=
  ∀ {Ω 𝒳 ℋ 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace ℋ] [MeasurableSpace 𝒜] [DecidableEq 𝒜] [Fintype 𝒜]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (_hm : 0 < m) (π : 𝒳 → 𝒜) (ρ ρhat : 𝒜 → 𝒳 → ℝ)
    (p phat : 𝒜 → 𝒳 → ℋ → ℝ)
    (X : Fin m → Ω → 𝒳) (H : Fin m → Ω → ℋ) (A : Fin m → Ω → 𝒜)
    (rvec : Fin m → Ω → 𝒜 → ℝ) (Xc : Ω → 𝒳),
    (∀ i, Measurable (X i)) → (∀ i, Measurable (H i)) →
    (∀ i, Measurable (A i)) →
    (∀ i a, Measurable (fun ω => rvec i ω a)) → Measurable Xc →
    (∀ i ω a, 0 ≤ rvec i ω a ∧ rvec i ω a ≤ 1) →
    (∀ a x, 0 ≤ ρ a x ∧ ρ a x ≤ 1) →
    (∀ a x h, 0 ≤ p a x h ∧ p a x h ≤ 1) →
    (∀ a x h, 0 ≤ phat a x h ∧ phat a x h ≤ 1) →
    (∀ x h, phat (π x) x h ≠ 0) →
    (∀ i (u v : 𝒳 → ℋ → ℝ),
      ∫ ω, drInd π (X i ω) (A i ω) *
          (u (X i ω) (H i ω) * rvec i ω (π (X i ω)) + v (X i ω) (H i ω)) ∂μ
        = ∫ ω, p (π (X i ω)) (X i ω) (H i ω) *
          (u (X i ω) (H i ω) * ρ (π (X i ω)) (X i ω)
            + v (X i ω) (H i ω)) ∂μ) →
    (∀ i, ∫ ω, ρ (π (X i ω)) (X i ω) ∂μ
      = ∫ ω, ρ (π (Xc ω)) (Xc ω) ∂μ) →
    (∀ i, Integrable
      (fun ω => drTermH π ρhat phat (X i ω) (H i ω) (A i ω) (rvec i ω)) μ) →
    (∀ i, Integrable (fun ω => ρhat (π (X i ω)) (X i ω)) μ) →
    (∀ i, Integrable (fun ω => p (π (X i ω)) (X i ω) (H i ω) *
        ((1 / phat (π (X i ω)) (X i ω) (H i ω)) * ρ (π (X i ω)) (X i ω)
          + (-(ρhat (π (X i ω)) (X i ω)
            / phat (π (X i ω)) (X i ω) (H i ω))))) μ) →
    (∀ i, Integrable (fun ω => ρ (π (X i ω)) (X i ω)) μ) →
    (∀ i, Integrable (fun ω => drDelta ρhat ρ (π (X i ω)) (X i ω) *
        drDeltaH p phat (π (X i ω)) (X i ω) (H i ω)) μ) →
    |∫ ω, (1 / (m : ℝ)) * ∑ i,
        drTermH π ρhat phat (X i ω) (H i ω) (A i ω) (rvec i ω) ∂μ
      - ∫ ω, ρ (π (Xc ω)) (Xc ω) ∂μ|
      = (1 / (m : ℝ)) * |∫ ω, ∑ i, drDelta ρhat ρ (π (X i ω)) (X i ω) *
          drDeltaH p phat (π (X i ω)) (X i ω) (H i ω) ∂μ|

-- 定理 2：平稳情形下双重稳健估计量的方差公式
def claim_2 : Prop :=
  ∀ {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒜] [DecidableEq 𝒜] [Fintype 𝒜]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (hm : 0 < m) (π : 𝒳 → 𝒜) (ρ ρhat : 𝒜 → 𝒳 → ℝ)
    (p phat : 𝒜 → 𝒳 → ℝ) (q : 𝒳 → ℝ)
    (X : Fin m → Ω → 𝒳) (A : Fin m → Ω → 𝒜)
    (rvec : Fin m → Ω → 𝒜 → ℝ) (Xc : Ω → 𝒳),
    (∀ i, Measurable (X i)) → (∀ i, Measurable (A i)) →
    (∀ i a, Measurable (fun ω => rvec i ω a)) → Measurable Xc →
    (∀ i ω a, 0 ≤ rvec i ω a ∧ rvec i ω a ≤ 1) →
    (∀ a x, 0 ≤ ρ a x ∧ ρ a x ≤ 1) →
    (∀ x, 0 ≤ q x ∧ q x ≤ 1) →
    (∀ a x, 0 ≤ p a x ∧ p a x ≤ 1) →
    (∀ a x, 0 ≤ phat a x ∧ phat a x ≤ 1) →
    (∀ x, phat (π x) x ≠ 0) →
    (∀ x, p (π x) x ≠ 0) →
    (∀ i (u v : 𝒳 → ℝ),
      ∫ ω, drInd π (X i ω) (A i ω) *
          (u (X i ω) * rvec i ω (π (X i ω)) + v (X i ω)) ∂μ
        = ∫ ω, p (π (X i ω)) (X i ω) *
          (u (X i ω) * ρ (π (X i ω)) (X i ω) + v (X i ω)) ∂μ) →
    (∀ i (u v w : 𝒳 → ℝ),
      ∫ ω, drInd π (X i ω) (A i ω) *
          (u (X i ω) * (rvec i ω (π (X i ω))) ^ 2
            + v (X i ω) * rvec i ω (π (X i ω)) + w (X i ω)) ∂μ
        = ∫ ω, p (π (X i ω)) (X i ω) *
          (u (X i ω) * q (X i ω)
            + v (X i ω) * ρ (π (X i ω)) (X i ω) + w (X i ω)) ∂μ) →
    (∀ i (f : 𝒳 → ℝ), Integrable (fun ω => f (X i ω)) μ →
      Integrable (fun ω => f (Xc ω)) μ →
      ∫ ω, f (X i ω) ∂μ = ∫ ω, f (Xc ω) ∂μ) →
    (∀ i, ∫ ω, (drEps π ρ phat (X i ω) (A i ω) (rvec i ω)) ^ 2 ∂μ
      = ∫ ω, (drEps π ρ phat (X ⟨0, hm⟩ ω) (A ⟨0, hm⟩ ω)
          (rvec ⟨0, hm⟩ ω)) ^ 2 ∂μ) →
    (∀ i j, i ≠ j →
      ∫ ω, drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω)
          * drTermS π ρhat phat (X j ω) (A j ω) (rvec j ω) ∂μ
        = (∫ ω, drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω) ∂μ)
          * ∫ ω, drTermS π ρhat phat (X j ω) (A j ω) (rvec j ω) ∂μ) →
    (∀ i, Integrable
      (fun ω => drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω)) μ) →
    (∀ i j, Integrable (fun ω =>
      drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω)
        * drTermS π ρhat phat (X j ω) (A j ω) (rvec j ω)) μ) →
    (∀ i, Integrable (fun ω =>
      (drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω)) ^ 2) μ) →
    (∀ i, Integrable (fun ω =>
      (drEps π ρ phat (X i ω) (A i ω) (rvec i ω)) ^ 2) μ) →
    (∀ i, Integrable (fun ω => ρhat (π (X i ω)) (X i ω)) μ) →
    (∀ i, Integrable (fun ω => p (π (X i ω)) (X i ω) *
        ((1 / phat (π (X i ω)) (X i ω)) * ρ (π (X i ω)) (X i ω)
          + (-(ρhat (π (X i ω)) (X i ω) / phat (π (X i ω)) (X i ω))))) μ) →
    (∀ i, Integrable (fun ω => (ρhat (π (X i ω)) (X i ω)) ^ 2) μ) →
    (∀ i, Integrable (fun ω => p (π (X i ω)) (X i ω) *
        ((1 / (phat (π (X i ω)) (X i ω)) ^ 2) * q (X i ω)
          + (2 * ρhat (π (X i ω)) (X i ω) / phat (π (X i ω)) (X i ω)
            - 2 * ρhat (π (X i ω)) (X i ω)
              / (phat (π (X i ω)) (X i ω)) ^ 2)
            * ρ (π (X i ω)) (X i ω)
          + ((ρhat (π (X i ω)) (X i ω)) ^ 2
              / (phat (π (X i ω)) (X i ω)) ^ 2
            - 2 * (ρhat (π (X i ω)) (X i ω)) ^ 2
              / phat (π (X i ω)) (X i ω)))) μ) →
    (∀ i, Integrable (fun ω => p (π (X i ω)) (X i ω)
        * (q (X i ω) - (ρ (π (X i ω)) (X i ω)) ^ 2)
        / (phat (π (X i ω)) (X i ω)) ^ 2) μ) →
    (∀ i, Integrable (fun ω =>
      (drMeanFun π ρ ρhat p phat (X i ω)) ^ 2) μ) →
    (∀ i, Integrable (fun ω => drPenFun π ρ ρhat p phat (X i ω)) μ) →
    Integrable (fun ω => drMeanFun π ρ ρhat p phat (Xc ω)) μ →
    Integrable (fun ω => (drMeanFun π ρ ρhat p phat (Xc ω)) ^ 2) μ →
    Integrable (fun ω => drPenFun π ρ ρhat p phat (Xc ω)) μ →
    drVar μ (fun ω => (1 / (m : ℝ)) * ∑ i,
        drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω))
      = (1 / (m : ℝ)) *
        ((∫ ω, (drEps π ρ phat (X ⟨0, hm⟩ ω) (A ⟨0, hm⟩ ω)
            (rvec ⟨0, hm⟩ ω)) ^ 2 ∂μ)
          + drVarCtx μ Xc (drMeanFun π ρ ρhat p phat)
          + ∫ ω, drPenFun π ρ ρhat p phat (Xc ω) ∂μ)

end Audit.A8541

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7370

open Filter
open scoped Topology

/-- 独立集：不含任何边的顶点集。 -/
def indepSet {n : ℕ} (E : Finset (Finset (Fin n))) (Z : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, ∃ x ∈ e, x ∉ Z

/-- 独立数：最大独立集的大小。 -/
noncomputable def hyperAlpha (n : ℕ) (E : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact ((Finset.univ.powerset).filter (fun Z => indepSet E Z)).sup (fun Z => Z.card)

/-- r-度：包含给定 r-集的边数。 -/
def rDeg {n : ℕ} (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (E.filter (fun e => S ⊆ e)).card

/-- 最大 r-度：所有 r-集上 r-度的最大值。 -/
noncomputable def rDegMax (n r : ℕ) (E : Finset (Finset (Fin n))) : ℕ :=
  (Finset.univ.powersetCard r).sup (fun S => rDeg E S)

/-- Theorem 1（主定理）：最大 r-度受限时的独立数下界。
原文：Fix r ≥ 2. There exists c_r > 0 such that if H is an (r + 1)-graph on n vertices
with maximum r-degree d < n/(log n)^{3r^2}, then α(H) ≥ c_r (n/d log n/d)^{1/r},
where c_r > 0 and c_r ~ r/e as r → ∞.
读法：c_r 是不依赖 r 的一条统一序列，故 ∃ c 放在 ∀ r 之外；c_r ~ r/e 写成 c r / (r/e) → 1。
0 < d 照摘要（正文定理 1 省略），不加时 d = 0 会让 n/d、log(n/d) 落进除零与对数零约定而平凡成立。 -/
def claim_1 : Prop :=
  ∃ c : ℕ → ℝ, (∀ r : ℕ, 2 ≤ r → 0 < c r) ∧
    Tendsto (fun r : ℕ => c r / ((r : ℝ) / Real.exp 1)) atTop (𝓝 1) ∧
    ∀ (r : ℕ), 2 ≤ r →
      ∀ (n : ℕ) (E : Finset (Finset (Fin n))),
        (∀ e ∈ E, e.card = r + 1) →
        0 < rDegMax n r E →
        (rDegMax n r E : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ (3 * r ^ 2) →
        c r * (((n : ℝ) / (rDegMax n r E : ℝ)) *
          Real.log ((n : ℝ) / (rDegMax n r E : ℝ))) ^ (1 / (r : ℝ)) ≤ (hyperAlpha n E : ℝ)

/-- Lemma 3 第 1 部分：独立变量和的 Bernstein 型尾界。
原文：Let U be a sum of independent random variables U_1,...,U_n such that E(U) = μ and
U_i ≤ E(U_i) + b for all i. Let V be the variance of U. Then for any λ>0:
P(U ≥ μ + λ) ≤ e^{-λ²/(2V + bλ)}.
读法：平方可积（MemLp 2）确保方差是真实有限值；b > 0 保证分母 2V + bλ 不为零
（b = 0 且方差为零时分母为 0，除零约定会给出 exp 0 = 1）。 -/
def claim_3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (m : ℕ) (U : Fin m → Ω → ℝ),
    (∀ i, MeasureTheory.Integrable (U i) μ) →
    (∀ i, MeasureTheory.MemLp (U i) 2 μ) →
    ProbabilityTheory.iIndepFun U μ →
    ∀ (b lam : ℝ), 0 < b → 0 < lam →
    (∀ i, ∀ᵐ ω ∂μ, U i ω ≤ (∫ ω, U i ω ∂μ) + b) →
    μ {ω | (∑ i, ∫ ω, U i ω ∂μ) + lam ≤ ∑ i, U i ω} ≤
      ENNReal.ofReal (Real.exp (-(lam ^ 2) /
        (2 * ProbabilityTheory.variance (∑ i, U i) μ + b * lam)))

end Audit.A7370

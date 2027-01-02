import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11524s1

-- 矩阵最大元素绝对值范数定义
noncomputable def matrixMaxEntry {n : ℕ} (hn : 0 < n) (E : Fin n → Fin n → ℝ) : ℝ :=
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  (Finset.univ : Finset (Fin n × Fin n)).sup' hne (fun ab => |E ab.1 ab.2|)

-- 各行加权平方和的最大值定义
noncomputable def maxRowWeightedSum {n : ℕ} (hn : 0 < n)
    (δ : Fin n × Fin n → ℝ) (E : Fin n → Fin n → ℝ) : ℝ :=
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  (Finset.univ : Finset (Fin n)).sup' hne
    (fun a => ∑ b : Fin n, δ (a, b) * ((E a b) ^ 2))

-- [REPAIR] IMPLICIT_GUARD: 补充方阵维数正性条件 0 < n 以保证索引集非空，避免空集上确界退化与零的对数退化；补充伯努利采样概率范围 0 <= p <= 1。
-- [REPAIR] IMPLICIT_GUARD: 对随机变量补充可测性条件并在结论中附带可积性断言，以防止博赫纳积分退化为零。
def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n),
  ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
  ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (n : ℝ) * p →
    2 * Real.log (n : ℝ) ≤ (n : ℝ) * p →
  ∀ (E : Fin n → Fin n → ℝ),
  ∀ (Ω_prob : Type) [MeasurableSpace Ω_prob]
    (μ : MeasureTheory.Measure Ω_prob) [MeasureTheory.IsProbabilityMeasure μ]
    (δ : Fin n × Fin n → Ω_prob → ℝ),
    (∀ ab : Fin n × Fin n, Measurable (δ ab)) →
    ProbabilityTheory.iIndepFun δ μ →
    (∀ (ab : Fin n × Fin n) (ω : Ω_prob), δ ab ω = 0 ∨ δ ab ω = 1) →
    (∀ ab : Fin n × Fin n, μ {ω : Ω_prob | δ ab ω = 1} = ENNReal.ofReal p) →
    (∀ ab : Fin n × Fin n, μ {ω : Ω_prob | δ ab ω = 0} = ENNReal.ofReal (1 - p)) →
    let rv : Ω_prob → ℝ := fun ω =>
      (maxRowWeightedSum hn (fun ab => δ ab ω) E) ^ q
    MeasureTheory.Integrable rv μ ∧
    ∫ ω, rv ω ∂μ ≤
      2 * (2 * (n : ℝ) * p * ((matrixMaxEntry hn E) ^ 2)) ^ q

end Audit.A11524s1

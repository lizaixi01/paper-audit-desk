import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6753

/-- 偶三角多项式: 系数序列 a 截断到次数 n 的余弦和. -/
noncomputable def trigPolynomial (n : ℕ) (a : ℕ → ℝ) (φ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k * Real.cos ((k : ℝ) * φ)

/-- 印刷版 Theorem 2 自己重定义的 P_n: 各系数非负且 a_1 > a_0 (不含多项式值非负). -/
def inPAsPrinted (n : ℕ) (a : ℕ → ℝ) : Prop :=
  (∀ k, k ≤ n → 0 ≤ a k) ∧ a 0 < a 1

/-- Landau 比值 (f_n(0) - a_0) / (sqrt(a_1) - sqrt(a_0))^2. -/
noncomputable def landauRatio (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  (trigPolynomial n a 0 - a 0) / ((Real.sqrt (a 1) - Real.sqrt (a 0)) ^ 2)

/-- 某一类系数序列给出的比值集合. -/
def ratioSet (P : ℕ → (ℕ → ℝ) → Prop) (n : ℕ) : Set ℝ :=
  {r | ∃ a, P n a ∧ r = landauRatio n a}

/-- Landau 量 V_n: 比值集合的下确界. -/
noncomputable def Vn (P : ℕ → (ℕ → ℝ) → Prop) (n : ℕ) : ℝ :=
  sInf (ratioSet P n)

/-- Theorem 2 照印刷版: P_n 只要求 a_k ≥ 0 与 a_1 > a_0, V = lim V_n 满足 34.468305 < V < 34.4889920009. -/
def claim_5 : Prop :=
  ∃ V : ℝ, Filter.Tendsto (fun k => Vn inPAsPrinted (k + 2)) Filter.atTop (nhds V) ∧
    34.468305 < V ∧ V < 34.4889920009

/-- Introduction 例子照印刷版: (1 + cos φ)^2 = 3/2 + 2 cos φ + cos 2φ. -/
def claim_10 : Prop :=
  ∀ φ : ℝ, (1 + Real.cos φ) ^ 2 = 3 / 2 + 2 * Real.cos φ + Real.cos (2 * φ)
theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  have h0 := h 0
  norm_num at h0

end Audit.A6753

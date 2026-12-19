import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7635

/-- 偶三角多项式: 系数序列 a 截断到次数 n 的余弦和. -/
noncomputable def trigPolynomial (n : ℕ) (a : ℕ → ℝ) (φ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k * Real.cos ((k : ℝ) * φ)

/-- 论文的 P_n (Introduction tex 78 行): 系数非负、a_1 > a_0、且 f_n(φ) ≥ 0 对一切实 φ. -/
def inP (n : ℕ) (a : ℕ → ℝ) : Prop :=
  (∀ k, k ≤ n → 0 ≤ a k) ∧ a 0 < a 1 ∧ ∀ φ, 0 ≤ trigPolynomial n a φ

/-- Landau 比值 (f_n(0) - a_0) / (sqrt(a_1) - sqrt(a_0))^2. -/
noncomputable def landauRatio (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  (trigPolynomial n a 0 - a 0) / ((Real.sqrt (a 1) - Real.sqrt (a 0)) ^ 2)

/-- 某一类系数序列给出的比值集合. -/
def ratioSet (P : ℕ → (ℕ → ℝ) → Prop) (n : ℕ) : Set ℝ :=
  {r | ∃ a, P n a ∧ r = landauRatio n a}

/-- Landau 量 V_n: 比值集合的下确界. -/
noncomputable def Vn (P : ℕ → (ℕ → ℝ) → Prop) (n : ℕ) : ℝ :=
  sInf (ratioSet P n)

/-- Theorem 2: P_n 为 Introduction 定义的偶三角多项式类, V = lim V_n 满足 34.468305 < V < 34.4889920009. -/
def claim_5 : Prop :=
  ∃ V : ℝ, Filter.Tendsto (fun k => Vn inP (k + 2)) Filter.atTop (nhds V) ∧
    34.468305 < V ∧ V < 34.4889920009

end Audit.A7635

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8808s2

/-- 有限集 X 幂集上的乘积测度 mu_p(A) = p^|A| * (1-p)^|X \ A| -/
noncomputable def prodMeasureSet {X : Type} [Fintype X] (p : ℝ) (A : Finset X) : ℝ :=
  p ^ A.card * (1 - p) ^ (Fintype.card X - A.card)

/-- 子集族 F 的乘积测度 mu_p(F) = ∑_{A ∈ F} mu_p(A) -/
noncomputable def prodMeasure {X : Type} [Fintype X] (p : ℝ) (F : Finset (Finset X)) : ℝ :=
  ∑ A ∈ F, prodMeasureSet p A

/-- F 是非平凡递增性质（向上封闭、非空且不等于全幂集） -/
def IsNontrivialIncreasing {X : Type} [Fintype X] (F : Finset (Finset X)) : Prop :=
  (∀ A ∈ F, ∀ B : Finset X, A ⊆ B → B ∈ F) ∧ F.Nonempty ∧ F ≠ Finset.univ

/-- p 是非平凡递增族 F 的阈值 p_c(F)：满足 p ∈ [0,1] 且 mu_p(F) = 1/2 -/
def IsThreshold {X : Type} [Fintype X] (F : Finset (Finset X)) (p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ prodMeasure p F = 1 / 2

/-- F 是 weakly p-small：存在非负权重 lam 使得每个 A ∈ F 的子集权重和 ≥ 1 且总期望权重 ≤ 1/2 -/
def IsWeaklyPSmall {X : Type} [Fintype X] (F : Finset (Finset X)) (p : ℝ) : Prop :=
  ∃ lam : Finset X → ℝ,
    (∀ S : Finset X, 0 ≤ lam S) ∧
    (∀ A ∈ F, 1 ≤ ∑ S ∈ A.powerset, lam S) ∧
    (∑ S : Finset X, lam S * p ^ S.card) ≤ 1 / 2

/-- qf 是 F 的分数期望阈值 q_f(F)：使 F 为 weakly p-small 的最大 p ∈ [0,1] -/
def IsFracExpThreshold {X : Type} [Fintype X] (F : Finset (Finset X)) (qf : ℝ) : Prop :=
  0 ≤ qf ∧ qf ≤ 1 ∧ IsWeaklyPSmall F qf ∧
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → IsWeaklyPSmall F p → p ≤ qf

/-- A 是 F 的极小元 -/
def IsMinimalIn {X : Type} (F : Finset (Finset X)) (A : Finset X) : Prop :=
  A ∈ F ∧ ∀ B ∈ F, B ⊆ A → B = A

/-- l(F) = max(l_0(F), 2)，其中 l_0(F) 是 F 的最大极小元基数 -/
noncomputable def ellParam {X : Type} [DecidableEq X] (F : Finset (Finset X)) : ℕ :=
  letI := Classical.decPred (IsMinimalIn F)
  max ((F.filter (IsMinimalIn F)).sup Finset.card) 2

/-- 论文 2203.17207v2 Theorem 1.2（分数 Kahn-Kalai 猜想）的独立复核陈述 -/
def claim_1 : Prop :=
  ∃ K : ℝ,
    ∀ (X : Type) [Fintype X] [DecidableEq X] (F : Finset (Finset X)),
      IsNontrivialIncreasing F →
      ∀ (pc qf : ℝ),
        IsThreshold F pc →
        IsFracExpThreshold F qf →
        pc < K * qf * Real.log (ellParam F : ℝ)

end Audit.A8808s2

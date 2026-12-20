import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.Order.Field

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8819s1

/-- 离散分布的香农熵（以 2 为底） -/
noncomputable def shannonEntropy {A : Type} [Fintype A] (P : A → ℝ) : ℝ :=
  ∑ a : A, if P a = 0 then 0 else -(P a * Real.logb 2 (P a))

/-- 独立同分布长度为 n 的乘积分布 -/
noncomputable def prodPMF {A : Type} {n : ℕ} (P : A → ℝ) (y : Fin n → A) : ℝ :=
  ∏ i : Fin n, P (y i)

/-- 单射匹配器输出分布与目标乘积分布之间的归一化信息散度 -/
noncomputable def normDivergence {A : Type} {m n : ℕ} (P : A → ℝ)
    (f : (Fin m → Bool) → (Fin n → A)) : ℝ :=
  (∑ b : Fin m → Bool,
    ((2 : ℝ) ^ m)⁻¹ * Real.logb 2 (((2 : ℝ) ^ m)⁻¹ / prodPMF P (f b))) / (n : ℝ)

/-- 等概率二元随机变量 B 的熵 -/
noncomputable def bitEntropy : ℝ :=
  -((1 / 2 : ℝ) * Real.logb 2 (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.logb 2 (1 / 2 : ℝ))

/-- 论文 1503.05133v1 Proposition 1（逆定理）的独立盲写复核陈述 -/
def claim_1 : Prop :=
  ∀ (A : Type) [Fintype A] (P : A → ℝ),
    (∀ a, 0 ≤ P a) →
    (∑ a : A, P a = 1) →
    ∃ β : ℝ → ℝ,
      (∀ α, 0 < α → 0 < β α) ∧
      Filter.Tendsto β (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ (n m : ℕ) (α : ℝ) (f : (Fin m → Bool) → (Fin n → A)),
        0 < n →
        0 < α →
        Function.Injective f →
        (∀ b i, 0 < P (f b i)) →
        normDivergence P f ≤ α →
        (m : ℝ) / (n : ℝ) ≤ shannonEntropy P / bitEntropy + β α

end Audit.A8819s1

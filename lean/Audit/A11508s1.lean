import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11508s1

-- 参考函数对应的布雷格曼距离
noncomputable def bregmanDist {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h : E → ℝ) (y x : E) : ℝ :=
  h y - h x - inner ℝ (gradient h x) (y - x)

-- 集合内部的选取：若内部非空则取拓扑内部，否则取相对内部
def effectiveInt {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (Q : Set E) : Set E :=
  {x : E | ((interior Q).Nonempty → x ∈ interior Q) ∧
    (¬ (interior Q).Nonempty → x ∈ intrinsicInterior ℝ Q)}

-- 相对光滑性定义
def IsRelSmooth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f h : E → ℝ) (Q : Set E) (L : ℝ) : Prop :=
  ∀ x ∈ effectiveInt Q, ∀ y ∈ effectiveInt Q,
    f y ≤ f x + inner ℝ (gradient f x) (y - x) + L * bregmanDist h y x

-- 相对强凸性定义
def IsRelStronglyConvex {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f h : E → ℝ) (Q : Set E) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ ∀ x ∈ effectiveInt Q, ∀ y ∈ effectiveInt Q,
    f y ≥ f x + inner ℝ (gradient f x) (y - x) + μ * bregmanDist h y x

-- 对偶平均格式的权重序列
noncomputable def dualAvgWeight (L μ : ℝ) (k : ℕ) : ℝ :=
  (1 / (L - μ)) * (L / (L - μ)) ^ k

-- 对偶平均格式子问题的目标函数
noncomputable def dualAvgStepObj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f h : E → ℝ) (L μ : ℝ) (xSeq : ℕ → E) (k : ℕ) (x : E) : ℝ :=
  h x + Finset.sum (Finset.range (k + 1)) (fun i =>
    dualAvgWeight L μ i *
      (f (xSeq i) + inner ℝ (gradient f (xSeq i)) (x - xSeq i) + μ * bregmanDist h x (xSeq i)))

-- 对偶平均格式生成的迭代序列条件
def IsDualAvgSeq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f h : E → ℝ) (Q : Set E) (L μ : ℝ) (xSeq : ℕ → E) : Prop :=
  xSeq 0 ∈ Q ∧
  IsMinOn h Q (xSeq 0) ∧
  h (xSeq 0) = 0 ∧
  ∀ k : ℕ, xSeq (k + 1) ∈ Q ∧ IsMinOn (dualAvgStepObj f h L μ xSeq k) Q (xSeq (k + 1))

-- 定理收敛界中的中间项谓词，在强凸参数为零时由右极限唯一确定
def IsDualAvgMidVal (L μ : ℝ) (k : ℕ) (hx M : ℝ) : Prop :=
  (μ ≠ 0 → M = (μ * hx) / ((1 + μ / (L - μ)) ^ k - 1)) ∧
  (μ = 0 → Filter.Tendsto (fun m => (m * hx) / ((1 + m / (L - m)) ^ k - 1))
    (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds M))

-- 定理三点二：对偶平均格式的收敛性保证
def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E), IsClosed Q → Convex ℝ Q →
    ∀ (f h : E → ℝ),
      ConvexOn ℝ Q f → (∀ x ∈ Q, DifferentiableAt ℝ f x) →
      ConvexOn ℝ Q h → (∀ x ∈ Q, DifferentiableAt ℝ h x) →
      ∀ (L μ : ℝ),
        IsRelSmooth f h Q L →
        IsRelStronglyConvex f h Q μ →
        μ < L →
        ∀ (xSeq : ℕ → E),
          IsDualAvgSeq f h Q L μ xSeq →
          ∀ (k : ℕ) (hk : 1 ≤ k), ∀ x ∈ Q,
            ∃ M : ℝ, IsDualAvgMidVal L μ k (h x) M ∧
              (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) (fun i => f (xSeq i)) - f x ≤ M ∧
              M ≤ ((L - μ) / (k : ℝ)) * h x

end Audit.A11508s1

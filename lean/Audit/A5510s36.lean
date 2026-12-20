import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5510s36

open scoped Classical

-- Remark 3.7 (p.7)：S 是 [0,1]-值相似度，其补 d_S(u,v) = 1 - S(u,v)
-- 是 E^1 上的有界度量。这里取「不加限制」的读法：对任意由连续 t-norm
-- 诱导的相似度 S，d_S 满足度量的三角不等式。
--
-- 相似度按论文 Lemma (pointwise representation) 写成逐点形式：
--   S(u,v) = inf_x ( u(x) <-> v(x) )
-- 其中 <-> 是该 t-norm 的双条件（剩余蕴涵的双向式）。

-- 单位区间作为取值格（论文中的 [0,1]）
abbrev Val2 := ↥unitInterval

-- 连续 t-norm 的剩余格抽象：完备格上的乘法与伴随蕴涵
structure Resid2 (L : Type) [CompleteLattice L] where
  mul : L → L → L
  imp : L → L → L
  comm : ∀ a b, mul a b = mul b a
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one : ∀ a, mul a ⊤ = a
  adjoint : ∀ {a b c}, mul a b ≤ c ↔ a ≤ imp b c

-- 模糊数的上半连续性
def uSC2 (f : ℝ → ℝ) : Prop :=
  ∀ α : ℝ, IsClosed {x : ℝ | α ≤ f x}

-- 模糊数的支集：取正值集合的闭包
def levZero2 (u : ℝ → ℝ) : Set ℝ :=
  closure {x : ℝ | 0 < u x}

-- 模糊数：取值在 [0,1]、正规、准凹、上半连续、紧支集
structure Fuzzy2 (u : ℝ → ℝ) : Prop where
  mem_Icc : ∀ x : ℝ, 0 ≤ u x ∧ u x ≤ 1
  normal : ∃ x0 : ℝ, u x0 = 1
  convex : ∀ x y lam : ℝ, 0 ≤ lam → lam ≤ 1 →
    min (u x) (u y) ≤ u (lam * x + (1 - lam) * y)
  usc : uSC2 u
  compact_support : IsCompact (levZero2 u)

abbrev FN2 := {u : ℝ → ℝ // Fuzzy2 u}

-- 把模糊数在 x 处的取值看成单位区间元素
def val2 (u : FN2) (x : ℝ) : Val2 := ⟨u.val x, u.property.mem_Icc x⟩

-- 逐点双条件：a <-> b = (a => b) ∧ (b => a)
def biImp2 (r : Resid2 Val2) (a b : Val2) : Val2 := r.imp a b ⊓ r.imp b a

-- 相似度 S(u,v) = inf_x (u(x) <-> v(x))（论文 Lemma pointwise representation）
noncomputable def sim2 (r : Resid2 Val2) (u v : FN2) : Val2 :=
  ⨅ x : ℝ, biImp2 r (val2 u x) (val2 v x)

-- 补距离 d_S(u,v) = 1 - S(u,v)（论文 Remark, p.7）
noncomputable def dS2 (r : Resid2 Val2) (u v : FN2) : ℝ := 1 - (sim2 r u v).val

-- Remark 3.7 的无限制度量读法：对任意连续 t-norm，d_S 满足三角不等式
def claim_1 : Prop := ∀ r : Resid2 Val2, Continuous (Function.uncurry r.mul) →
  ∀ u v w : FN2, dS2 r u w ≤ dS2 r u v + dS2 r v w

end Audit.A5510s36

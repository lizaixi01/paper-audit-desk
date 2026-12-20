import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5510s9

open scoped Classical

-- 剩余格结构：一个完备格上的乘法与蕴涵，满足交换、结合、单位元与伴随
structure Resid (L : Type) [CompleteLattice L] where
  mul : L → L → L
  imp : L → L → L
  comm : ∀ a b, mul a b = mul b a
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one : ∀ a, mul a ⊤ = a
  adjoint : ∀ {a b c}, mul a b ≤ c ↔ a ≤ imp b c

-- 取值格为单位区间
abbrev Val := ↥unitInterval

-- 网的下极限：先对尾段取下确界，再对指标取上确界
noncomputable def netLimsup {D : Type} [Preorder D] (f : D → Val) : Val :=
  ⨆ i : D, ⨅ j : ↥(Set.Ici i), f j.val

-- Cauchy 网：任意两个足够靠后的项互相接近到顶
def IsCauchy {S D : Type} [Preorder D] (h : S → S → Val) (x : D → S) : Prop :=
  (⨆ i : D, ⨅ j : ↥(Set.Ici i), ⨅ k : ↥(Set.Ici i), h (x j.val) (x k.val)) = ⊤

-- 正向 Cauchy 网：第二个指标在第一个指标的尾段中
def IsForwardCauchy {S D : Type} [Preorder D] (h : S → S → Val) (x : D → S) : Prop :=
  (⨆ i : D, ⨅ j : ↥(Set.Ici i), ⨅ k : ↥(Set.Ici j.val), h (x j.val) (x k.val)) = ⊤

-- 双极限：网在两个方向上收敛到同一点 a
def HasBiLimit {S D : Type} [Preorder D] (h : S → S → Val) (x : D → S) (a : S) : Prop :=
  ∀ s : S,
    netLimsup (fun j => h s (x j)) = h s a ∧
    netLimsup (fun j => h (x j) s) = h a s

-- 由剩余格诱导的 [0,1]-充实范畴：自反且按乘法传递
def IsEnriched (r : Resid Val) {A : Type} (h : A → A → Val) : Prop :=
  (∀ x, h x x = ⊤) ∧ ∀ x y z, r.mul (h x y) (h y z) ≤ h x z

-- 分离性：双向满值蕴含相等
def IsSeparated {A : Type} (h : A → A → Val) : Prop :=
  ∀ x y, h x y = ⊤ → h y x = ⊤ → x = y

-- Smyth 完备：每个正向 Cauchy 网有双极限
def IsSmythComplete {A : Type} (h : A → A → Val) : Prop :=
  ∀ (D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D] (x : D → A),
    IsForwardCauchy h x → ∃ a, HasBiLimit h x a

-- Proposition 4.5：Smyth 完备的 [0,1]-充实范畴是分离的，且每个正向 Cauchy 网都是 Cauchy 网
def claim_1 : Prop :=
  ∀ (A : Type) (r : Resid Val) (h : A → A → Val),
    IsEnriched r h → IsSmythComplete h →
      IsSeparated h ∧
      ∀ (D : Type) [Preorder D] [IsDirectedOrder D] [Nonempty D] (x : D → A),
        IsForwardCauchy h x → IsCauchy h x

end Audit.A5510s9

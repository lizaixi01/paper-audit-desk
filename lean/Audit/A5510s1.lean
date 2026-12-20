import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5510s1

-- 模糊数表示定理（Proposition 2.3）：函数的上半连续性、水平集、左右部分与分段表示

def fnUSC (f : ℝ → ℝ) : Prop :=
  ∀ α : ℝ, IsClosed {x : ℝ | α ≤ f x}

def fnLevelZero (u : ℝ → ℝ) : Set ℝ :=
  closure {x : ℝ | 0 < u x}

def fnLevelSet (u : ℝ → ℝ) (α : ℝ) : Set ℝ :=
  {x : ℝ | α ≤ u x}

structure FnFuzzy (u : ℝ → ℝ) : Prop where
  mem_Icc : ∀ x : ℝ, 0 ≤ u x ∧ u x ≤ 1
  normal : ∃ x0 : ℝ, u x0 = 1
  convex : ∀ x y lam : ℝ, 0 ≤ lam → lam ≤ 1 →
    min (u x) (u y) ≤ u (lam * x + (1 - lam) * y)
  usc : fnUSC u
  compact_support : IsCompact (fnLevelZero u)

noncomputable def fnZeroLeft (u : ℝ → ℝ) : ℝ :=
  sInf (fnLevelZero u)

noncomputable def fnZeroRight (u : ℝ → ℝ) : ℝ :=
  sSup (fnLevelZero u)

noncomputable def fnLevelLeft (u : ℝ → ℝ) (α : ℝ) : ℝ :=
  sInf (fnLevelSet u α)

noncomputable def fnLevelRight (u : ℝ → ℝ) (α : ℝ) : ℝ :=
  sSup (fnLevelSet u α)

noncomputable def fnOneLeft (u : ℝ → ℝ) : ℝ :=
  fnLevelLeft u 1

noncomputable def fnOneRight (u : ℝ → ℝ) : ℝ :=
  fnLevelRight u 1

noncomputable def fnLeftAt (u : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ c then u x else 1

noncomputable def fnRightAt (u : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  if c ≤ x then u x else 1

noncomputable def fnLeft (u : ℝ → ℝ) : ℝ → ℝ :=
  fnLeftAt u (fnOneLeft u)

noncomputable def fnRight (u : ℝ → ℝ) : ℝ → ℝ :=
  fnRightAt u (fnOneLeft u)

noncomputable def fnLeftPiecewise (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < fnZeroLeft u then 0
  else if x ≤ fnOneLeft u then u x
  else 1

noncomputable def fnRightPiecewise (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < fnOneLeft u then 1
  else if x ≤ fnZeroRight u then u x
  else 0

structure FnLRPair (f g : ℝ → ℝ) : Prop where
  mem_Icc_f : ∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1
  mem_Icc_g : ∀ x : ℝ, 0 ≤ g x ∧ g x ≤ 1
  usc_f : fnUSC f
  usc_g : fnUSC g
  mono_f : Monotone f
  anti_g : Antitone g
  exists_zeros : ∃ x0 x1 : ℝ, f x0 = 0 ∧ g x1 = 0
  max_eq_one : ∀ x : ℝ, max (f x) (g x) = 1

-- Proposition 2.3：模糊数由其左右部分表示，且左右部分由分段式给出；
-- 反之满足左右部分条件的函数对唯一确定一个模糊数
def claim_1 : Prop :=
  (∀ u : ℝ → ℝ, FnFuzzy u →
    FnLRPair (fnLeft u) (fnRight u) ∧
    (∀ x : ℝ, min (fnLeft u x) (fnRight u x) = u x) ∧
    fnLeftPiecewise u = fnLeft u ∧
    fnRightPiecewise u = fnRight u) ∧
  (∀ f g : ℝ → ℝ, FnLRPair f g →
    (∃! u : ℝ → ℝ, FnFuzzy u ∧ ∀ x : ℝ, u x = min (f x) (g x)) ∧
    (∀ u : ℝ → ℝ, FnFuzzy u → (∀ x : ℝ, u x = min (f x) (g x)) →
      fnLeft u = f ∧ fnRight u = g ∧
      fnLeftPiecewise u = f ∧ fnRightPiecewise u = g))

end Audit.A5510s1

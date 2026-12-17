import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4028s1

-- A4028.claim_1：照原文 Lemma（Marshall-Olkin-Arnold）盲写第二版
-- (1) star-shaped: φ(ν x) ≤ ν φ(x), ∀ ν∈[0,1], x≥0
-- (2) super-additive: x,y≥0 → φ(x+y) ≥ φ(x)+φ(y)（定义域 [0,∞) 对加法封闭）
-- (3) star-shaped → super-additive
-- (4) φ(0)≤0 且 convex → star-shaped

def ssStarShaped (φ : ℝ → ℝ) : Prop :=
  ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 → ∀ x : ℝ, 0 ≤ x → φ (ν * x) ≤ ν * φ x

def ssSuperAdditive (φ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → φ (x + y) ≥ φ x + φ y

def ssConvex (φ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 →
    φ (ν * x + (1 - ν) * y) ≤ ν * φ x + (1 - ν) * φ y

def claim_1 : Prop :=
  (∀ φ : ℝ → ℝ, ssStarShaped φ → ssSuperAdditive φ) ∧
  (∀ φ : ℝ → ℝ, φ 0 ≤ 0 → ssConvex φ → ssStarShaped φ)

end Audit.A4028s1

import Mathlib.Basic.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5509s52

-- Upper semicontinuity on the whole line, in open-interval form.
def upperBranch (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
  ∀ x a, f x < a → ∃ d : ℝ, 0 < d ∧ ∀ y, x - d < y → y < x + d → f y < a

-- The branch-pair characterization of bounded fuzzy numbers.
structure FuzzyPair (M : ℝ) where
  l : ℝ → ℝ
  r : ℝ → ℝ
  lc : upperBranch l
  rc : upperBranch r
  inc : ∀ x y, x ≤ y → l x ≤ l y
  dec : ∀ x y, x ≤ y → r y ≤ r x
  outsideL : (∀ x, x < -M → l x = 0) ∧ (∀ x, M ≤ x → l x = 1)
  outsideR : (∀ x, x ≤ -M → r x = 1) ∧ (∀ x, M < x → r x = 0)
  cover : ∀ x, l x = 1 ∨ r x = 1

variable {M : ℝ}

def below (u v : FuzzyPair M) : Prop :=
  ∀ x, v.l x ≤ u.l x ∧ u.r x ≤ v.r x

def joinOf (A : FuzzyPair M → Prop) (u : FuzzyPair M) : Prop :=
  (∀ w, A w → below w u) ∧
  ∀ v, (∀ w, A w → below w v) → below u v

def wayBelow (w u : FuzzyPair M) : Prop :=
  ∀ A : FuzzyPair M → Prop, (∃ a, A a) →
    (∀ a b, A a → A b → ∃ c, A c ∧ below a c ∧ below b c) →
    ∀ z, joinOf A z → below u z → ∃ a, A a ∧ below w a

noncomputable def leftEnd (M x : ℝ) : ℝ := if x < -M then 0 else 1

noncomputable def rightStep (M p t x : ℝ) : ℝ :=
  if x ≤ -M then 1 else if x ≤ t then p else 0

-- The displayed endpoint definition does not impose continuity at t.
def endpointD (u w : FuzzyPair M) : Prop :=
  w.l = leftEnd M ∧ ∃ p t : ℝ, -M ≤ t ∧ t ≤ M ∧
    0 < p ∧ p < u.r t ∧ w.r = rightStep M p t

-- Since u.r (-M) = 1 and the support lies in [-M,M], u.l (-M) = 1
-- is exactly the assertion that the left endpoint of the 1-cut is -M.
def claim_1 : Prop :=
  ∀ M : ℝ, 0 < M → ∀ u : FuzzyPair M, u.l (-M) = 1 →
    u.l = leftEnd M ∧
    (∀ w, endpointD u w → w.l = leftEnd M ∧ wayBelow w u) ∧
    joinOf (endpointD u) u

end Audit.A5509s52

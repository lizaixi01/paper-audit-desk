import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5509s71

def grade (a : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1

-- Joint continuity relative to the unit square, in the sup metric.
def normAndResidual (T R : ℝ → ℝ → ℝ) : Prop :=
  (∀ a, grade a → T a 1 = a) ∧
  (∀ a b, grade a → grade b → grade (T a b) ∧ T a b = T b a ∧ grade (R a b)) ∧
  (∀ a b c, grade a → grade b → grade c →
    T (T a b) c = T a (T b c) ∧ (b ≤ c → T a b ≤ T a c) ∧
    (T a c ≤ b ↔ c ≤ R a b)) ∧
  (∀ a b, grade a → grade b → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y, grade x → grade y → |x-a| < δ → |y-b| < δ → |T x y - T a b| < ε)

def upperSC (f : ℝ → ℝ) : Prop :=
  ∀ x a, f x < a → ∃ δ : ℝ, 0 < δ ∧ ∀ y, |y-x| < δ → f y < a

-- Branch characterization from the opening of Section 3. Each pair
-- has its own support bounds, with no uniform bound across pairs.
def fuzzyPair (u : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  (∀ x, grade (u.1 x) ∧ grade (u.2 x) ∧ max (u.1 x) (u.2 x) = 1) ∧
  Monotone u.1 ∧ Antitone u.2 ∧ upperSC u.1 ∧ upperSC u.2 ∧
  (∃ x, u.1 x = 0) ∧ (∃ y, u.2 y = 0)

noncomputable def fuzzyOrder (R : ℝ → ℝ → ℝ) (u v : (ℝ → ℝ) × (ℝ → ℝ)) : ℝ :=
  sInf (Set.range fun x => min (R (v.1 x) (u.1 x)) (R (u.2 x) (v.2 x)))

-- Nontrivial means 0 < r < 1, as in the Gödel example.
def claim_1 : Prop :=
  ∀ T R, normAndResidual T R → ∀ r : ℝ, 0 < r → r < 1 →
  ∀ u, fuzzyPair u →
    (¬ ∃ w, fuzzyPair w ∧ ∀ v, fuzzyPair v →
      fuzzyOrder R w v = R r (fuzzyOrder R u v)) ∧
    (¬ ∃ w, fuzzyPair w ∧ ∀ v, fuzzyPair v →
      fuzzyOrder R v w = R r (fuzzyOrder R v u))

end Audit.A5509s71

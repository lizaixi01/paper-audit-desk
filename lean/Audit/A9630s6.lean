import Mathlib.Basic.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9630s6

abbrev Bits (n : ℕ) := Fin n → Bool

-- The two inputs precede the two outputs in this conditional probability table.
abbrev BoxLaw := Bool → Bool → Bool → Bool → ℝ

-- [REPAIR] Conservative extension: require only stochastic rows. This covers the
-- uniform local marginals of an NLB and even arbitrary output biases.
def Stochastic (K : BoxLaw) : Prop :=
  ∀ u v, (∀ a b, 0 ≤ K u v a b) ∧
    K u v false false + K u v false true + K u v true false + K u v true true = 1

noncomputable def wins (K : BoxLaw) (u v : Bool) : ℝ :=
  K u v false (u && v) + K u v true (!(u && v))

-- [REPAIR] Conservative extension: use the uniform CHSH score. A guarantee
-- for each input pair also implies this bound on the four-pair average.
noncomputable def score (K : BoxLaw) : ℝ :=
  (wins K false false + wins K false true + wins K true false + wins K true true) / 4

-- Each strategy receives its own input, the public seed, and its own history.
-- Only the final decoder receives a message, a single Boolean from Bob.
structure Protocol (m n : ℕ) where
  aliceQuery : Bits m → List Bool → List Bool → Bool
  bobQuery : Bits n → List Bool → List Bool → Bool
  sendBit : Bits n → List Bool → List Bool → Bool
  decode : Bits m → List Bool → List Bool → Bool → Bool

-- [REPAIR] Resource convention: one fresh copy per round as in the two-box
-- probability calculation and independent repetitions in the amplification proof.
noncomputable def runBoxes {m n : ℕ} (K : BoxLaw) (P : Protocol m n)
    (x : Bits m) (y : Bits n) (target : Bool) (seed : List Bool) :
    ℕ → List Bool → List Bool → ℝ
  | 0, as, bs =>
      if P.decode x seed as (P.sendBit y seed bs) = target then 1 else 0
  | t + 1, as, bs =>
      let w := K (P.aliceQuery x seed as) (P.bobQuery y seed bs)
      let go := fun a b => runBoxes K P x y target seed t (a :: as) (b :: bs)
      w false false * go false false + w false true * go false true +
        w true false * go true false + w true true * go true true

noncomputable def publicCoins (payoff : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, seed => payoff seed
  | r + 1, seed =>
      (publicCoins payoff r (false :: seed) + publicCoins payoff r (true :: seed)) / 2

-- [REPAIR] Stronger witness: finite public fair coins and a fixed finite box
-- count suffice, as in the construction. Private bits can use disjoint seed bits.
-- [REPAIR] One lower bound works for every size and function, as obtained
-- by fixing the amplification target independently of them. The nonnegative
-- root of r*r = 6 expresses the exact radical, without decimal rounding.
def claim_1 : Prop :=
  ∀ K : BoxLaw, Stochastic K →
    (∃ r : ℝ, 0 ≤ r ∧ r * r = 6 ∧ (3 + r) / 6 < score K) →
    ∃ p : ℝ, 1 / 2 < p ∧ p ≤ 1 ∧
      ∀ (m n : ℕ) (f : Bits m → Bits n → Bool),
        ∃ (coins rounds : ℕ) (P : Protocol m n), ∀ (x : Bits m) (y : Bits n),
          p ≤ publicCoins (fun seed => runBoxes K P x y (f x y) seed rounds [] []) coins []

end Audit.A9630s6

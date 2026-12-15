import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2812s9

noncomputable def denum (k : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Set.ncard {x : Fin k → ℕ | ∑ i : Fin k, x i * a (i.val + 1) = n}

noncomputable def SpSet (k : ℕ) (a : ℕ → ℕ) (p : ℕ) : Set ℕ :=
  {n : ℕ | p < denum k a n}

noncomputable def aperyElt (k : ℕ) (a : ℕ → ℕ) (p i : ℕ) : ℕ :=
  sInf {m : ℕ | m % a 1 = i ∧ p < denum k a m ∧
    ∀ t : ℕ, t + a 1 = m → denum k a t ≤ p}

noncomputable def sPower (k : ℕ) (a : ℕ → ℕ) (p μ : ℕ) : ℝ :=
  ∑' n : ℕ, if denum k a n ≤ p then (n : ℝ) ^ μ else 0

def claim_1 : Prop :=
  ∀ (k p : ℕ) (a : ℕ → ℕ),
    2 ≤ k →
    (∀ i ∈ Finset.Icc 1 k, 0 < a i) →
    Finset.gcd (Finset.Icc 1 k) a = 1 →
    (∀ i ∈ Finset.Icc 1 k, a 1 ≤ a i) →
    sPower k a p 6 =
      (1 / (7 * (a 1 : ℝ))) *
        ∑ i ∈ Finset.Icc 1 (a 1 - 1), (aperyElt k a p i : ℝ) ^ 7
      - (1 / 2) *
        ∑ i ∈ Finset.Icc 1 (a 1 - 1), (aperyElt k a p i : ℝ) ^ 6
      + ((a 1 : ℝ) / 2) *
        ∑ i ∈ Finset.Icc 1 (a 1 - 1), (aperyElt k a p i : ℝ) ^ 5
      - ((a 1 : ℝ) ^ 3 / 6) *
        ∑ i ∈ Finset.Icc 1 (a 1 - 1), (aperyElt k a p i : ℝ) ^ 3
      + ((a 1 : ℝ) ^ 5 / 42) *
        ∑ i ∈ Finset.Icc 1 (a 1 - 1), (aperyElt k a p i : ℝ)

end Audit.A2812s9

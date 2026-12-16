import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s2

open Finset

/-- The multiplicative function `g_j` attached to the interval `[P_j, Q_j]`:
`g_j(p^k) = 1` if `p` lies in `[P_j, Q_j]` and `0` otherwise. -/
noncomputable def gj (P Q : ℕ → ℝ) (j : ℕ) (n : ℕ) : ℂ :=
  @ite _ (∃ p, Nat.Prime p ∧ p ∣ n ∧ P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j)
    (Classical.dec _) 1 0

/-- The inclusion–exclusion factor `g_𝒥` built from the `g_j`. -/
noncomputable def gJ (P Q : ℕ → ℝ) (calJ : Finset ℕ) (n : ℕ) : ℂ :=
  ∏ j ∈ calJ, gj P Q j n

/-- The factor `n^{-it}` occurring in the Dirichlet series. -/
noncomputable def cpowit (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * t) * Complex.log (n : ℝ))

/-- The square of the Granville–Soundararajan distance
`𝔻(f, n ↦ n^{it}; X)^2 = ∑_{p ≤ X} (1 - Re(f(p) p^{-it}))/p` over primes. -/
noncomputable def D2 (f : ℕ → ℂ) (X : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
    (1 - (f p * cpowit p t).re) / (p : ℝ)

/-- The standing hypotheses on the intervals `[P_j, Q_j]` in the appendix setup. -/
def IntervalSetup (P Q : ℕ → ℝ) (X0 : ℝ) (η : ℝ) : Prop :=
  1 < X0 ∧ Q 1 ≤ Real.exp (Real.sqrt (Real.log X0))
  ∧ ∀ j : ℕ, 2 ≤ j →
      Real.log (Real.log (Q j)) / (Real.log (P (j - 1)) - 1) ≤ η / (4 * (j : ℝ) ^ 2)
  ∧ ∀ j : ℕ, 2 ≤ j →
      (η / (j : ℝ) ^ 2) * Real.log (P j)
        ≥ 8 * Real.log (Q (j - 1)) + 16 * Real.log (j : ℝ)

/-- `J` is the largest index with `Q_J ≤ exp(sqrt(log X_0))`. -/
def IsLargestJ (Q : ℕ → ℝ) (X0 : ℝ) (J : ℕ) : Prop :=
  Q J ≤ Real.exp (Real.sqrt (Real.log X0))
  ∧ Real.exp (Real.sqrt (Real.log X0)) < Q (J + 1)

/-- `f` is a `1`-bounded multiplicative function. -/
def OneBoundedMultiplicative (f : ℕ → ℂ) : Prop :=
  (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n)
  ∧ ∀ n : ℕ, ‖f n‖ ≤ 1

/-- `t1` attains the minimum defining `M(f; X)`. -/
def AttainsMin (f : ℕ → ℂ) (X : ℕ) (t1 : ℝ) : Prop :=
  |t1| ≤ (X : ℝ) ∧ ∀ s : ℝ, |s| ≤ (X : ℝ) → D2 f X t1 ≤ D2 f X s

def claim_1 : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ η : ℝ, 0 < η ∧ η < 1 / 6 →
  ∀ X : ℕ, 10 ≤ X →
  ∀ X0 : ℝ, Real.sqrt (X : ℝ) ≤ X0 ∧ X0 ≤ (X : ℝ) →
  ∀ P Q : ℕ → ℝ, IntervalSetup P Q X0 η →
  ∀ J : ℕ, IsLargestJ Q X0 J →
  ∀ f : ℕ → ℂ, OneBoundedMultiplicative f →
  ∀ T : ℝ, 1 ≤ T →
  ∀ t1 : ℝ, AttainsMin f X t1 →
  ∀ t : ℝ,
    -- `t ∈ 𝒯₀`, i.e. `|t| ≤ T` and `|t - t₁| ≤ (log X)^{1/16}`
    -- in the case `M(f;X) < (1/8) log log X` (otherwise `𝒯₀` is empty)
    D2 f X t1 < (1 / 8) * Real.log (Real.log (X : ℝ)) →
    |t| ≤ T →
    |t - t1| ≤ (Real.log (X : ℝ)) ^ (1 / 16 : ℝ) →
    ∀ calI : Finset ℕ, calI ⊆ Finset.Icc 1 J →
    ∀ calJ : Finset ℕ, calJ ⊆ Finset.Icc 1 J →
      ‖∑ n ∈ Finset.Icc 1 X, gJ P Q calJ n * f n * cpowit n t
          - ((X : ℂ) ^ (Complex.I * (t - t1)) / (1 + Complex.I * (t - t1)))
              * ∑ n ∈ Finset.Icc 1 X, gJ P Q calJ n * f n * cpowit n t1‖
        ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ (1 / 10 : ℝ)

end Audit.A3408s2

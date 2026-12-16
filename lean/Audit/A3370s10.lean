import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s10

noncomputable def bernoulliWeight (N : ℕ) (τ : ℝ) (Ω : Finset (Fin N)) : ℝ :=
  τ ^ Ω.card * (1 - τ) ^ (N - Ω.card)

noncomputable def bernoulliProbability (N : ℕ) (τ : ℝ)
    (E : Finset (Fin N) → Prop) : ℝ := by
  classical
  exact ∑ Ω ∈ Finset.univ.powerset, if E Ω then bernoulliWeight N τ Ω else 0

noncomputable def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

noncomputable def gammaOf (τ : ℝ) : ℝ :=
  Real.sqrt (2 * goldenRatio ^ 2 / (1 - τ))

noncomputable def cTau (τ : ℝ) : ℝ :=
  Real.exp 1 * Real.log ((1 - τ) / τ)

noncomputable def aMoment (n : ℕ) (N : ℕ) (τ : ℝ) (T : Finset (Fin N)) : ℝ :=
  (2 * (n : ℝ) - 1) ^ (2 * n) * cTau τ ^ (-(2 * (n : ℤ) - 1)) *
    (N : ℝ) * (T.card : ℝ) ^ (2 * n)

noncomputable def nSmall (n : ℕ) (N : ℕ) (τ : ℝ) (T : Finset (Fin N)) : Prop :=
  aMoment n N τ T ≤
    2 ^ (n + 1) * Real.exp (-(n : ℝ)) * (n : ℝ) ^ n *
      (τ / (1 - τ)) ^ n * (N : ℝ) ^ n * (T.card : ℝ) ^ n

noncomputable def H0 (N : ℕ) (T : Finset (Fin N))
    (Ω : Finset (Fin N)) : Matrix ↥T ↥T ℂ :=
  Matrix.of fun t t' =>
    if t = t' then 0 else
      ∑ k ∈ Ω, Complex.exp (Complex.I *
        (2 * Real.pi * (k : ℝ) / (N : ℝ)) * (((t : ℕ) : ℤ) - ((t' : ℕ) : ℤ)))

noncomputable def frobeniusNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, Complex.normSq (A i j))

noncomputable def goodE (N : ℕ) (τ : ℝ) (T : Finset (Fin N))
    (n : ℕ) (αM α : ℝ) : Prop :=
  αM ≤ α ∧
    (T.card : ℝ) ≤ (αM ^ 2 / gammaOf τ ^ 2) * ((τ * N) / (n : ℝ)) ∧
    (αM ^ 2 / gammaOf τ ^ 2) * ((τ * N) / (n : ℝ)) < (T.card : ℝ) + 1

def claim_1 : Prop :=
  ∀ (N : ℕ) (τ : ℝ) (T : Finset (Fin N)) (n : ℕ) (αM α : ℝ),
    0 < N → 0 < τ → τ < 1 → 0 < αM → αM < 1 → 0 < α → α < 1 →
    0 < n → 4 ≤ n → τ ≤ 0.44 → goodE N τ T n αM α →
    nSmall n N τ T ∧
      bernoulliProbability N τ (fun Ω =>
        frobeniusNorm (H0 N T Ω ^ n) ≥
          α ^ n * (τ * (N : ℝ)) ^ n) ≤
        2 * (α / gammaOf τ) ^ 2 * Real.exp (-(n : ℝ)) * (τ * (N : ℝ))

end Audit.A3370s10

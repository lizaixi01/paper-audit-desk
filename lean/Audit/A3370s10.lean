import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s10

noncomputable def claim_1 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (τ α : ℝ) (T : Finset (Fin N)),
    0 < τ → τ < 1 → τ ≤ 44 / 100 →
    0 < α → α < 1 →
    (∃ (n : ℕ) (αM : ℝ), 4 ≤ n ∧ αM ≤ α ∧
      (T.card : ℝ) ≤ (αM ^ 2 / (2 * ((1 + Real.sqrt 5) / 2) ^ 2 / (1 - τ))) * (τ * N) / n ∧
      (αM ^ 2 / (2 * ((1 + Real.sqrt 5) / 2) ^ 2 / (1 - τ))) * (τ * N) / n < (T.card : ℝ) + 1) →
    ∀ (n : ℕ), 4 ≤ n →
      ((2 * n - 1 : ℝ) ^ (2 * n) * (Real.exp 1 * Real.log ((1 - τ) / τ)) ^ (-(2 * n - 1 : ℤ)) * N * (T.card : ℝ) ^ (2 * n) ≤
        2 ^ (n + 1) * Real.exp (-(n : ℝ)) * (n : ℝ) ^ n * (τ / (1 - τ)) ^ n * (N : ℝ) ^ n * (T.card : ℝ) ^ n) ∧
      (∀ (p : (Fin N → Bool) → ℝ),
        (∀ s, 0 ≤ p s) →
        (∑ s : Fin N → Bool, p s) = 1 →
        (∀ s, p s = ∏ k : Fin N, if s k then τ else 1 - τ) →
        ∑ s : Fin N → Bool,
          (if (let Ω : Finset (Fin N) := Finset.univ.filter (fun k => s k = true)
               let H0 : Matrix (↑T : Type _) (↑T : Type _) ℂ := fun t t' =>
                 if t.val = t'.val then 0
                 else ∑ ω ∈ Ω, Complex.exp (Complex.I * ((ω.val : ℂ) * ((t.val : ℂ) - (t'.val : ℂ))))
               Real.sqrt (∑ i : (↑T : Type _), ∑ j : (↑T : Type _), Complex.normSq ((H0 ^ n) i j)) ≥
                 α ^ n * (τ * N) ^ n)
            then p s else 0)
          ≤ 2 * (α / Real.sqrt (2 * ((1 + Real.sqrt 5) / 2) ^ 2 / (1 - τ))) ^ 2 * Real.exp (-(n : ℝ)) * (τ * N))

end Audit.A3370s10

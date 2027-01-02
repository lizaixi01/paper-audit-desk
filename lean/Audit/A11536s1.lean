import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11536s1

set_option maxHeartbeats 800000 in

noncomputable def ct (τ : ℝ) : ℝ := Real.exp 1 * Real.log ((1 - τ) / τ)

noncomputable def h0 (N : ℕ) (T : Finset (Fin N)) (ω : Fin N → Bool) :
    Matrix T T ℂ :=
  fun t t' =>
    if t.1 = t'.1 then 0
    else
      -∑ k : Fin N,
        if ω k then
          Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) *
            ((t.1 : ℝ) - (t'.1 : ℝ)) / (N : ℝ)))
        else 0

noncomputable def sampleWeight (N : ℕ) (τ : ℝ) (ω : Fin N → Bool) : ℝ :=
  ∏ k : Fin N, if ω k then τ else 1 - τ

noncomputable def moment (N n : ℕ) (τ : ℝ) (T : Finset (Fin N)) : ℝ :=
  ∑ ω : Fin N → Bool, sampleWeight N τ ω * (((h0 N T ω) ^ (2 * n)).trace).re

def claim_1 : Prop :=
  ∀ (N n : ℕ) (τ : ℝ) (T : Finset (Fin N)),
    0 < N → 0 < n → 0 < τ → τ < 1 →
    let c := ct τ
    let a := ((2 * n - 1 : ℕ) : ℝ) ^ (2 * n) * c ^ (-(2 * n - 1 : ℤ)) *
      (N : ℝ) * (T.card : ℝ) ^ (2 * n)
    let b := (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) * (2 : ℝ) ^ n) *
      (τ / (1 - τ)) ^ n * (N : ℝ) ^ n * (T.card : ℝ) ^ (n + 1)
    moment N n τ T ≤
      (n : ℝ) * (((1 + Real.sqrt 5) / 2) ^ (2 * n)) * max a b

end Audit.A11536s1

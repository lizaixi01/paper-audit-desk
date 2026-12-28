import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s17

noncomputable def paperSampleProbability (n m : ℕ) : ℝ :=
  (m : ℝ) / ((n : ℝ) ^ 2)

noncomputable def paperEntryMaxNorm (n : ℕ) (E : Fin n → Fin n → ℝ) : ℝ :=
  ⨆ i : Fin n, ⨆ j : Fin n, abs (E i j)

noncomputable def paperBernoulliWeight (n : ℕ) (p : ℝ)
    (δ : Fin n → Fin n → Bool) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, (if δ i j then p else 1 - p)

noncomputable def paperRowSum (n : ℕ) (E : Fin n → Fin n → ℝ)
    (δ : Fin n → Fin n → Bool) (a : Fin n) : ℝ :=
  ∑ b : Fin n, (if δ a b then (1 : ℝ) else 0) * (E a b) ^ 2

noncomputable def paperRowMax (n : ℕ) (E : Fin n → Fin n → ℝ)
    (δ : Fin n → Fin n → Bool) : ℝ :=
  ⨆ a : Fin n, paperRowSum n E δ a

noncomputable def paperBernoulliExpectation (n : ℕ) (p : ℝ)
    (f : (Fin n → Fin n → Bool) → ℝ) : ℝ :=
  ∑ δ : Fin n → Fin n → Bool, paperBernoulliWeight n p δ * f δ

def claim_1 : Prop :=
  ∀ (n m q : ℕ) (E : Fin n → Fin n → ℝ),
    0 < n →
    m ≤ n ^ 2 →
    1 ≤ q →
    (q : ℝ) ≤ (n : ℝ) * paperSampleProbability n m →
    2 * Real.log (n : ℝ) ≤ (n : ℝ) * paperSampleProbability n m →
    paperBernoulliExpectation n (paperSampleProbability n m)
      (fun δ => (paperRowMax n E δ) ^ q) ≤
      2 * (2 * (n : ℝ) * paperSampleProbability n m *
        (paperEntryMaxNorm n E) ^ 2) ^ q

end Audit.A10219s17

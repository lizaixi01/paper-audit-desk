import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3832s2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (N T n k : ℕ) (τ : ℝ),
    1 ≤ T → T ≤ N → 2 ≤ n → 1 ≤ k → k ≤ n - 1 → 0 < τ → τ < 1 / 2 →
    let u : ℝ := τ / (1 - τ)
    let G : ℕ → ℝ := fun m =>
      if Real.log u ≤ 1 - (m : ℝ) then u
      else Real.exp (((m : ℝ) - 1) * (Real.log ((m : ℝ) - 1) - Real.log (Real.log (1 / u)) - 1))
    let f : ℕ → ℝ := fun j =>
      (N : ℝ) ^ j * (T : ℝ) ^ (2 * n - j) *
        (Finset.range j).prod (fun i => ((2 * n - 1 - 2 * i : ℕ) : ℝ)) *
        (G 2) ^ ((j : ℤ) - 1) * G (2 * n - 2 * j + 2)
    f (k + 1) - f k ≥ f k - f (k - 1)

end Audit.A3832s2

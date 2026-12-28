import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s19

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (a b : Fin n → ℝ),
    (∀ i : Fin n, 0 < a i) →
    (∀ j : Fin n, 0 < b j) →
    ∀ (τ ε : ℝ), 0 < τ → 0 < ε →
      let α : ℝ := (Finset.univ : Finset (Fin n)).sum (fun i : Fin n => a i)
      let β : ℝ := (Finset.univ : Finset (Fin n)).sum (fun j : Fin n => b j)
      let S : ℝ := ((1 : ℝ) / 2) * (α + β) + ((1 : ℝ) / 2) + (1 : ℝ) / (4 * Real.log (n : ℝ))
      let T : ℝ := (((α + β) / 2) * (Real.log ((α + β) / 2) + 2 * Real.log (n : ℝ) - 1)) + Real.log (n : ℝ) + ((5 : ℝ) / 2)
      let U : ℝ := max (S + T) (max (2 * ε) (max ((4 * ε * Real.log (n : ℝ)) / τ) ((4 * ε * (α + β) * Real.log (n : ℝ)) / τ)))
      let η : ℝ := ε / U
      η ≤ ((1 : ℝ) / 2) ∧
        η / τ ≤ (1 : ℝ) / (4 * Real.log (n : ℝ) * (max (1 : ℝ) (α + β)))

end Audit.A2710s19

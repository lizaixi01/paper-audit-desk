import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s20

open Finset
open scoped Classical

def occurrences {a N : ℕ} (word : Fin N → Fin a) (j : Fin a) : ℕ :=
  ∑ i, if word i = j then 1 else 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ d out m n : ℕ, 0 < d → 0 < out → 0 < m → 0 < n →
    ∀ (P : Fin d → Fin out → ℝ) (ρ : Fin d → ℝ)
      (x : Fin (m * n) → Fin d) (j : Fin out) (δ₁ δ : ℝ),
      (∀ i, (∀ a, 0 ≤ P i a) ∧ (∑ a, P i a) = 1) →
      ((∀ a, 0 ≤ ρ a) ∧ (∑ a, ρ a) = 1) →
      0 < δ₁ → 0 < δ →
      (∀ a, if ρ a = 0 then occurrences x a = 0
        else |(occurrences x a : ℝ) - ρ a * (m * n : ℕ)| < δ₁ * (m * n : ℕ)) →
      let μ := ∑ i, P (x i) j
      let central := (univ : Finset (Fin (m * n) → Fin out)).filter
        (fun y => |(occurrences y j : ℝ) - μ| < δ * (m * n : ℕ))
      (∑ y ∈ central, ∏ i, P (x i) (y i)) < 2 * Real.exp (-2 * δ ^ 2 * (m * n : ℕ))

end Audit.A3828s20

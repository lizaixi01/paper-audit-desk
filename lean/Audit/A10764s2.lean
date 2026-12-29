import Mathlib.Data.Finsupp.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10764s2

def greedyDegrees (ρ : ℕ →₀ ℚ) : Set ℕ :=
  {i | 0 < i ∧ ρ i ≠ 0}

def greedyMasses (ρ : ℕ →₀ ℚ) : Prop :=
  ∀ i : ℕ, 0 ≤ ρ i

-- The two subtractions are separate even if the extreme degrees coincide.
def greedyCall (ρ σ : ℕ →₀ ℚ) : Prop :=
  ∃ d D : ℕ, IsLeast (greedyDegrees ρ) d ∧ IsGreatest (greedyDegrees ρ) D ∧
    (((d : ℚ) * ρ d ≤ (D : ℚ) * ρ D ∧
        σ = ρ - Finsupp.single d (ρ d) -
          Finsupp.single D ((d : ℚ) / (D : ℚ) * ρ d)) ∨
     ((D : ℚ) * ρ D ≤ (d : ℚ) * ρ d ∧
        σ = ρ - Finsupp.single d ((D : ℚ) / (d : ℚ) * ρ D) -
          Finsupp.single D (ρ D)))

def claim_1 : Prop :=
  ∀ activity : ℝ, 0 < activity → ∀ ρ : ℕ →₀ ℚ, greedyMasses ρ →
    (∀ σ : ℕ →₀ ℚ, greedyCall ρ σ → σ.support ⊂ ρ.support) ∧
    ∃ (n : ℕ) (s : ℕ → (ℕ →₀ ℚ)), s 0 = ρ ∧
      (∀ k : ℕ, k < n → greedyCall (s k) (s (k + 1)) ∧ greedyMasses (s (k + 1))) ∧
      greedyDegrees (s n) = ∅

end Audit.A10764s2

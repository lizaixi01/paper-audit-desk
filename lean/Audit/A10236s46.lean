import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s46

noncomputable def sisSize (n : ℕ) (gamma : ℝ) : ℕ :=
  Nat.floor (gamma * (n : ℝ))

def exponentialGrowth (p : ℕ → ℕ) (xi : ℝ) : Prop :=
  0 < xi ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (p n : ℝ) ≤ C * (n : ℝ) ^ xi

noncomputable def claim_1 : Prop :=
  ∀ (p : ℕ → ℕ),
    (∀ n : ℕ, 0 < p n) →
    (∃ xi : ℝ, exponentialGrowth p xi) →
    ∀ (n : ℕ) (gamma : ℝ),
      0 < gamma →
      gamma < 1 →
      0 < sisSize n gamma →
      sisSize n gamma < n →
      Real.log (sisSize n gamma : ℝ) < Real.log (n : ℝ)

end Audit.A10236s46

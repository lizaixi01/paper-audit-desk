import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s4

open scoped BigOperators

noncomputable def apbc {F : Type} [Field F] (A B C : Finset F) : ℕ :=
  Set.ncard {x : F | ∃ a∈A, ∃ b∈B, ∃ c∈C, x=a+b*c}
noncomputable def abpc {F : Type} [Field F] (A B C : Finset F) : ℕ :=
  Set.ncard {x : F | ∃ a∈A, ∃ b∈B, ∃ c∈C, x=a*(b+c)}
def claim_1 : Prop := ∀ C₀ : ℝ, 0<C₀ → ∃ c : ℝ, 0<c ∧ ∀ (K : Type) [Field K] (A B C : Finset K),
  A ≠ {0} → B ≠ {0} → C ≠ {0} →
  (ringChar K ≠ 0 → (A.card:ℝ)*(B.card:ℝ)*(C.card:ℝ) ≤ C₀*(ringChar K:ℝ)^2) →
  c*((A.card:ℝ)*(B.card:ℝ)*(C.card:ℝ))^((1:ℝ)/2) ≤ (apbc A B C:ℝ) ∧
  c*((A.card:ℝ)*(B.card:ℝ)*(C.card:ℝ))^((1:ℝ)/2) ≤ (abpc A B C:ℝ)

end Audit.A3254s4

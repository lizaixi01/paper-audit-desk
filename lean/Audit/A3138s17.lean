import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s17

open Classical in
def claim_1 : Prop :=
  let w : ℕ → ℝ := fun N' => (1 / 10 : ℝ) * Real.log (Real.log (Real.log (N' : ℝ)))
  let W : ℕ → ℝ := fun N' => ∏ p ∈ Nat.primesBelow (Nat.ceil (w N')), (p : ℝ)
  ∀ M : ℝ, 0 < M →
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ N' : ℕ, N₀ ≤ N' →
        ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
          (∏ p ∈ P, (p : ℝ)) ≤ M * (W N') ^ M →
          abs (∑ p ∈ P.filter (fun p : ℕ => w N' ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ)) ≤ ε

end Audit.A3138s17

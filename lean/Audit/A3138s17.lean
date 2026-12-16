import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s17

noncomputable def wOf (Np : ℕ) : ℝ := (1 / 10) * Real.log (Real.log (Real.log (Np : ℝ)))

noncomputable def Wof (Np : ℕ) : ℕ :=
  ∏ p ∈ Finset.filter (fun p => Nat.Prime p ∧ (p : ℝ) < wOf Np) (Finset.range (Nat.ceil (wOf Np) + 1)), p

def claim_1 : Prop :=
  ∀ M : ℝ, 0 < M →
    ∀ ε : ℝ, 0 < ε →
      ∃ N0 : ℕ, ∀ Np : ℕ, N0 ≤ Np →
        ∀ Pr : Finset ℕ, (∀ p ∈ Pr, Nat.Prime p) →
          (∏ p ∈ Pr, (p : ℝ)) ≤ M * ((Wof Np : ℕ) : ℝ) ^ M →
          (∑ p ∈ Pr, if wOf Np ≤ (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0) ≤ ε

end Audit.A3138s17

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s16

noncomputable def paperPrimes (s : Set ℕ) : Prop :=
  ∀ p ∈ s, Nat.Prime p

noncomputable def paperExpPos (x : ℝ) : ℝ :=
  max (Real.exp x - 1) 0

noncomputable def paperPrimeSum (s : Set ℕ) : ℝ := by
  classical
  exact ∑' p : ℕ, if p ∈ s then (1 : ℝ) / p else 0

noncomputable def paperLogSum (s : Set ℕ) (K : ℝ) : ℝ := by
  classical
  exact ∑' p : ℕ, if p ∈ s then (Real.log p) ^ K / p else 0

noncomputable def claim_1 : Prop := by
  classical
  exact
    ∀ (s : Set ℕ) (K : ℝ),
      paperPrimes s →
      1 ≤ K →
      ∃ C : ℝ, 0 < C ∧
        Real.exp (K * paperPrimeSum s) ≤
          1 + C * paperLogSum s K ∧
        paperExpPos (K * paperPrimeSum s) ≤
          C * paperLogSum s K

end Audit.A3138s16

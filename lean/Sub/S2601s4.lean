import Mathlib
import Audit.A2601
import Audit.A2601s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2601s4

theorem solution : Audit.A2601.claim_4 ↔ Audit.A2601s4.claim_1 := by
  have h_set : ∀ B : ℝ,
      Audit.A2601.fSet B =
        {q : ℚ | ∃ a b : ℕ, b ∈ {b : ℕ | 0 < b ∧ (Nat.totient b : ℝ) ≤ B} ∧
          1 ≤ a ∧ a ≤ b ∧ Nat.gcd a b = 1 ∧ q = (a : ℚ) / (b : ℚ)} := by
    intro B
    ext q
    constructor
    · rintro ⟨b, a, hb, ha1, hab, hcop, rfl⟩
      exact ⟨a, b, ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans ha1 hab), hb⟩, ha1, hab, hcop, rfl⟩
    · rintro ⟨a, b, ⟨_, hb⟩, ha1, hab, hcop, rfl⟩
      exact ⟨b, a, hb, ha1, hab, hcop, rfl⟩
  change (∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → (Nat.card (Audit.A2601.fSet B) : ℝ) ≤ B ^ 2) ↔
    (∃ B₀ : ℝ, ∀ B : ℝ, B₀ < B →
      (({q : ℚ | ∃ a b : ℕ, b ∈ {b : ℕ | 0 < b ∧ (Nat.totient b : ℝ) ≤ B} ∧
        1 ≤ a ∧ a ≤ b ∧ Nat.gcd a b = 1 ∧ q = (a : ℚ) / (b : ℚ)}).ncard : ℝ) ≤ B ^ 2)
  constructor
  · rintro ⟨B₀, hB⟩
    refine ⟨B₀, fun B hlt => ?_⟩
    rw [Set.ncard_def, ← h_set B]
    exact hB B (le_of_lt hlt)
  · rintro ⟨B₀, hB⟩
    refine ⟨B₀ + 1, fun B hle => ?_⟩
    have h' := hB B (by linarith)
    rw [Set.ncard_def, ← h_set B] at h'
    exact h'

end Sub.S2601s4

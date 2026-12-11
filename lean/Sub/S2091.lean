import Mathlib
import Audit.A1674

set_option autoImplicit false

namespace Sub.S2091

theorem solution : ¬ Audit.A1674.claim_1 := by
  intro h
  let B : ℕ → ℤ := fun δ => 2 * (δ : ℤ) - 1
  have hB : ∀ δ : ℕ, 1 ≤ δ →
      IsGreatest
        {b : ℤ | ∃ c q : ℕ, (3 - 2) * c + 3 * q ≤ δ ∧ b = 2 * (c : ℤ) + 3 * (q : ℤ) - 1}
        (B δ) := by
    intro δ _
    refine ⟨⟨δ, 0, by omega, by simp [B]⟩, ?_⟩
    rintro b ⟨c, q, hle, rfl⟩
    dsimp [B]
    omega
  have hc := (h 3 (by decide) B hB).1 ⟨by decide, by decide⟩
  have h1 := (hc.2 1 (by decide)).mpr (by decide)
  simp [B] at h1
  norm_num at h1

end Sub.S2091

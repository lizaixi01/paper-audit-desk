import Mathlib
import Audit.A2515
import Audit.A2515s2

set_option autoImplicit false

namespace Sub.S2515s2

theorem solution : Audit.A2515.claim_2 ↔ Audit.A2515s2.claim_1 := by
  have hleft : ¬ Audit.A2515.claim_2 := Audit.A2515.refute_claim_2
  have hright : ¬ Audit.A2515s2.claim_1 := by
    intro h
    have hspec := h 2 (by norm_num) 1 (by norm_num) 0 0
    have h5 := hspec.2.2.2.2
    have hL : iteratedDeriv 0 (Audit.A2515s2.F_fun 2) 0 = -1 := by
      norm_num [Audit.A2515s2.F_fun]
    have hterm : ∀ b : ℕ, b ≠ 0 →
        Audit.A2515s2.FE_number 2 (b + 0) * (0 : ℂ) ^ b / (Nat.factorial b : ℂ) = 0 := by
      intro b hb
      cases b with
      | zero => exact absurd rfl hb
      | succ b' => simp [pow_succ]
    have hR : (∑' l : ℕ, Audit.A2515s2.FE_number 2 (l + 0) * (0 : ℂ) ^ l /
        (Nat.factorial l : ℂ)) = 1 := by
      rw [tsum_eq_single 0 hterm]
      norm_num [Audit.A2515s2.FE_number]
    rw [hL, hR] at h5
    exact absurd h5 (by norm_num)
  exact ⟨fun h => absurd h hleft, fun h => absurd h hright⟩

end Sub.S2515s2

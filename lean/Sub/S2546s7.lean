import Mathlib
import Audit.A2546
import Audit.A2546s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2546s7

theorem solution : Audit.A2546.claim_7 ↔ Audit.A2546s7.claim_1 := by
  unfold Audit.A2546.claim_7 Audit.A2546s7.claim_1
  constructor
  · intro h d gd hleast
    obtain ⟨c, hc⟩ := hleast.1
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hgd : 1 ≤ gd := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (c 0).isLt)
      rw [pow_zero]
      exact_mod_cast hgd
    · exact h d hd gd c hc
  · intro h d hd q f hf
    classical
    have hex : ∃ k : ℕ, Audit.A2546s7.hasUnitDistColoring d k := ⟨q, f, hf⟩
    let gd := Nat.find hex
    have hleast : IsLeast {k : ℕ | Audit.A2546s7.hasUnitDistColoring d k} gd :=
      ⟨Nat.find_spec hex, fun _ hk => Nat.find_min' hex hk⟩
    have hgd_le : gd ≤ q := Nat.find_min' hex ⟨f, hf⟩
    have h_real : (gd : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hgd_le
    exact le_trans (h d gd hleast) h_real

end Sub.S2546s7

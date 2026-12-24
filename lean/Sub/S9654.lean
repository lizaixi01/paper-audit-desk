import Mathlib
import Audit.A8989

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9654

theorem refute_claim_1 : ¬ Audit.A8989.claim_1 := by
  intro h
  set f : ℝ → ℕ → ℝ := fun _ n => if n = 1 then 100 else 1 with hf
  have h1 := h 2 0 f (by simp [hf]) (by simp [hf])
  obtain ⟨q, t, S, d, hcard, -, hsum, -, -⟩ := h1 1 ⊥ (fun _ => false)
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with ht0 | ht0
    · subst ht0
      simp [Audit.A8989.Dh] at hsum
    · exact ht0
  have hS := hcard ⟨0, ht⟩
  have hbound : (S ⟨0, ht⟩).card ≤ 1 := by
    have := Finset.card_le_univ (S ⟨0, ht⟩)
    simpa using this
  have halpha : Audit.A8989.alphaH f 0 2 = 625 := by
    simp [Audit.A8989.alphaH, hf, Finset.prod_range_succ]
    norm_num
  have hS' : (625 : ℝ) ≤ ((S ⟨0, ht⟩).card : ℝ) := by
    simpa [halpha] using hS
  have : (625 : ℝ) ≤ 1 := le_trans hS' (by exact_mod_cast hbound)
  norm_num at this

end Sub.S9654

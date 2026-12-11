import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S1989

instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by norm_num⟩

theorem solution : ¬ Audit.A1633.claim_3 := by
  intro h
  have hspec := h (ZMod 3) 3 1 (by norm_num) (by norm_num) (by norm_num) (by simp)
  obtain ⟨h3, -, -⟩ := hspec
  obtain ⟨-, h0, -, -, -⟩ := h3 (by norm_num)
  have hall : ∀ b : ZMod 3, b = 0 ∨ b = 1 ∨ b = 2 := by decide
  have hL : ∀ x : ZMod 3, (x + 1) ^ (3 ^ 1 - 2) - x ^ (3 ^ 1 - 2) = 1 := by
    intro x
    have he : (3 ^ 1 - 2 : ℕ) = 1 := by norm_num
    rw [he, pow_one, pow_one]
    exact add_sub_cancel_left x 1
  have hdc : ∀ b : ZMod 3,
      Audit.A1633.diffCount (fun x : ZMod 3 => x ^ (3 ^ 1 - 2)) 1 b =
        if b = 1 then 3 else 0 := by
    intro b
    unfold Audit.A1633.diffCount
    by_cases hb : b = 1
    · subst hb
      rw [if_pos rfl, Finset.card_eq_three]
      refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      show ((x + 1) ^ (3 ^ 1 - 2) - x ^ (3 ^ 1 - 2) = 1) ↔ (x = 0 ∨ x = 1 ∨ x = 2)
      rw [hL x]
      rcases hall x with rfl | rfl | rfl
      · decide
      · decide
      · decide
    · rw [if_neg hb, Finset.card_eq_zero]
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      show ¬ ((x + 1) ^ (3 ^ 1 - 2) - x ^ (3 ^ 1 - 2) = b)
      rw [hL x]
      exact fun hh => hb hh.symm
  have hsp : Audit.A1633.diffSpecPowerCount (fun x : ZMod 3 => x ^ (3 ^ 1 - 2)) 0 = 2 := by
    unfold Audit.A1633.diffSpecPowerCount
    rw [Finset.card_eq_two]
    refine ⟨0, 2, by decide, ?_⟩
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [hdc b]
    rcases hall b with rfl | rfl | rfl
    · decide
    · decide
    · decide
  rw [hsp] at h0
  norm_num at h0

end Sub.S1989

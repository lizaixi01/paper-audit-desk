import Mathlib
import Audit.A1636

set_option autoImplicit false

namespace Sub.S2025

theorem solution : Audit.A1636.claim_4 := by
  have hlen : ∀ n : ℕ, 1 ≤ n → Audit.A1636.decLen n = Nat.log 10 n + 1 := by
    intro n hn
    unfold Audit.A1636.decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  have hbound : ∀ n : ℕ, 1 ≤ n →
      10 ^ (Audit.A1636.decLen n - 1) ≤ n ∧ n < 10 ^ (Audit.A1636.decLen n) := by
    intro n hn
    rw [hlen n hn]
    constructor
    · have h := Nat.pow_log_le_self 10 (show n ≠ 0 by omega)
      simpa using h
    · have h := Nat.lt_pow_succ_log_self (show (1 : ℕ) < 10 by norm_num) n
      rw [Nat.succ_eq_add_one] at h
      exact h
  have hdecpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ Audit.A1636.decLen n := by
    intro n hn
    rw [hlen n hn]
    omega
  have hchar : ∀ (x L : ℕ), 1 ≤ x → 1 ≤ L → 10 ^ (L - 1) ≤ x → x < 10 ^ L →
      Audit.A1636.decLen x = L := by
    intro x L hx _hL h1 h2
    obtain ⟨hd1, hd2⟩ := hbound x hx
    apply le_antisymm
    · by_contra h
      push_neg at h
      have hle : (10 : ℕ) ^ L ≤ 10 ^ (Audit.A1636.decLen x - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    · by_contra h
      push_neg at h
      have hle : (10 : ℕ) ^ Audit.A1636.decLen x ≤ 10 ^ (L - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega
  intro m n hm hn
  obtain ⟨hm1, hm2⟩ := hbound m hm
  obtain ⟨hn1, hn2⟩ := hbound n hn
  have ha : 1 ≤ Audit.A1636.decLen m := hdecpos m hm
  have hb : 1 ≤ Audit.A1636.decLen n := hdecpos n hn
  have hmn1 : 1 ≤ m * n := Nat.mul_pos hm hn
  have hprod_low : 10 ^ (Audit.A1636.decLen m + Audit.A1636.decLen n - 2) ≤ m * n := by
    have h := Nat.mul_le_mul hm1 hn1
    rw [← pow_add] at h
    have hexp : (Audit.A1636.decLen m - 1) + (Audit.A1636.decLen n - 1) =
        Audit.A1636.decLen m + Audit.A1636.decLen n - 2 := by omega
    rwa [hexp] at h
  have hprod_high : m * n < 10 ^ (Audit.A1636.decLen m + Audit.A1636.decLen n) := by
    rw [pow_add]
    exact mul_lt_mul'' hm2 hn2 (by omega) (by positivity)
  have heq : Audit.A1636.decLen (m * n) =
      Audit.A1636.decLen m + Audit.A1636.decLen n -
        (if m * n < 10 ^ (Audit.A1636.decLen m + Audit.A1636.decLen n - 1) then 1 else 0) := by
    by_cases hlt : m * n < 10 ^ (Audit.A1636.decLen m + Audit.A1636.decLen n - 1)
    · rw [if_pos hlt]
      have hlow : 10 ^ ((Audit.A1636.decLen m + Audit.A1636.decLen n - 1) - 1) ≤ m * n := by
        have hexp : (Audit.A1636.decLen m + Audit.A1636.decLen n - 1) - 1 =
            Audit.A1636.decLen m + Audit.A1636.decLen n - 2 := by omega
        rw [hexp]
        exact hprod_low
      exact hchar (m * n) (Audit.A1636.decLen m + Audit.A1636.decLen n - 1)
        hmn1 (by omega) hlow hlt
    · rw [if_neg hlt]
      have hge : 10 ^ (Audit.A1636.decLen m + Audit.A1636.decLen n - 1) ≤ m * n :=
        le_of_not_gt hlt
      have h := hchar (m * n) (Audit.A1636.decLen m + Audit.A1636.decLen n)
        hmn1 (by omega) hge hprod_high
      simpa using h
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    split_ifs <;> omega
  · rw [heq]
    split_ifs <;> omega

end Sub.S2025

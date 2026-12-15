import Mathlib
import Audit.A3306
import Audit.A3306s37

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s37

theorem solution : Audit.A3306.claim_37 ↔ Audit.A3306s37.claim_1 := by
  have key : ∀ q : ℕ, (-48 : ℤ) * (-27 : ℤ) ^ q = (-1 : ℤ) ^ (q + 1) * 16 * 3 ^ (3 * q + 1) := by
    intro q
    induction q with
    | zero => norm_num
    | succ k ih =>
      calc (-48 : ℤ) * (-27 : ℤ) ^ (k + 1)
          = (-48 : ℤ) * (-27 : ℤ) ^ k * (-27) := by ring
        _ = ((-1 : ℤ) ^ (k + 1) * 16 * 3 ^ (3 * k + 1)) * (-27) := by rw [ih]
        _ = (-1 : ℤ) ^ (k + 1) * 16 * (-1) * 3 ^ (3 * k + 1) * 3 ^ 3 := by ring
        _ = (-1 : ℤ) ^ (k + 2) * 16 * 3 ^ (3 * k + 4) := by ring
        _ = (-1 : ℤ) ^ (k + 1 + 1) * 16 * 3 ^ (3 * (k + 1) + 1) := by ring
  have hsteps : ∀ n : ℕ, Audit.A3306.stepsL 3 2 (3 * n + 1) =
      ∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n + 1) (3 * k + 2) : ℤ) * (-1 : ℤ) ^ k) := by
    intro n
    unfold Audit.A3306.stepsL
    have hdiv : (3 * n + 1) / 3 = n := by omega
    rw [hdiv]
  have hnotodd : ∀ q : ℕ, ¬ Odd (2 * q) := by
    intro q ho
    obtain ⟨m, hm⟩ := ho
    omega
  constructor
  · intro h n
    by_cases hn : Odd n
    · obtain ⟨q, rfl⟩ := hn
      have hodd : Odd (2 * q + 1) := ⟨q, rfl⟩
      have e1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      have e2 : (3 * (2 * q + 1) - 1) / 2 = 3 * q + 1 := by omega
      rw [if_pos hodd, e1, e2, ← key q, ← hsteps (2 * q + 1)]
      exact (h q).1
    · have hex : ∃ q : ℕ, n = 2 * q := by
        have h2 := Nat.mod_two_eq_zero_or_one n
        cases h2 with
        | inl h2 =>
          exact ⟨n / 2, by omega⟩
        | inr h2 =>
          have hodd : Odd n := ⟨n / 2, by omega⟩
          exact absurd hodd hn
      obtain ⟨q, rfl⟩ := hex
      rw [if_neg (hnotodd q), ← hsteps (2 * q)]
      exact (h q).2
  · intro h q
    have hodd : Odd (2 * q + 1) := ⟨q, rfl⟩
    have e1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    have e2 : (3 * (2 * q + 1) - 1) / 2 = 3 * q + 1 := by omega
    have h1 := h (2 * q + 1)
    rw [if_pos hodd, e1, e2] at h1
    have h2 := h (2 * q)
    rw [if_neg (hnotodd q)] at h2
    constructor
    · rw [hsteps (2 * q + 1), h1]
      exact (key q).symm
    · rw [hsteps (2 * q)]
      exact h2

end Sub.S3306s37

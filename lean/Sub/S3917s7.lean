import Mathlib
import Audit.A3917
import Audit.A3917s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3917s7

theorem solution : Audit.A3917.claim_7 ↔ Audit.A3917s7.claim_1 := by
  constructor
  · intro h lam h0 h1 s hs
    have hparam : Audit.A3917.param lam = 1 / (lam : ℂ) := by
      unfold Audit.A3917.param
      rw [one_div]
    have hd : Audit.A3917.diffDomain lam s := by
      unfold Audit.A3917.diffDomain Audit.A3917.regD Audit.A3917.regG
      refine ⟨⟨fun k => (hs k).1, ?_⟩, ?_⟩
      · intro k hk
        apply (hs k).2.1
        rw [hparam] at hk
        linear_combination -hk
      · intro hk
        apply (hs 0).2.2.2
        rw [hparam] at hk
        simp only [Nat.cast_zero, add_zero]
        linear_combination hk
    constructor
    · rw [show (-(s + 1) : ℂ) = -s - 1 by ring,
        show (1 / (lam : ℂ) - (s + 1)) = 1 / (lam : ℂ) - s - 1 by ring]
    · have heq := h lam ⟨h0, h1⟩ s hd
      unfold Audit.A3917.dgamma Audit.A3917.middleLine Audit.A3917.param at heq
      simp only [one_div]
      linear_combination heq
  · intro h l hl s hd
    have hl0 : 0 < l := hl.1
    have hl1 : l < 1 := hl.2
    have hparam : Audit.A3917.param l = 1 / (l : ℂ) := by
      unfold Audit.A3917.param
      rw [one_div]
    have hd1 : ∀ k : ℕ, s ≠ -(k : ℂ) := hd.1.1
    have hd2 : ∀ k : ℕ, Audit.A3917.param l - s ≠ -(k : ℂ) := hd.1.2
    have hd3 : s ≠ Audit.A3917.param l - 1 := hd.2
    have hs : ∀ n : ℕ, s ≠ -(n : ℂ) ∧ s ≠ 1 / (l : ℂ) + (n : ℂ) ∧
        s + 1 ≠ -(n : ℂ) ∧ s + 1 ≠ 1 / (l : ℂ) + (n : ℂ) := by
      intro n
      refine ⟨hd1 n, ?_, ?_, ?_⟩
      · intro he
        apply hd2 n
        rw [hparam]
        linear_combination -he
      · intro he
        apply hd1 (n + 1)
        push_cast
        linear_combination he
      · intro he
        cases n with
        | zero =>
          apply hd3
          rw [hparam]
          simp only [Nat.cast_zero, add_zero] at he
          linear_combination he
        | succ m =>
          apply hd2 m
          rw [hparam]
          push_cast at he
          linear_combination -he
    have heq := (h l hl0 hl1 s hs).2
    unfold Audit.A3917.dgamma Audit.A3917.middleLine Audit.A3917.param
    simp only [one_div] at heq
    linear_combination heq

end Sub.S3917s7

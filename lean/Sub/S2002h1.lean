import Mathlib
import Audit.A2002

set_option autoImplicit false

namespace Sub.S2002h1

theorem solution : ¬ Audit.A2002.claim_1 := by
  intro h
  have hhyp : ∃ δ : ℝ, 0 < δ ∧ ∀ x, |x - (0 : ℝ)| < δ → ∃ y, Audit.A2002.inDisk x y := by
    refine ⟨1, by norm_num, ?_⟩
    intro x hx
    refine ⟨0, ?_⟩
    have hx1 : |x| < 1 := by simpa using hx
    have h1 : -1 < x := (abs_lt.mp hx1).1
    have h2 : x < 1 := (abs_lt.mp hx1).2
    have hprod : 0 < (1 - x) * (1 + x) := mul_pos (by linarith) (by linarith)
    show x ^ 2 + (0 : ℝ) ^ 2 ≤ 1
    nlinarith [hprod]
  obtain ⟨a, b, hab, hfib⟩ := h 0 hhyp
  have h0 := hfib 0 (by show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ 1; norm_num)
  have h1 := hfib 1 (by show (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 ≤ 1; norm_num)
  have hm := hfib (-1) (by show (0 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 ≤ 1; norm_num)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases hm with hm | hm <;> linarith

end Sub.S2002h1

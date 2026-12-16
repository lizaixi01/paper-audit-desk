import Mathlib
import Audit.A2490
import Audit.A2490s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2490s2

theorem solution : Audit.A2490.claim_2 ↔ Audit.A2490s2.claim_1 := by
  constructor
  · intro h u hu N k t
    have ha := (h 2 (by norm_num)).2.2 0 0
    simp only [Audit.A2490.baseF, Audit.A2490.H, Nat.zero_add, iteratedDeriv_zero] at ha
    have hfalse : False := absurd ha (by norm_num [Complex.exp_zero])
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · by_cases hexp : Complex.exp t - u = 0
      · cases N <;> simp [hexp]
      · have h1u : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr hu.symm
        rw [div_pow, inv_pow]
        field_simp [pow_ne_zero N h1u, pow_ne_zero N hexp]
    · cases hfalse
    · by_cases hexp : Complex.exp t - u = 0
      · simp [hexp]
      · have h1u : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr hu.symm
        field_simp [h1u, hexp]
    · cases hfalse
    · cases hfalse
  · intro h
    have hb := (h 2 (by norm_num) 0 0 0).2.2.2.2
    rw [iteratedDeriv_zero, Complex.exp_zero] at hb
    have hsum :
        (∑' (l : ℕ), Audit.A2490s2.feulerNum (l + 0) 2 * (0 : ℂ) ^ l / (Nat.factorial l : ℂ)) =
          Audit.A2490s2.feulerNum (0 + 0) 2 * (0 : ℂ) ^ 0 / (Nat.factorial 0 : ℂ) := by
      apply tsum_eq_single 0
      intro l hl
      simp [zero_pow hl]
    rw [hsum] at hb
    simp only [Nat.add_zero, Audit.A2490s2.feulerNum, iteratedDeriv_zero,
      Complex.exp_zero, pow_zero, Nat.factorial_zero] at hb
    have hfalse : False := absurd hb (by norm_num)
    cases hfalse

end Sub.S2490s2

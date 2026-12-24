import Mathlib
import Audit.A9016

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9664

theorem refute_claim_3 : ¬ Audit.A9016.claim_3 := by
  intro h
  have h1 := h 2 1 1 0 0 (by norm_num) Matrix.PosDef.one (by norm_num)
    (le_refl 0)
  have hcard : Nat.card {x : Fin 2 → ℤ //
      (Audit.A9016.qform 1 x : ℝ) ≤ 0 ∧
      ∀ i, ((x i : ZMod 1) = ((0 : Fin 2 → ℤ) i : ZMod 1))} = 1 := by
    haveI : Unique {x : Fin 2 → ℤ //
        (Audit.A9016.qform 1 x : ℝ) ≤ 0 ∧
        ∀ i, ((x i : ZMod 1) = ((0 : Fin 2 → ℤ) i : ZMod 1))} :=
      ⟨⟨0, by simp [Audit.A9016.qform]⟩, ?_⟩
    · exact Nat.card_unique
    intro y
    apply Subtype.ext
    have hy := y.2.1
    have hq : Audit.A9016.qform 1 y.1 =
        (1 / 2 : ℚ) * ((y.1 0) ^ 2 + (y.1 1) ^ 2) := by
      simp [Audit.A9016.qform, Fin.sum_univ_two]
      ring
    rw [hq] at hy
    have hy0 : (0 : ℝ) ≤ (y.1 0 : ℝ) ^ 2 + (y.1 1 : ℝ) ^ 2 := by
      positivity
    have hsum : (y.1 0 : ℝ) ^ 2 + (y.1 1 : ℝ) ^ 2 = 0 := by
      have hy' := hy
      push_cast at hy'
      linarith
    have h0 : y.1 0 = 0 := by
      have := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum
      have h00 : (y.1 0 : ℝ) = 0 := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp this.1
      exact_mod_cast h00
    have h1' : y.1 1 = 0 := by
      have := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum
      have h11 : (y.1 1 : ℝ) = 0 := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp this.2
      exact_mod_cast h11
    funext i
    fin_cases i <;> simp [h0, h1']
  rw [hcard] at h1
  norm_num [Real.zero_rpow] at h1

end Sub.S9664

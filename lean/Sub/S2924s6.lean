import Mathlib
import Audit.A2924
import Audit.A2924s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2924s6

theorem solution : Audit.A2924.claim_6 ↔ Audit.A2924s6.claim_1 := by
  constructor
  · intro h6 f a b hanti hab
    have hcast : (((a - 1 : ℤ) : ℝ)) = (a : ℝ) - 1 := by
      simp only [Int.cast_sub, Int.cast_one]
    have h := h6 f a b hab (hanti.antitoneOn _)
    rw [hcast]
    exact h
  · intro h1 f a b hab hOn
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hlo : (a : ℝ) - 1 ≤ (b : ℝ) := by linarith
    have hcast : (((a - 1 : ℤ) : ℝ)) = (a : ℝ) - 1 := by
      simp only [Int.cast_sub, Int.cast_one]
    have heq : Set.EqOn (fun x => f (min (b : ℝ) (max ((a : ℝ) - 1) x))) f
        (Set.Icc ((a : ℝ) - 1) (b : ℝ)) := by
      intro x hx
      show f (min (b : ℝ) (max ((a : ℝ) - 1) x)) = f x
      rw [max_eq_right hx.1, min_eq_right hx.2]
    have hanti : Antitone (fun x => f (min (b : ℝ) (max ((a : ℝ) - 1) x))) := by
      intro x y hxy
      have hcx : min (b : ℝ) (max ((a : ℝ) - 1) x) ∈ Set.Icc ((a : ℝ) - 1) (b : ℝ) :=
        ⟨le_min hlo (le_max_left _ _), min_le_left _ _⟩
      have hcy : min (b : ℝ) (max ((a : ℝ) - 1) y) ∈ Set.Icc ((a : ℝ) - 1) (b : ℝ) :=
        ⟨le_min hlo (le_max_left _ _), min_le_left _ _⟩
      have hmono : min (b : ℝ) (max ((a : ℝ) - 1) x) ≤ min (b : ℝ) (max ((a : ℝ) - 1) y) :=
        min_le_min_left _ (max_le_max_left _ hxy)
      exact hOn hcx hcy hmono
    have h := h1 (fun x => f (min (b : ℝ) (max ((a : ℝ) - 1) x))) a b hanti hab
    have hsum : (∑ i ∈ Finset.Icc a b, f (min (b : ℝ) (max ((a : ℝ) - 1) (i : ℝ))))
        = ∑ i ∈ Finset.Icc a b, f (i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hi1 : (a : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
      have hi2 : (i : ℝ) ≤ (b : ℝ) := by exact_mod_cast hi.2
      exact heq ⟨by linarith, hi2⟩
    have hint1 : (∫ x in (a : ℝ)..(b : ℝ), f (min (b : ℝ) (max ((a : ℝ) - 1) x)))
        = ∫ x in (a : ℝ)..(b : ℝ), f x := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hab']
      intro x hx
      exact heq ⟨by linarith [hx.1], hx.2⟩
    have hint2 : (∫ x in (((a - 1 : ℤ) : ℝ))..(b : ℝ), f (min (b : ℝ) (max ((a : ℝ) - 1) x)))
        = ∫ x in ((a : ℝ) - 1)..(b : ℝ), f x := by
      rw [hcast]
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hlo]
      intro x hx
      exact heq hx
    constructor
    · rw [← hint1, ← hsum]
      exact h.1
    · rw [← hsum, ← hint2]
      exact h.2

end Sub.S2924s6

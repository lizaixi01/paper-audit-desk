import Mathlib
import Audit.A1752
import Audit.A1752s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1752s1

open scoped BigOperators

theorem solution : Audit.A1752.claim_1 ↔ Audit.A1752s1.claim_1 := by
  constructor
  · intro hP y f g s h hrec hs0 hs hh k
    obtain ⟨s', hs0', hs'⟩ := hP y f g hrec
    have hseq : ∀ i, s (i + 1) = s' (i + 1) := by
      intro i
      have h1 : s' (i + 1) * (∏ j ∈ Finset.range (i + 1), f j) = 1 := (hs' i).1
      have h1c : (∏ j ∈ Finset.range (i + 1), f j) * s' (i + 1) = 1 := by
        rw [mul_comm]
        exact h1
      have h2 : s' (i + 1) = (∏ j ∈ Finset.range (i + 1), f j)⁻¹ :=
        eq_inv_of_mul_eq_one_right h1c
      rw [hs i, ← h2]
    have hform := (hs' k).2
    have hsum : (∑ i ∈ Finset.range (k + 1), h i) =
        ∑ i ∈ Finset.range (k + 1), s' (i + 1) * g i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hh i, hseq i]
    rw [hsum]
    exact hform
  · intro hQ y f g hrec
    refine ⟨fun n => (∏ i ∈ Finset.range n, f i)⁻¹, ?_, ?_⟩
    · simp
    · intro k
      have hne : (∏ i ∈ Finset.range (k + 1), f i) ≠ 0 := by
        intro hz
        have ht := hQ (fun _ => 1) f (fun i => 1 - f i)
          (fun n => (∏ i ∈ Finset.range n, f i)⁻¹)
          (fun i => ((∏ j ∈ Finset.range (i + 1), f j)⁻¹) * (1 - f i))
          (by intro i; show (1 : ℝ) = f i * 1 + (1 - f i); ring)
          (by simp) (by intro i; rfl) (by intro i; rfl) k
        rw [hz] at ht
        simp at ht
      constructor
      · show (∏ i ∈ Finset.range (k + 1), f i)⁻¹ *
            (∏ j ∈ Finset.range (k + 1), f j) = 1
        exact inv_mul_cancel₀ hne
      · have hform := hQ y f g (fun n => (∏ i ∈ Finset.range n, f i)⁻¹)
          (fun i => ((∏ j ∈ Finset.range (i + 1), f j)⁻¹) * g i) hrec
          (by simp) (by intro i; rfl) (by intro i; rfl) k
        exact hform

end Sub.S1752s1

import Mathlib
import Audit.A9083

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9449

open Audit.A9083

theorem prove_claim_12 : claim_12 := by
  intro T a b y δ hT ha hb hstep hex
  obtain ⟨i, hi1, hiT, hneg, hpos⟩ := hex
  have hab : a ≤ b := le_trans ha hb
  have hsum : ∀ t : ℕ, 1 ≤ t →
      (∑ j ∈ Finset.Icc 1 t, δ j) = (∑ j ∈ Finset.Icc 1 (t - 1), δ j) + δ t := by
    intro t ht
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    rw [Finset.sum_Icc_succ_top (by omega), show t - 1 + 1 = t by omega]
  have hyb : ∀ t : ℕ, 2 ≤ t → t ≤ T + 1 → y t ≤ b := by
    intro t ht htT
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [hstep s (by omega) (by omega)]
    exact max_le hab (min_le_left _ _)
  have phase1 : ∀ t : ℕ, 1 ≤ t → t ≤ i + 1 →
      max a (y 1 + ∑ j ∈ Finset.Icc 1 (t - 1), δ j) ≤ y t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      simp [max_le_iff, ha]
    | succ t ht ih =>
      intro ht1
      have ih' := ih (by omega)
      have hsumle : (∑ j ∈ Finset.Icc 1 (t - 1), δ j) ≤ 0 := by
        apply Finset.sum_nonpos
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        exact hneg j hj'.1 (by omega)
      have hz : y 1 + ∑ j ∈ Finset.Icc 1 (t - 1), δ j ≤ b := by linarith
      have hzt : y 1 + ∑ j ∈ Finset.Icc 1 (t - 1), δ j ≤ y t :=
        le_trans (le_max_right _ _) ih'
      rw [hstep t ht (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [hsum t ht]
      apply max_le_max le_rfl
      apply le_min
      · have hδ := hneg t ht (by omega)
        linarith [hz, hδ]
      · have h := add_le_add_right hzt (δ t)
        linarith [h]
  have phase2 : ∀ t : ℕ, i + 1 ≤ t → t ≤ T + 1 →
      min b (y 1 + ∑ j ∈ Finset.Icc 1 (t - 1), δ j) ≤ y t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have h1 := phase1 (i + 1) (by omega) le_rfl
      exact le_trans (le_trans (min_le_right _ _) (le_max_right _ _)) h1
    | succ t ht ih =>
      intro ht1
      have ih' := ih (by omega)
      rw [hstep t (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [hsum t (by omega)]
      apply le_trans _ (le_max_right _ _)
      by_cases hz : y 1 + ∑ j ∈ Finset.Icc 1 (t - 1), δ j ≤ b
      · apply min_le_min le_rfl
        rw [min_eq_right hz] at ih'
        linarith
      · push_neg at hz
        rw [min_eq_left hz.le] at ih'
        have hy : y t = b :=
          le_antisymm (hyb t (by omega) (by omega)) ih'
        rw [hy]
        have hδ := hpos t (by omega) (by omega)
        apply le_trans (min_le_left _ _)
        rw [min_eq_left (by linarith : b ≤ b + δ t)]
  have hfin := phase2 (T + 1) (by omega) le_rfl
  simpa using hfin

end Sub.S9449

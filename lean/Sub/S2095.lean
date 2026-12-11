import Mathlib
import Audit.A1701

set_option autoImplicit false

namespace Sub.S2095

theorem solution : Audit.A1701.claim_3 := by
  intro α _ _ f hf0 hfmono hfmod
  have key : ∀ A B C : Finset α,
      (if f (A ∪ B) = 0 then (0 : ℝ) else 1 - f (A ∩ B) / f (A ∪ B)) ≤
      (if f (A ∪ C) = 0 then (0 : ℝ) else 1 - f (A ∩ C) / f (A ∪ C)) +
      (if f (C ∪ B) = 0 then (0 : ℝ) else 1 - f (C ∩ B) / f (C ∪ B)) := by
    intro A B C
    rw [Finset.union_comm C B, Finset.inter_comm C B]
    set w : α → ℝ := fun i => f {i} - f ∅ with hwdef
    have hw : ∀ i, 0 ≤ w i := by
      intro i
      show 0 ≤ f {i} - f ∅
      exact sub_nonneg.mpr (hfmono ∅ {i} (Finset.empty_subset _))
    have hadd : ∀ S : Finset α, f S = f ∅ + ∑ i ∈ S, w i := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | insert a S ha ih =>
        have hmod := hfmod {a} S
        have hunion : ({a} : Finset α) ∪ S = insert a S := by
          ext x
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        have hinter : ({a} : Finset α) ∩ S = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          simp only [Finset.mem_inter, Finset.mem_singleton] at hx
          obtain ⟨rfl, hxS⟩ := hx
          exact ha hxS
        rw [hunion, hinter] at hmod
        rw [Finset.sum_insert ha]
        have hwa : w a = f {a} - f ∅ := rfl
        rw [hwa]
        linarith
    have hInd : ∀ T : Finset α, ∑ i ∈ T, w i = ∑ i, (if i ∈ T then w i else 0) := by
      intro T
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    set R111 : ℝ := ∑ i ∈ A ∩ B ∩ C, w i with hR111
    set R110 : ℝ := ∑ i ∈ (A ∩ B) \ C, w i with hR110
    set R101 : ℝ := ∑ i ∈ (A ∩ C) \ B, w i with hR101
    set R011 : ℝ := ∑ i ∈ (B ∩ C) \ A, w i with hR011
    set R100 : ℝ := ∑ i ∈ A \ (B ∪ C), w i with hR100
    set R010 : ℝ := ∑ i ∈ B \ (A ∪ C), w i with hR010
    set R001 : ℝ := ∑ i ∈ C \ (A ∪ B), w i with hR001
    set X111 : ℝ := f ∅ + R111 with hX111
    have hR111nn : 0 ≤ R111 := Finset.sum_nonneg fun i _ => hw i
    have hR110nn : 0 ≤ R110 := Finset.sum_nonneg fun i _ => hw i
    have hR101nn : 0 ≤ R101 := Finset.sum_nonneg fun i _ => hw i
    have hR011nn : 0 ≤ R011 := Finset.sum_nonneg fun i _ => hw i
    have hR100nn : 0 ≤ R100 := Finset.sum_nonneg fun i _ => hw i
    have hR010nn : 0 ≤ R010 := Finset.sum_nonneg fun i _ => hw i
    have hR001nn : 0 ≤ R001 := Finset.sum_nonneg fun i _ => hw i
    have hX111nn : 0 ≤ X111 := add_nonneg (hf0 ∅) hR111nn
    have hsumABi : ∑ i ∈ A ∩ B, w i = R111 + R110 := by
      calc ∑ i ∈ A ∩ B, w i = ∑ i, (if i ∈ A ∩ B then w i else 0) := hInd _
        _ = ∑ i, ((if i ∈ A ∩ B ∩ C then w i else 0) +
            (if i ∈ (A ∩ B) \ C then w i else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;>
            simp [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, hA, hB, hC]
        _ = (∑ i, (if i ∈ A ∩ B ∩ C then w i else 0)) +
            (∑ i, (if i ∈ (A ∩ B) \ C then w i else 0)) := Finset.sum_add_distrib
        _ = R111 + R110 := by rw [← hInd, ← hInd]
    have hsumABu : ∑ i ∈ A ∪ B, w i = R111 + R110 + R101 + R011 + R100 + R010 := by
      calc ∑ i ∈ A ∪ B, w i = ∑ i, (if i ∈ A ∪ B then w i else 0) := hInd _
        _ = ∑ i, ((if i ∈ A ∩ B ∩ C then w i else 0) +
            (if i ∈ (A ∩ B) \ C then w i else 0) +
            (if i ∈ (A ∩ C) \ B then w i else 0) +
            (if i ∈ (B ∩ C) \ A then w i else 0) +
            (if i ∈ A \ (B ∪ C) then w i else 0) +
            (if i ∈ B \ (A ∪ C) then w i else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;>
            simp [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, hA, hB, hC]
        _ = (∑ i, (if i ∈ A ∩ B ∩ C then w i else 0)) +
            (∑ i, (if i ∈ (A ∩ B) \ C then w i else 0)) +
            (∑ i, (if i ∈ (A ∩ C) \ B then w i else 0)) +
            (∑ i, (if i ∈ (B ∩ C) \ A then w i else 0)) +
            (∑ i, (if i ∈ A \ (B ∪ C) then w i else 0)) +
            (∑ i, (if i ∈ B \ (A ∪ C) then w i else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = R111 + R110 + R101 + R011 + R100 + R010 := by
          rw [← hInd, ← hInd, ← hInd, ← hInd, ← hInd, ← hInd]
    have hsumACi : ∑ i ∈ A ∩ C, w i = R111 + R101 := by
      calc ∑ i ∈ A ∩ C, w i = ∑ i, (if i ∈ A ∩ C then w i else 0) := hInd _
        _ = ∑ i, ((if i ∈ A ∩ B ∩ C then w i else 0) +
            (if i ∈ (A ∩ C) \ B then w i else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;>
            simp [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, hA, hB, hC]
        _ = (∑ i, (if i ∈ A ∩ B ∩ C then w i else 0)) +
            (∑ i, (if i ∈ (A ∩ C) \ B then w i else 0)) := Finset.sum_add_distrib
        _ = R111 + R101 := by rw [← hInd, ← hInd]
    have hsumACu : ∑ i ∈ A ∪ C, w i = R111 + R110 + R101 + R011 + R100 + R001 := by
      calc ∑ i ∈ A ∪ C, w i = ∑ i, (if i ∈ A ∪ C then w i else 0) := hInd _
        _ = ∑ i, ((if i ∈ A ∩ B ∩ C then w i else 0) +
            (if i ∈ (A ∩ B) \ C then w i else 0) +
            (if i ∈ (A ∩ C) \ B then w i else 0) +
            (if i ∈ (B ∩ C) \ A then w i else 0) +
            (if i ∈ A \ (B ∪ C) then w i else 0) +
            (if i ∈ C \ (A ∪ B) then w i else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;>
            simp [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, hA, hB, hC]
        _ = (∑ i, (if i ∈ A ∩ B ∩ C then w i else 0)) +
            (∑ i, (if i ∈ (A ∩ B) \ C then w i else 0)) +
            (∑ i, (if i ∈ (A ∩ C) \ B then w i else 0)) +
            (∑ i, (if i ∈ (B ∩ C) \ A then w i else 0)) +
            (∑ i, (if i ∈ A \ (B ∪ C) then w i else 0)) +
            (∑ i, (if i ∈ C \ (A ∪ B) then w i else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = R111 + R110 + R101 + R011 + R100 + R001 := by
          rw [← hInd, ← hInd, ← hInd, ← hInd, ← hInd, ← hInd]
    have hsumBCi : ∑ i ∈ B ∩ C, w i = R111 + R011 := by
      calc ∑ i ∈ B ∩ C, w i = ∑ i, (if i ∈ B ∩ C then w i else 0) := hInd _
        _ = ∑ i, ((if i ∈ A ∩ B ∩ C then w i else 0) +
            (if i ∈ (B ∩ C) \ A then w i else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;>
            simp [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, hA, hB, hC]
        _ = (∑ i, (if i ∈ A ∩ B ∩ C then w i else 0)) +
            (∑ i, (if i ∈ (B ∩ C) \ A then w i else 0)) := Finset.sum_add_distrib
        _ = R111 + R011 := by rw [← hInd, ← hInd]
    have hsumBCu : ∑ i ∈ B ∪ C, w i = R111 + R110 + R101 + R011 + R010 + R001 := by
      calc ∑ i ∈ B ∪ C, w i = ∑ i, (if i ∈ B ∪ C then w i else 0) := hInd _
        _ = ∑ i, ((if i ∈ A ∩ B ∩ C then w i else 0) +
            (if i ∈ (A ∩ B) \ C then w i else 0) +
            (if i ∈ (A ∩ C) \ B then w i else 0) +
            (if i ∈ (B ∩ C) \ A then w i else 0) +
            (if i ∈ B \ (A ∪ C) then w i else 0) +
            (if i ∈ C \ (A ∪ B) then w i else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;>
            simp [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, hA, hB, hC]
        _ = (∑ i, (if i ∈ A ∩ B ∩ C then w i else 0)) +
            (∑ i, (if i ∈ (A ∩ B) \ C then w i else 0)) +
            (∑ i, (if i ∈ (A ∩ C) \ B then w i else 0)) +
            (∑ i, (if i ∈ (B ∩ C) \ A then w i else 0)) +
            (∑ i, (if i ∈ B \ (A ∪ C) then w i else 0)) +
            (∑ i, (if i ∈ C \ (A ∪ B) then w i else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = R111 + R110 + R101 + R011 + R010 + R001 := by
          rw [← hInd, ← hInd, ← hInd, ← hInd, ← hInd, ← hInd]
    have hfABi : f (A ∩ B) = X111 + R110 := by
      rw [hadd, hsumABi, hX111]; ring
    have hfABu : f (A ∪ B) = X111 + R110 + R101 + R011 + R100 + R010 := by
      rw [hadd, hsumABu, hX111]; ring
    have hfACi : f (A ∩ C) = X111 + R101 := by
      rw [hadd, hsumACi, hX111]; ring
    have hfACu : f (A ∪ C) = X111 + R110 + R101 + R011 + R100 + R001 := by
      rw [hadd, hsumACu, hX111]; ring
    have hfBCi : f (B ∩ C) = X111 + R011 := by
      rw [hadd, hsumBCi, hX111]; ring
    have hfBCu : f (B ∪ C) = X111 + R110 + R101 + R011 + R010 + R001 := by
      rw [hadd, hsumBCu, hX111]; ring
    have hdiff1 : f (A ∪ B) - f (A ∩ B) = (R100 + R011) + (R010 + R101) := by
      rw [hfABu, hfABi]; ring
    have hdiff2 : f (A ∪ C) - f (A ∩ C) = R110 + R011 + R100 + R001 := by
      rw [hfACu, hfACi]; ring
    have hdiff3 : f (B ∪ C) - f (B ∩ C) = R110 + R101 + R010 + R001 := by
      rw [hfBCu, hfBCi]; ring
    have hsplit1 : (R100 + R011) * f (A ∪ C) ≤
        (R110 + R011 + R100 + R001) * f (A ∪ B) := by
      have hid : (R110 + R011 + R100 + R001) * f (A ∪ B) - (R100 + R011) * f (A ∪ C) =
          R001 * R010 + R001 * R101 + R001 * R110 + R001 * X111 + R010 * R011 + R010 * R100 +
          R010 * R110 + R011 * R110 + R100 * R110 + R101 * R110 + R110 * R110 + R110 * X111 := by
        rw [hfABu, hfACu]; ring
      have hnn : 0 ≤ R001 * R010 + R001 * R101 + R001 * R110 + R001 * X111 + R010 * R011 +
          R010 * R100 + R010 * R110 + R011 * R110 + R100 * R110 + R101 * R110 +
          R110 * R110 + R110 * X111 := by positivity
      linarith
    have hsplit2 : (R010 + R101) * f (B ∪ C) ≤
        (R110 + R101 + R010 + R001) * f (A ∪ B) := by
      have hid : (R110 + R101 + R010 + R001) * f (A ∪ B) - (R010 + R101) * f (B ∪ C) =
          R001 * R011 + R001 * R100 + R001 * R110 + R001 * X111 + R010 * R100 +
          R010 * R110 + R011 * R110 + R100 * R101 + R100 * R110 + R101 * R110 +
          R110 * R110 + R110 * X111 := by
        rw [hfABu, hfBCu]; ring
      have hnn : 0 ≤ R001 * R011 + R001 * R100 + R001 * R110 + R001 * X111 + R010 * R100 +
          R010 * R110 + R011 * R110 + R100 * R101 + R100 * R110 + R101 * R110 +
          R110 * R110 + R110 * X111 := by positivity
      linarith
    have hJnn : ∀ S T : Finset α,
        0 ≤ (if f (S ∪ T) = 0 then (0 : ℝ) else 1 - f (S ∩ T) / f (S ∪ T)) := by
      intro S T
      by_cases h : f (S ∪ T) = 0
      · simp [h]
      · simp only [if_neg h]
        have hpos : 0 < f (S ∪ T) := lt_of_le_of_ne (hf0 _) (Ne.symm h)
        have hle : f (S ∩ T) ≤ f (S ∪ T) :=
          hfmono _ _ (Finset.inter_subset_left.trans Finset.subset_union_left)
        have hdiv1 : f (S ∩ T) / f (S ∪ T) ≤ 1 := by
          rw [← div_self hpos.ne']
          exact div_le_div_of_nonneg_right hle hpos.le
        linarith
    have hJAB : ∀ h : f (A ∪ B) ≠ 0,
        1 - f (A ∩ B) / f (A ∪ B) = ((R100 + R011) + (R010 + R101)) / f (A ∪ B) := by
      intro h
      rw [← hdiff1, sub_div, div_self h]
    have hJAC : ∀ h : f (A ∪ C) ≠ 0,
        1 - f (A ∩ C) / f (A ∪ C) = (R110 + R011 + R100 + R001) / f (A ∪ C) := by
      intro h
      rw [← hdiff2, sub_div, div_self h]
    have hJBC : ∀ h : f (B ∪ C) ≠ 0,
        1 - f (B ∩ C) / f (B ∪ C) = (R110 + R101 + R010 + R001) / f (B ∪ C) := by
      intro h
      rw [← hdiff3, sub_div, div_self h]
    by_cases hU1 : f (A ∪ B) = 0
    · rw [if_pos hU1]
      exact add_nonneg (hJnn A C) (hJnn B C)
    · have hU1pos : 0 < f (A ∪ B) := lt_of_le_of_ne (hf0 _) (Ne.symm hU1)
      by_cases hU2 : f (A ∪ C) = 0
      · have hp0 : R100 + R011 = 0 := by
          have h := hU2
          rw [hfACu] at h
          linarith
        rw [if_pos hU2, if_neg hU1]
        by_cases hU3 : f (B ∪ C) = 0
        · have hq0 : R010 + R101 = 0 := by
            have h := hU3
            rw [hfBCu] at h
            linarith
          rw [if_pos hU3, hJAB hU1, hp0, hq0]
          simp
        · have hU3pos : 0 < f (B ∪ C) := lt_of_le_of_ne (hf0 _) (Ne.symm hU3)
          rw [if_neg hU3, hJAB hU1, hJBC hU3, hp0]
          simp only [zero_add]
          exact (div_le_div_iff₀ hU1pos hU3pos).mpr hsplit2
      · have hU2pos : 0 < f (A ∪ C) := lt_of_le_of_ne (hf0 _) (Ne.symm hU2)
        by_cases hU3 : f (B ∪ C) = 0
        · have hq0 : R010 + R101 = 0 := by
            have h := hU3
            rw [hfBCu] at h
            linarith
          rw [if_neg hU1, if_neg hU2, if_pos hU3, hJAB hU1, hJAC hU2, hq0]
          simp only [add_zero, zero_add]
          exact (div_le_div_iff₀ hU1pos hU2pos).mpr hsplit1
        · have hU3pos : 0 < f (B ∪ C) := lt_of_le_of_ne (hf0 _) (Ne.symm hU3)
          rw [if_neg hU1, if_neg hU2, if_neg hU3, hJAB hU1, hJAC hU2, hJBC hU3, add_div]
          exact add_le_add ((div_le_div_iff₀ hU1pos hU2pos).mpr hsplit1)
            ((div_le_div_iff₀ hU1pos hU3pos).mpr hsplit2)
  exact key

end Sub.S2095

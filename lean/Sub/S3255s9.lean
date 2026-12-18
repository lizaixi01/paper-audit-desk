import Audit.A3255
import Audit.A3255s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3255s9

open scoped BigOperators

theorem digits_iff (m : ℕ) : m ≤ 2 ↔ m = 0 ∨ m = 1 ∨ m = 2 := by
  constructor
  · intro h
    rcases Nat.le_succ_iff_eq_or_le.mp h with he | h
    · exact Or.inr (Or.inr he)
    rcases Nat.le_succ_iff_eq_or_le.mp h with he | h
    · exact Or.inr (Or.inl he)
    · exact Or.inl (Nat.eq_zero_of_le_zero h)
  · rintro (h | h | h)
    · rw [h]
      exact Nat.zero_le _
    · rw [h]
      exact Nat.le_succ _
    · rw [h]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3255.claim_9 ↔ Audit.A3255s9.claim_1 := by
  unfold Audit.A3255.claim_9 Audit.A3255s9.claim_1
  constructor
  · intro H q η r k a c hq1 hq3 hη0 hη1 hk hc hanti hdiff hsum ha1 ha2
    have ha : ∀ i : Fin q, 31*(r:ℝ)/60 ≤ (a i:ℝ) ∧
        (if i.val < 2 then (a i:ℝ) ≤ r else (a i:ℝ) ≤ 31*(r:ℝ)/30) := by
      intro i
      by_cases hi : i.val < 2
      · rw [if_pos hi]
        exact ha1 i hi
      · have he : i.val = 2 := le_antisymm
          (Nat.lt_succ_iff.mp (lt_of_lt_of_le i.isLt hq3)) (Nat.le_of_not_lt hi)
        rw [if_neg hi]
        exact ha2 i he
    have hs : ((∑ i : Fin q, a i : ℕ) : ℝ) + ((∑ j : Fin r, c j : ℕ) : ℝ) =
        2*(1+η)*(r:ℝ) := by
      rw [Nat.cast_sum,Nat.cast_sum]
      exact hsum
    obtain ⟨M,hM,hrow,hcol,hone⟩ := H q r η hq1 hq3 hη0 hη1 k hk.symm a c
      (fun j => (digits_iff (c j)).mpr (hc j)) ⟨fun _ _ h => hanti _ _ h,hdiff⟩ hs ha
    refine ⟨M,fun i j => (digits_iff _).mp (hM i j),hrow,?_,?_,hone⟩
    · intro j hj
      have h := hcol j
      rw [if_pos (Nat.succ_le_iff.mp hj)] at h
      exact h
    · intro j hj
      have h := hcol j
      rw [if_neg (Nat.not_lt.mpr (Nat.lt_succ_iff.mp hj))] at h
      exact h
  · intro H q r η hq1 hq3 hη0 hη1 k hk a c hc hantidiff hsum ha
    have hs : (∑ i : Fin q, (a i:ℝ)) + (∑ j : Fin r, (c j:ℝ)) =
        2*(1+η)*(r:ℝ) := by
      rw [← Nat.cast_sum,← Nat.cast_sum]
      exact hsum
    have ha1 : ∀ i : Fin q, i.val < 2 →
        31*(r:ℝ)/60 ≤ (a i:ℝ) ∧ (a i:ℝ) ≤ r := by
      intro i hi
      have h := ha i
      rw [if_pos hi] at h
      exact h
    have ha2 : ∀ i : Fin q, i.val = 2 →
        31*(r:ℝ)/60 ≤ (a i:ℝ) ∧ (a i:ℝ) ≤ 31*(r:ℝ)/30 := by
      intro i hi
      have h := ha i
      rw [if_neg (by rw [hi]; exact lt_irrefl _)] at h
      exact h
    obtain ⟨M,hM,hrow,h4,h2,hone⟩ := H q η r k a c hq1 hq3 hη0 hη1 hk.symm
      (fun j => (digits_iff _).mp (hc j)) (fun i j h => hantidiff.1 h) hantidiff.2 hs ha1 ha2
    refine ⟨M,fun i j => (digits_iff _).mpr (hM i j),hrow,?_,hone⟩
    intro j
    by_cases hj : j.val < k
    · rw [if_pos hj]
      exact h4 j (Nat.succ_le_iff.mpr hj)
    · rw [if_neg hj]
      exact h2 j (Nat.lt_succ_of_le (Nat.le_of_not_lt hj))

end Sub.S3255s9

import Mathlib
import Audit.A1688
import Audit.A1688s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1688s2

theorem solution : Audit.A1688.claim_2 ↔ Audit.A1688s2.claim_1 := by
  have hbinom : ∀ n k : Nat, Audit.A1688.eulerBinomial n k = Nat.choose n k := by
    intro n k
    induction n generalizing k with
    | zero =>
      cases k with
      | zero => rfl
      | succ k => simp [Audit.A1688.eulerBinomial]
    | succ n ih =>
      cases k with
      | zero => rfl
      | succ k =>
        simp [Audit.A1688.eulerBinomial, Nat.choose_succ_succ, ih]
  have hsum : ∀ (f : Nat → ℚ) (m : Nat),
      ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
    intro f m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp
  have hrel : ∀ k : Nat,
      (Audit.A1688.eulerSecondScaled 0 k : ℚ) =
        (2 : ℚ) ^ k * Audit.A1688s2.secondKindEulerNegOrder 0 k := by
    intro k
    have hne : ((2 : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    have hleft : (Audit.A1688.eulerSecondScaled 0 k : ℚ) =
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℚ) * (2 * (j : ℚ) - (k : ℚ)) ^ 0 := by
      simp only [Audit.A1688.eulerSecondScaled, hbinom]
      push_cast
      rw [List.map_map, hsum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Function.comp_apply]
      simp
    calc (Audit.A1688.eulerSecondScaled 0 k : ℚ)
        = ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℚ) * (2 * (j : ℚ) - (k : ℚ)) ^ 0 := hleft
      _ = (2 : ℚ) ^ k * Audit.A1688s2.secondKindEulerNegOrder 0 k := by
          unfold Audit.A1688s2.secondKindEulerNegOrder
          rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hpoint : ∀ (k t : Nat),
      (Audit.A1688.eulerSecondScaled 0 k == (t : Int) * 2 ^ k) = true ↔
        Audit.A1688s2.secondKindEulerNegOrder 0 k = (t : ℚ) := by
    intro k t
    rw [beq_iff_eq]
    have hne : ((2 : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    constructor
    · intro h
      apply mul_right_cancel₀ hne
      show Audit.A1688s2.secondKindEulerNegOrder 0 k * (2 : ℚ) ^ k = (t : ℚ) * (2 : ℚ) ^ k
      rw [mul_comm, ← hrel k]
      exact_mod_cast h
    · intro h
      have hq : (Audit.A1688.eulerSecondScaled 0 k : ℚ) = (t : ℚ) * (2 : ℚ) ^ k := by
        rw [hrel k, h]
        ring
      exact_mod_cast hq
  unfold Audit.A1688.claim_2 Audit.A1688s2.claim_1
  constructor
  · intro h
    rw [List.all_eq_true] at h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hk := h 0 (by simp [Audit.A1688.secondTableRow])
      simpa [Audit.A1688.secondTableRow] using (hpoint 0 1).mp hk
    · have hk := h 1 (by simp [Audit.A1688.secondTableRow])
      simpa [Audit.A1688.secondTableRow] using (hpoint 1 0).mp hk
    · have hk := h 2 (by simp [Audit.A1688.secondTableRow])
      simpa [Audit.A1688.secondTableRow] using (hpoint 2 1).mp hk
    · have hk := h 3 (by simp [Audit.A1688.secondTableRow])
      simpa [Audit.A1688.secondTableRow] using (hpoint 3 0).mp hk
    · have hk := h 4 (by simp [Audit.A1688.secondTableRow])
      simpa [Audit.A1688.secondTableRow] using (hpoint 4 1).mp hk
    · have hk := h 5 (by simp [Audit.A1688.secondTableRow])
      simpa [Audit.A1688.secondTableRow] using (hpoint 5 0).mp hk
    · have hk := h 6 (by simp [Audit.A1688.secondTableRow])
      simpa [Audit.A1688.secondTableRow] using (hpoint 6 1).mp hk
    · have hk := h 7 (by simp [Audit.A1688.secondTableRow])
      simpa [Audit.A1688.secondTableRow] using (hpoint 7 0).mp hk
    · have hk := h 8 (by simp [Audit.A1688.secondTableRow])
      simpa [Audit.A1688.secondTableRow] using (hpoint 8 1).mp hk
    · have hk := h 9 (by simp [Audit.A1688.secondTableRow])
      simpa [Audit.A1688.secondTableRow] using (hpoint 9 0).mp hk
  · intro h
    rw [List.all_eq_true]
    intro k hk
    have hk10 : k < 10 := by
      have hkm := List.mem_range.mp hk
      simpa [Audit.A1688.secondTableRow] using hkm
    interval_cases k
    · simpa [Audit.A1688.secondTableRow] using (hpoint 0 1).mpr h.1
    · simpa [Audit.A1688.secondTableRow] using (hpoint 1 0).mpr h.2.1
    · simpa [Audit.A1688.secondTableRow] using (hpoint 2 1).mpr h.2.2.1
    · simpa [Audit.A1688.secondTableRow] using (hpoint 3 0).mpr h.2.2.2.1
    · simpa [Audit.A1688.secondTableRow] using (hpoint 4 1).mpr h.2.2.2.2.1
    · simpa [Audit.A1688.secondTableRow] using (hpoint 5 0).mpr h.2.2.2.2.2.1
    · simpa [Audit.A1688.secondTableRow] using (hpoint 6 1).mpr h.2.2.2.2.2.2.1
    · simpa [Audit.A1688.secondTableRow] using (hpoint 7 0).mpr h.2.2.2.2.2.2.2.1
    · simpa [Audit.A1688.secondTableRow] using (hpoint 8 1).mpr h.2.2.2.2.2.2.2.2.1
    · simpa [Audit.A1688.secondTableRow] using (hpoint 9 0).mpr h.2.2.2.2.2.2.2.2.2

end Sub.S1688s2

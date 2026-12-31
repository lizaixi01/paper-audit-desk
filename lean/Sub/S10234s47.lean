import Mathlib
import Audit.A10234
import Audit.A10234s47

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s47

theorem solution : Audit.A10234.claim_47 ↔ Audit.A10234s47.claim_1 := by
  constructor
  · intro h n hn
    by_cases hmem : n ∈ [25, 30, 35, 50, 70, 100]
    · simp at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · have hrow := h (25, 400, 3148, 1612, 1220) (by simp [Audit.A10234.repData])
        rw [← hrow.1]
        norm_num
      · have hrow := h (30, 366, 3097, 1636, 1224) (by simp [Audit.A10234.repData])
        rw [← hrow.1]
        norm_num
      · have hrow := h (35, 342, 3102, 1618, 1213) (by simp [Audit.A10234.repData])
        rw [← hrow.1]
        norm_num
      · have hrow := h (50, 300, 2904, 1639, 1166) (by simp [Audit.A10234.repData])
        rw [← hrow.1]
        norm_num
      · have hrow := h (70, 271, 2662, 1590, 1200) (by simp [Audit.A10234.repData])
        rw [← hrow.1]
        norm_num
      · have hrow := h (100, 250, 2433, 1560, 1176) (by simp [Audit.A10234.repData])
        rw [← hrow.1]
        norm_num
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hqle : ((5000 / n : ℕ) : ℝ) ≤ (5000 : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hnpos]
        exact_mod_cast Nat.div_mul_le_self 5000 n
      have hdivmod : (5000 / n) * n + 5000 % n = 5000 := by
        simpa [mul_comm] using Nat.div_add_mod 5000 n
      have hlt_nat : 5000 < (5000 / n + 1) * n := by
        calc
          5000 = (5000 / n) * n + 5000 % n := hdivmod.symm
          _ < (5000 / n) * n + n := Nat.add_lt_add_left (Nat.mod_lt 5000 hn) _
          _ = (5000 / n + 1) * n := by ring
      have hqlt : (5000 : ℝ) / (n : ℝ) < ((5000 / n : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hnpos]
        exact_mod_cast hlt_nat
      have hreal_nonneg : (0 : ℝ) ≤ (200 : ℝ) + (5000 : ℝ) / (n : ℝ) := by
        have hq0 : (0 : ℝ) ≤ ((5000 / n : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith [hqle]
      rw [Nat.floor_eq_iff hreal_nonneg]
      push_cast
      constructor <;> linarith [hqle, hqlt]
  · intro h row hr
    simp [Audit.A10234.repData] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
      rw [← h 25 (by norm_num)]
      norm_num
    · refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
      rw [← h 30 (by norm_num)]
      norm_num
    · refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
      rw [← h 35 (by norm_num)]
      norm_num
    · refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
      rw [← h 50 (by norm_num)]
      norm_num
    · refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
      rw [← h 70 (by norm_num)]
      norm_num
    · refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
      rw [← h 100 (by norm_num)]
      norm_num

end Sub.S10234s47

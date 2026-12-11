import Mathlib
import Audit.A2240
import Audit.A2240s1

set_option autoImplicit false

namespace Sub.S2240s1

theorem range_list_sum_eq_finset_sum (m : ℕ) (f : ℕ → ℚ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

theorem harmonic_eq_S1_aux (j : ℕ) :
    Audit.A2240.harmonic j = Audit.A2240s1.S1 j := by
  induction j with
  | zero =>
      have hempty : Finset.Icc (1 : ℕ) 0 = ∅ := by
        ext x
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      simp [Audit.A2240.harmonic, Audit.A2240s1.S1, hempty]
  | succ k ih =>
      have h1 : Audit.A2240.harmonic (k + 1) =
          Audit.A2240.harmonic k + 1 / ((k + 1 : ℕ) : ℚ) := by
        unfold Audit.A2240.harmonic
        rw [List.range_succ, List.map_append, List.sum_append]
        simp
      have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h2 : Audit.A2240s1.S1 (k + 1) =
          Audit.A2240s1.S1 k + 1 / ((k + 1 : ℕ) : ℚ) := by
        unfold Audit.A2240s1.S1
        rw [hset, Finset.sum_insert]
        · exact add_comm _ _
        · simp only [Finset.mem_Icc]
          omega
      rw [h1, h2, ih]

theorem minusThree_eq_Aminus3_aux (n : ℕ) :
    Audit.A2240.minusThree n = Audit.A2240s1.Aminus3 n := by
  have hIcc : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  unfold Audit.A2240.minusThree Audit.A2240s1.Aminus3
  rw [range_list_sum_eq_finset_sum, hIcc]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [harmonic_eq_S1_aux k, div_eq_mul_inv]

theorem solution : Audit.A2240.claim_1 ↔ Audit.A2240s1.claim_1 := by
  unfold Audit.A2240.claim_1 Audit.A2240s1.claim_1
  constructor
  · intro h n
    have hn := h n
    unfold Audit.A2240.leftSide Audit.A2240.rightSide at hn
    rw [minusThree_eq_Aminus3_aux n, minusThree_eq_Aminus3_aux (n + 1),
      minusThree_eq_Aminus3_aux (n + 2), harmonic_eq_S1_aux n] at hn
    exact hn
  · intro h n
    have hn := h n
    unfold Audit.A2240.leftSide Audit.A2240.rightSide
    rw [minusThree_eq_Aminus3_aux n, minusThree_eq_Aminus3_aux (n + 1),
      minusThree_eq_Aminus3_aux (n + 2), harmonic_eq_S1_aux n]
    exact hn

end Sub.S2240s1

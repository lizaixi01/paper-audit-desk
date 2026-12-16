import Audit.A3267
import Audit.A3267s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5099

theorem epsMat_transpose_self (N : Nat) : (Audit.A3267.epsMat N).transpose = Audit.A3267.epsMat N := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Audit.A3267.epsMat]
  · simp [Audit.A3267.epsMat, Matrix.transpose_apply, h, Ne.symm h]

theorem epsMat_mul_apply (N : Nat) (m : Matrix (Fin (N + 1)) (Fin (N + 1)) Real) (i j : Fin (N + 1)) :
    ((Audit.A3267.epsMat N).transpose * m * Audit.A3267.epsMat N) i j =
      (if i = 0 then -1 else 1) * m i j * (if j = 0 then -1 else 1) := by
  rw [epsMat_transpose_self]
  simp [Audit.A3267.epsMat, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem fin_val_eq_zero_iff (N : Nat) (i : Fin (N + 1)) : i.val = 0 ↔ i = 0 := by
  constructor
  · intro h
    exact Fin.ext h
  · intro h
    rw [h]
    rfl

theorem cond_congr (N : Nat) (i j : Fin (N + 1)) :
    ((i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0)) ↔
      ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)) := by
  simp only [ne_eq, fin_val_eq_zero_iff N i, fin_val_eq_zero_iff N j]

theorem bridge (N : Nat) (m : Matrix (Fin (N + 1)) (Fin (N + 1)) Real) (i j : Fin (N + 1)) :
    ((Audit.A3267.epsMat N).transpose * m * Audit.A3267.epsMat N) i j =
      Audit.A3267s7.epsilonAction (N + 1) m i j := by
  rw [epsMat_mul_apply]
  simp only [Audit.A3267s7.epsilonAction, Matrix.of_apply, fin_val_eq_zero_iff N i,
    fin_val_eq_zero_iff N j]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

theorem epsilonAction_add_smul (n : Nat) (A B : Matrix (Fin n) (Fin n) Real) (c : Real) (i j : Fin n) :
    Audit.A3267s7.epsilonAction n (A + c • B) i j =
      Audit.A3267s7.epsilonAction n A i j + c * Audit.A3267s7.epsilonAction n B i j := by
  simp only [Audit.A3267s7.epsilonAction, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply]
  by_cases hc : (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0)
  · simp [hc]
    ring
  · simp [hc]

theorem epsilonAction_one (n : Nat) (i j : Fin n) :
    Audit.A3267s7.epsilonAction n (1 : Matrix (Fin n) (Fin n) Real) i j =
      (1 : Matrix (Fin n) (Fin n) Real) i j := by
  simp only [Audit.A3267s7.epsilonAction, Matrix.of_apply, Matrix.one_apply]
  by_cases hc : (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0)
  · have hij : i ≠ j := by
      rintro rfl
      simp at hc
    simp [hc, hij]
  · simp [hc]

theorem forward (h : Audit.A3267.claim_7) : Audit.A3267s7.claim_1 := by
  intro n hn m hm htr i j
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [← bridge N m i j]
  rw [h N m hm i j]
  simp only [cond_congr N i j]

theorem backward (h : Audit.A3267s7.claim_1) : Audit.A3267.claim_7 := by
  intro N m hm i j
  have hmT : m.transpose = m := hm
  have hN : (N : Real) + 1 ≠ 0 := by positivity
  set c : Real := Matrix.trace m / ((N : Real) + 1) with hc
  set m0 : Matrix (Fin (N + 1)) (Fin (N + 1)) Real := m - c • 1 with hm0
  have hsym : Matrix.IsSymm m0 := by
    show m0.transpose = m0
    rw [hm0]
    simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hmT]
  have htrace : Matrix.trace m0 = 0 := by
    rw [hm0, hc]
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [div_mul_cancel₀ _ hN, sub_self]
  have hh := h (N + 1) (Nat.le_add_left 1 N) m0 hsym htrace i j
  have hdecomp : m = m0 + c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) Real) := by
    rw [hm0]
    abel
  have hmain : Audit.A3267s7.epsilonAction (N + 1) m i j =
      Audit.A3267s7.epsilonAction (N + 1) m0 i j +
        c * (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) Real) i j := by
    rw [hdecomp]
    rw [epsilonAction_add_smul]
    rw [epsilonAction_one]
  have hmij : m i j = m0 i j + c * (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) Real) i j := by
    rw [hdecomp]
    simp [Matrix.add_apply, Matrix.smul_apply]
  rw [bridge N m i j]
  rw [hmain, hh]
  simp only [cond_congr N i j]
  by_cases h0 : (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  · have hij : i ≠ j := by
      rintro rfl
      simp at h0
    have h1ij : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) Real) i j = 0 := by
      simp [hij]
    simp [h0, hmij, h1ij]
  · simp [h0, hmij]

theorem solution : Audit.A3267.claim_7 ↔ Audit.A3267s7.claim_1 :=
  ⟨forward, backward⟩

end Sub.S5099

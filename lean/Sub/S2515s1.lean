import Mathlib
import Audit.A2515
import Audit.A2515s1

set_option autoImplicit false

namespace Sub.S2515s1

theorem inner_zero_val : Audit.A2515s1.innerFrobeniusSum 2 0 0 2 = 1 / 2 := by
  have hf : Audit.A2515s1.frobeniusEulerNumber (0 + 0) 2 = 1 := by
    norm_num [Audit.A2515s1.frobeniusEulerNumber]
  have hset : Finset.univ.filter (fun l : Fin (0 + 1) → Fin (2 + 1) => (∑ i, (l i).val = 2) ∧ ∀ i, (l i).val ≠ 0) = {fun _ => (⟨2, by norm_num⟩ : Fin (2 + 1))} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      funext i
      have hi : i = 0 := by
        apply Fin.ext
        have hlt := i.isLt
        show i.val = 0
        omega
      subst hi
      apply Fin.ext
      have hsum : (∑ j : Fin 1, (l j).val) = 2 := h.1
      rw [Fin.sum_univ_one] at hsum
      exact hsum
    · intro h
      subst h
      constructor
      · have hsum : (∑ j : Fin 1, ((fun _ => (⟨2, by norm_num⟩ : Fin (2 + 1))) j).val) = 2 := by
          norm_num [Fin.sum_univ_one]
        exact hsum
      · intro i
        exact (show (2 : ℕ) ≠ 0 by norm_num)
  unfold Audit.A2515s1.innerFrobeniusSum
  rw [hset]
  simp [hf]

theorem inner_one_val : Audit.A2515s1.innerFrobeniusSum 2 1 0 2 = 1 := by
  have hf : Audit.A2515s1.frobeniusEulerNumber (0 + 1) 2 = 1 := by
    exact Audit.A2515.h_one
  have hset : Finset.univ.filter (fun l : Fin (1 + 1) → Fin (2 + 1) => (∑ i, (l i).val = 2) ∧ ∀ i, (l i).val ≠ 0) = {fun _ => (⟨1, by norm_num⟩ : Fin (2 + 1))} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      funext i
      have hsum : (∑ j : Fin 2, (l j).val) = 2 := h.1
      rw [Fin.sum_univ_two] at hsum
      have hv0 : (l (0 : Fin 2)).val = 1 := by
        have h0 : (l (0 : Fin 2)).val ≠ 0 := h.2 (0 : Fin 2)
        have h1 : (l (1 : Fin 2)).val ≠ 0 := h.2 (1 : Fin 2)
        omega
      have hv1 : (l (1 : Fin 2)).val = 1 := by
        have h0 : (l (0 : Fin 2)).val ≠ 0 := h.2 (0 : Fin 2)
        have h1 : (l (1 : Fin 2)).val ≠ 0 := h.2 (1 : Fin 2)
        omega
      fin_cases i
      · apply Fin.ext
        exact hv0
      · apply Fin.ext
        exact hv1
    · intro h
      subst h
      constructor
      · have hsum : (∑ j : Fin 2, ((fun _ => (⟨1, by norm_num⟩ : Fin (2 + 1))) j).val) = 2 := by
          norm_num [Fin.sum_univ_two]
        exact hsum
      · intro i
        exact (show (1 : ℕ) ≠ 0 by norm_num)
  unfold Audit.A2515s1.innerFrobeniusSum
  rw [hset]
  simp [hf]

theorem s1_false : ¬ Audit.A2515s1.claim_1 := by
  intro h
  have h2 := h 2 (by norm_num) 0 2 (by norm_num) (by norm_num)
  have hl : Audit.A2515s1.frobeniusEulerNumberOfOrder 2 0 2 = 1 := by
    norm_num [Audit.A2515s1.frobeniusEulerNumberOfOrder]
  have hr : (∑ k ∈ Finset.range 2, (1 / (Nat.factorial (k + 1) : ℂ)) * Audit.A2515s1.innerFrobeniusSum 2 k 0 2) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, inner_zero_val, inner_one_val]
    norm_num [Nat.factorial]
  rw [hl, hr] at h2
  norm_num at h2

theorem solution : Audit.A2515.claim_1 ↔ Audit.A2515s1.claim_1 := by
  constructor
  · intro h
    exact (Audit.A2515.refute_claim_1 h).elim
  · intro h
    exact (s1_false h).elim

end Sub.S2515s1

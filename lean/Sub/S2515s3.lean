import Mathlib
import Audit.A2515
import Audit.A2515s3

set_option autoImplicit false

namespace Sub.S2515s3

theorem solution : Audit.A2515.claim_3 ↔ Audit.A2515s3.claim_1 := by
  constructor
  · intro h
    exfalso
    exact Audit.A2515.refute_claim_3 h
  · intro h
    exfalso
    have hFEF : Audit.A2515s3.FEF 2 = Audit.A2515.baseF 2 := by
      funext t
      rfl
    have hFEF0 : Audit.A2515s3.FEF 2 0 = -1 := by
      rw [hFEF]
      exact Audit.A2515.f_zero
    have hder0 : iteratedDeriv 0 (Audit.A2515s3.FEF 2) 0 = -1 := by
      simpa using hFEF0
    have hder1 : iteratedDeriv 1 (Audit.A2515s3.FEF 2) 0 = -1 := by
      rw [hFEF]
      exact Audit.A2515.dF_zero
    have hset0 : Finset.filter (fun l : Fin (0 + 1) → Fin (2 + 1) => (∑ i, (l i).val) = 2 ∧ ∀ i, (l i).val ≠ 0) Finset.univ = {fun _ => 2} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have h0 : (l 0).val = 2 := by simpa using h.1
        funext i
        have hi : i = 0 := by
          apply Fin.ext
          have hlt := i.isLt
          show i.val = 0
          omega
        subst hi
        apply Fin.ext
        exact h0
      · intro h
        subst h
        constructor
        · simp
        · intro i
          simp
    have hset1 : Finset.filter (fun l : Fin (1 + 1) → Fin (2 + 1) => (∑ i, (l i).val) = 2 ∧ ∀ i, (l i).val ≠ 0) Finset.univ = {fun _ => 1} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have hsum : (l 0).val + (l 1).val = 2 := by simpa using h.1
        have hpos0 : 0 < (l 0).val := Nat.pos_of_ne_zero (h.2 0)
        have hpos1 : 0 < (l 1).val := Nat.pos_of_ne_zero (h.2 1)
        have h0 : (l 0).val = 1 := by omega
        have h1 : (l 1).val = 1 := by omega
        funext i
        apply Fin.ext
        have hall : ∀ j, (l j).val = 1 := by
          intro j
          fin_cases j
          · simpa using h0
          · simpa using h1
        exact hall i
      · intro h
        subst h
        constructor
        · simp [Fin.sum_univ_two]
        · intro i
          simp
    have hcc0 : Audit.A2515s3.compCoeff 2 0 = 1 / 2 := by
      unfold Audit.A2515s3.compCoeff
      rw [hset0]
      simp
    have hcc1 : Audit.A2515s3.compCoeff 2 1 = 1 := by
      unfold Audit.A2515s3.compCoeff
      rw [hset1]
      simp
    have hexp : Complex.exp (0 : ℂ) - (2 : ℂ) ≠ 0 := by
      rw [Complex.exp_zero]
      norm_num
    have a := h (2 : ℂ) (by norm_num) 2 (by norm_num) (0 : ℂ) hexp
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at a
    rw [hcc0, hcc1, hder0, hder1, hFEF0] at a
    norm_num [Nat.factorial] at a

end Sub.S2515s3

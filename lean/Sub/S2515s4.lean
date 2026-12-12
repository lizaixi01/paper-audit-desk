import Mathlib
import Audit.A2515
import Audit.A2515s4

set_option autoImplicit false

namespace Sub.S2515s4

theorem solution : Audit.A2515.claim_4 ↔ Audit.A2515s4.claim_1 := by
  have hc0 : Audit.A2515s4.feComp 0 2 = (2 : ℂ)⁻¹ := by
    show (∑ l : Fin 1 → Fin 3, if (∀ i, (l i).val ≠ 0) ∧ (∑ i, (l i).val) = 2 then ∏ i, ((l i).val : ℂ)⁻¹ else 0) = (2 : ℂ)⁻¹
    rw [Finset.sum_eq_single ((fun _ : Fin 1 => (2 : Fin 3)) : Fin 1 → Fin 3)]
    · simp [Fin.sum_univ_one, Fin.prod_univ_one]
    · intro l _ hl
      rw [if_neg]
      intro hcond
      apply hl
      funext i
      have hi : i = 0 := by
        apply Fin.ext
        have hlt := i.isLt
        show i.val = 0
        omega
      subst hi
      apply Fin.ext
      have hsum : (l 0).val = 2 := by
        have h2 := hcond.2
        simpa [Fin.sum_univ_one] using h2
      simpa using hsum
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hc1 : Audit.A2515s4.feComp 1 2 = 1 := by
    show (∑ l : Fin 2 → Fin 3, if (∀ i, (l i).val ≠ 0) ∧ (∑ i, (l i).val) = 2 then ∏ i, ((l i).val : ℂ)⁻¹ else 0) = 1
    rw [Finset.sum_eq_single ((fun _ : Fin 2 => (1 : Fin 3)) : Fin 2 → Fin 3)]
    · simp [Fin.sum_univ_two, Fin.prod_univ_two]
    · intro l _ hl
      rw [if_neg]
      intro hcond
      apply hl
      funext i
      have h0ne : (l 0).val ≠ 0 := hcond.1 0
      have h1ne : (l 1).val ≠ 0 := hcond.1 1
      have hsum : (l 0).val + (l 1).val = 2 := by
        have h2 := hcond.2
        simpa [Fin.sum_univ_two] using h2
      have e0 : (l 0).val = 1 := by omega
      have e1 : (l 1).val = 1 := by omega
      have hiv : i = 0 ∨ i = 1 := by
        have hv : i.val < 2 := i.isLt
        have hvc : i.val = 0 ∨ i.val = 1 := by omega
        rcases hvc with hv0 | hv1
        · left
          apply Fin.ext
          simpa using hv0
        · right
          apply Fin.ext
          simpa using hv1
      rcases hiv with rfl | rfl
      · apply Fin.ext
        simpa using e0
      · apply Fin.ext
        simpa using e1
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hc2 : Audit.A2515s4.feComp 2 2 = 0 := by
    show (∑ l : Fin 3 → Fin 3, if (∀ i, (l i).val ≠ 0) ∧ (∑ i, (l i).val) = 2 then ∏ i, ((l i).val : ℂ)⁻¹ else 0) = 0
    apply Finset.sum_eq_zero
    intro l _
    rw [if_neg]
    intro hcond
    have h0ne : (l 0).val ≠ 0 := hcond.1 0
    have h1ne : (l 1).val ≠ 0 := hcond.1 1
    have h2ne : (l 2).val ≠ 0 := hcond.1 2
    have hsum : (l 0).val + (l 1).val + (l 2).val = 2 := by
      have h2 := hcond.2
      simpa [Fin.sum_univ_three] using h2
    omega
  have hd0 : Audit.A2515s4.feDeriv 2 0 0 = -1 := by
    norm_num [Audit.A2515s4.feDeriv, Audit.A2515s4.feF, iteratedDeriv_zero, Complex.exp_zero]
  have hd1 : Audit.A2515s4.feDeriv 2 1 0 = -1 := Audit.A2515.dF_zero
  have hpow : Audit.A2515s4.fePow 2 2 0 0 = 1 := by
    norm_num [Audit.A2515s4.fePow, Audit.A2515s4.feF, Complex.exp_zero]
  have hx0 : Audit.A2515s4.feDerivX 2 0 0 0 = -1 := by
    simp [Audit.A2515s4.feDerivX, hd0]
  have hx1 : Audit.A2515s4.feDerivX 2 1 0 0 = -1 := by
    simp [Audit.A2515s4.feDerivX, hd1]
  have hnot : ¬ Audit.A2515s4.claim_1 := by
    intro h
    have h2 := h 2 (by norm_num) (by norm_num) 2 (by norm_num) 0 0 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, hc0, hc1, hc2, hpow, hx0, hx1, mul_zero, zero_mul] at h2
    norm_num [Nat.factorial] at h2
  exact iff_of_false Audit.A2515.refute_claim_4 hnot

end Sub.S2515s4

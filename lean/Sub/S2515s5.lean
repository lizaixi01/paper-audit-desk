import Mathlib
import Audit.A2515
import Audit.A2515s5

set_option autoImplicit false

namespace Sub.S2515s5

theorem solution : Audit.A2515.claim_5 ↔ Audit.A2515s5.claim_1 := by
  constructor
  · intro h5
    exact absurd h5 Audit.A2515.refute_claim_5
  · intro hs
    have hL : Finset.filter (fun l : Fin 2 → ℕ => ∑ i, l i = 0)
        (Fintype.piFinset fun _ => Finset.range (0 + 1)) = {fun _ => 0} := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_singleton]
      constructor
      · intro hf
        funext i
        have hi := hf.1 i
        show f i = 0
        omega
      · intro hf
        subst hf
        refine ⟨?_, ?_⟩
        · intro i
          norm_num
        · simp
    have h0c : Finset.filter (fun l : Fin 1 → ℕ => (∑ i, l i = 2) ∧ ∀ i, l i ≠ 0)
        (Fintype.piFinset fun _ => Finset.range (2 + 1)) = {fun _ => 2} := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_singleton]
      constructor
      · intro hf
        have hsum := hf.2.1
        rw [Fin.sum_univ_one] at hsum
        funext i
        show f i = 2
        have hi : i = 0 := Subsingleton.elim i 0
        rw [hi]
        exact hsum
      · intro hf
        subst hf
        refine ⟨?_, ?_, ?_⟩
        · intro i
          norm_num
        · simp [Fin.sum_univ_one]
        · intro i
          norm_num
    have h1c : Finset.filter (fun l : Fin 2 → ℕ => (∑ i, l i = 2) ∧ ∀ i, l i ≠ 0)
        (Fintype.piFinset fun _ => Finset.range (2 + 1)) = {fun _ => 1} := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_singleton]
      constructor
      · intro hf
        have hsum := hf.2.1
        rw [Fin.sum_univ_two] at hsum
        have hz0 := hf.2.2 0
        have hz1 := hf.2.2 1
        have hf0 : f 0 = 1 := by omega
        have hf1 : f 1 = 1 := by omega
        have hall : ∀ i : Fin 2, f i = 1 := Fin.forall_fin_two.mpr ⟨hf0, hf1⟩
        funext i
        exact hall i
      · intro hf
        subst hf
        refine ⟨?_, ?_, ?_⟩
        · intro i
          norm_num
        · simp [Fin.sum_univ_two]
        · intro i
          norm_num
    have hm0 : Finset.filter (fun l : Fin (0 + 1) → ℕ => (∑ i, l i = 2) ∧ ∀ i, l i ≠ 0)
        (Fintype.piFinset fun _ => Finset.range (2 + 1)) = {fun _ => 2} := h0c
    have hm1 : Finset.filter (fun l : Fin (1 + 1) → ℕ => (∑ i, l i = 2) ∧ ∀ i, l i ≠ 0)
        (Fintype.piFinset fun _ => Finset.range (2 + 1)) = {fun _ => 1} := h1c
    have hprod0 : ∀ g : Fin (0 + 1) → ℂ, ∏ i, g i = g 0 := by
      intro g
      exact Fin.prod_univ_one g
    have hprod1 : ∀ g : Fin (1 + 1) → ℂ, ∏ i, g i = g 0 * g 1 := by
      intro g
      exact Fin.prod_univ_two g
    have hfact0 : Nat.factorial 0 = 1 := rfl
    have hfact1 : Nat.factorial 1 = 1 := rfl
    have hfact2 : Nat.factorial 2 = 2 := rfl
    have hH0 : Audit.A2515s5.HFE 0 2 = 1 := by
      norm_num [Audit.A2515s5.HFE, Audit.A2515s5.S2, Finset.sum_range_succ]
    have hH1 : Audit.A2515s5.HFE 1 2 = 1 := by
      norm_num [Audit.A2515s5.HFE, Audit.A2515s5.S2, Finset.sum_range_succ]
    have a := hs 2 2 0 (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hL, hm0, hm1,
      h0c, h1c, Finset.sum_singleton] at a
    norm_num [Audit.A2515s5.multiCoeff, Audit.A2515s5.modLast, Audit.A2515s5.HFE,
      Audit.A2515s5.S2, Fin.prod_univ_two, Fin.prod_univ_one, hprod0, hprod1, hH0, hH1,
      hfact0, hfact1, hfact2, Finset.sum_range_succ] at a <;> exact absurd a (by norm_num)

end Sub.S2515s5

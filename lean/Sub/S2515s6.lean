import Mathlib
import Audit.A2515
import Audit.A2515s6

set_option autoImplicit false

namespace Sub.S2515s6

theorem solution : Audit.A2515.claim_6 ↔ Audit.A2515s6.claim_1 := by
  apply iff_of_false Audit.A2515.refute_claim_6
  intro h
  have hn0 : Audit.A2515s6.HnumFE 2 0 = 1 := by
    norm_num [Audit.A2515s6.HnumFE, Audit.A2515s6.stirling2FE, Finset.sum_range_succ]
  have hn1 : Audit.A2515s6.HnumFE 2 1 = 1 := by
    norm_num [Audit.A2515s6.HnumFE, Audit.A2515s6.stirling2FE, Finset.sum_range_succ]
  have hc0 : Audit.A2515s6.compInvSumFE 0 2 = 1 / 2 := by
    unfold Audit.A2515s6.compInvSumFE
    rw [Finset.sum_eq_single (fun _ : Fin (0 + 1) => (2 : ℕ))]
    · norm_num [Fin.prod_univ_one]
    · intro b hb hbne
      exfalso
      apply hbne
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hb
      funext i
      have hsum := hb.2
      rw [Fin.sum_univ_one] at hsum
      obtain ⟨v, hv⟩ := i
      have hv0 : v = 0 := by omega
      subst hv0
      exact hsum
    · intro hnotin
      exfalso
      apply hnotin
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_one]
      refine ⟨?_, ?_⟩
      · intro i
        simp
      · simp
  have hc1 : Audit.A2515s6.compInvSumFE 1 2 = 1 := by
    unfold Audit.A2515s6.compInvSumFE
    rw [Finset.sum_eq_single (fun _ : Fin (1 + 1) => (1 : ℕ))]
    · norm_num [Fin.prod_univ_two]
    · intro b hb hbne
      exfalso
      apply hbne
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hb
      have hsum := hb.2
      rw [Fin.sum_univ_two] at hsum
      have h0 := hb.1 0
      have h1 := hb.1 1
      obtain ⟨h0l, h0u⟩ := h0
      obtain ⟨h1l, h1u⟩ := h1
      have e0 : b 0 = 1 := by omega
      have e1 : b 1 = 1 := by omega
      funext i
      obtain ⟨v, hv⟩ := i
      have hv2 : v < 2 := hv
      interval_cases v
      · exact e0
      · exact e1
    · intro hnotin
      exfalso
      apply hnotin
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_two]
      refine ⟨?_, ?_⟩
      · intro i
        simp
      · simp
  have hp : Audit.A2515s6.HpolyOrdFE 2 0 2 0 = 1 := by
    unfold Audit.A2515s6.HpolyOrdFE
    rw [Finset.sum_eq_single (fun _ : Fin 2 => (0 : ℕ))]
    · norm_num [Fin.prod_univ_two, Fin.sum_univ_two, hn0]
    · intro b hb hbne
      exfalso
      apply hbne
      simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hb
      funext i
      have hi := hb i
      obtain ⟨hlo, hhi⟩ := hi
      show b i = 0
      omega
    · intro hnotin
      exfalso
      apply hnotin
      simp only [Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      simp
  have a := h 2 (by norm_num) 0 2 0 (by norm_num)
  norm_num [hp, hc0, hc1, hn0, hn1, Finset.sum_range_succ] at a

end Sub.S2515s6

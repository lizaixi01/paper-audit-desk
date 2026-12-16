import Mathlib
import Audit.A2789
import Audit.A2789s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2789s4

theorem solution : Audit.A2789.claim_4 ↔ Audit.A2789s4.claim_1 := by
  constructor
  · intro h4
    obtain ⟨I, hSeq, -, hval⟩ := h4 ℚ
    have h10 := hval 1 0 zero_le_one (by norm_num)
    have h10' :
        Audit.A2789.valMonomialSeq
            (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) I = -1 := by
      simpa using h10
    have hge :
        0 ≤ Audit.A2789.valMonomialSeq
            (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) I := by
      unfold Audit.A2789.valMonomialSeq
      apply le_csInf
      · obtain ⟨m, hm1, hmne⟩ := hSeq.2.2
        exact ⟨Audit.A2789.valMonomialIdeal _ (I m) / (m : ℝ), m, hm1, hmne, rfl⟩
      · rintro r ⟨m, hm1, hmne, rfl⟩
        apply div_nonneg _ (Nat.cast_nonneg m)
        unfold Audit.A2789.valMonomialIdeal
        apply le_csInf
        · have hex : ∃ f : MvPolynomial (Fin 2) ℚ, f ∈ I m ∧ f ≠ 0 := by
            by_contra hc
            push_neg at hc
            apply hmne
            rw [eq_bot_iff]
            intro x hx
            simp only [Ideal.mem_bot]
            simpa using hc x hx
          obtain ⟨f, hfI, hf0⟩ := hex
          exact ⟨Audit.A2789.valMonomialPoly _ f, f, ⟨hfI, hf0⟩, rfl⟩
        · rintro y ⟨f, ⟨-, hf0⟩, rfl⟩
          unfold Audit.A2789.valMonomialPoly
          apply le_csInf
          · obtain ⟨β, hβ⟩ := MvPolynomial.support_nonempty.mpr hf0
            exact ⟨Audit.A2789.innerProd (Audit.A2789.expToReal β) _, β,
              Finset.mem_coe.mpr hβ, rfl⟩
          · rintro z ⟨β, -, rfl⟩
            unfold Audit.A2789.innerProd Audit.A2789.expToReal
            apply Finset.sum_nonneg
            intro i _
            apply mul_nonneg (Nat.cast_nonneg _)
            by_cases hi : i = 0 <;> simp [hi]
    rw [h10'] at hge
    norm_num at hge
  · intro h1
    obtain ⟨hform, -, -, -⟩ := h1
    have h10 := hform 1 0 (by norm_num) (by norm_num)
    have hv :
        sInf {t : ℝ | ∃ p ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 1 ≤ (p.1 + 1) * p.2},
            t = 1 * p.1 + 0 * p.2} = 0 := by
      apply le_antisymm
      · apply csInf_le
        · refine ⟨0, ?_⟩
          rintro t ⟨p, hp, rfl⟩
          have hp1 : 0 ≤ p.1 := hp.1
          simpa using hp1
        · exact ⟨(0, 1), ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
      · apply le_csInf
        · exact ⟨0, (0, 1), ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
        · rintro t ⟨p, hp, rfl⟩
          have hp1 : 0 ≤ p.1 := hp.1
          simpa using hp1
    have hcontra : (0 : ℝ) = 2 * Real.sqrt (1 * 0) - 1 := hv.symm.trans h10
    norm_num at hcontra

end Sub.S2789s4

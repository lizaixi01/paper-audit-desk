import Mathlib
import Audit.A2514
import Audit.A2514s4

set_option autoImplicit false

namespace Sub.S2514s4

theorem solution : Audit.A2514.claim_4 ↔ Audit.A2514s4.claim_1 := by
  have hleft : ¬ Audit.A2514.claim_4 := Audit.A2514.refute_claim_4
  have hright : ¬ Audit.A2514s4.claim_1 := by
    intro h
    have hs0 : Real.sin (Real.pi / 3) ≠ 0 := by
      have hpos : 0 < Real.sin (Real.pi / 3) := by
        apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
      exact ne_of_gt hpos
    have hbell : ∀ xs : ℕ → ℝ, Audit.A2514s4.bellPol 1 1 xs = xs 0 := by
      intro xs
      unfold Audit.A2514s4.bellPol
      rw [Finset.sum_eq_single (fun _ => (1 : Fin 2))]
      · norm_num [Fin.sum_univ_one, Fin.prod_univ_one]
      · intro b _ hb
        have hb0 : (b 0).val ≠ 1 := by
          intro hval
          apply hb
          funext j
          have hj : j = 0 := by
            have hjlt := j.isLt
            apply Fin.ext
            show j.val = 0
            omega
          subst hj
          show b 0 = 1
          apply Fin.ext
          exact hval
        apply if_neg
        intro hcond
        apply hb0
        have h2 := hcond.2
        simpa [Fin.sum_univ_one] using h2
      · intro hnot
        simp at hnot
    have hL : Audit.A2514s4.bellPol 1 1 (Audit.A2514s4.bellArgsSin 1 1 (Real.pi / 3)) = -1 / 2 := by
      rw [hbell]
      norm_num [Audit.A2514s4.bellArgsSin, Real.cos_pi_div_three]
    have hR : Audit.A2514s4.bellRhsSin 1 1 (Real.pi / 3) = 1 / 2 := by
      norm_num [Audit.A2514s4.bellRhsSin, Audit.A2514s4.bellMidSin, Audit.A2514s4.inner6, Finset.sum_range_succ, Real.cos_pi_div_three, Real.cos_neg] <;> field_simp [hs0] <;> ring
    have e := (h.2.1 1 1 le_rfl le_rfl (Real.pi / 3)).2 hs0
    rw [hL, hR] at e
    norm_num at e
  exact ⟨fun h => absurd h hleft, fun h => absurd h hright⟩

end Sub.S2514s4

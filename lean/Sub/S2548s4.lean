import Mathlib
import Audit.A2548
import Audit.A2548s4

set_option autoImplicit false

namespace Sub.S2548s4

theorem solution : Audit.A2548.claim_4 ↔ Audit.A2548s4.claim_1 := by
  have hphi : ∀ p : ℕ, Audit.A2548.phi3 p = Audit.A2548s4.Phi3 p := by
    intro p
    unfold Audit.A2548.phi3 Audit.A2548s4.Phi3
    apply Finset.sum_congr rfl
    intro l _
    rw [Polynomial.X_pow_eq_monomial]
  have hgen : ∀ (p : ℕ) (s : ℕ → ZMod 2), Audit.A2548.seqPoly (2 * p ^ 2) s = Audit.A2548s4.genPoly p s := by
    intro p s
    unfold Audit.A2548.seqPoly Audit.A2548s4.genPoly
    apply Finset.sum_congr rfl
    intro n _
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  have hwt : ∀ (p : ℕ) (s : ℕ → ZMod 2) (j : ℕ), Audit.A2548s4.wtV p s j = Audit.A2548.wtV p s j := by
    intro p s j
    unfold Audit.A2548s4.wtV Audit.A2548.wtV
    rfl
  have general : ∀ (p : ℕ), 0 < p → ∀ (s : ℕ → ZMod 2), (Audit.A2548.phi3 p ∣ Audit.A2548.seqPoly (2 * p ^ 2) s) ↔ ∀ (j : ℕ), j < p → Audit.A2548.wtV p s j = 0 ∨ Audit.A2548.wtV p s j = p := by
    intro p hp0 s
    constructor
    · intro hdivS
      have hterm : Audit.A2548.phi3 p ∣ (Polynomial.X ^ (p ^ 2) - 1) * Audit.A2548.auxHighPoly p s :=
        dvd_mul_of_dvd_left (Audit.A2548.aux_phi3_dvd p) _
      have hfold_dvd : Audit.A2548.phi3 p ∣ Audit.A2548.auxFoldPoly p s := by
        obtain ⟨Q, hQ⟩ := hdivS
        obtain ⟨Q2, hQ2⟩ := hterm
        refine ⟨Q - Q2, ?_⟩
        calc Audit.A2548.auxFoldPoly p s =
              Audit.A2548.seqPoly (2 * p ^ 2) s -
                (Polynomial.X ^ (p ^ 2) - 1) * Audit.A2548.auxHighPoly p s := by
              rw [Audit.A2548.aux_seqPoly_eq hp0 s]
              abel
          _ = Audit.A2548.phi3 p * Q - Audit.A2548.phi3 p * Q2 := by rw [hQ, hQ2]
          _ = Audit.A2548.phi3 p * (Q - Q2) := by rw [mul_sub]
      obtain ⟨Q, hQ⟩ := hfold_dvd
      intro j hj
      by_cases hQ0 : Q = 0
      · left
        apply Audit.A2548.aux_wtV_eq_zero_of_forall
        intro l hl
        have hc := Audit.A2548.aux_coeff_fold s hj hl
        have hcoeff0 : (Audit.A2548.auxFoldPoly p s).coeff (j + l * p) = 0 := by
          rw [hQ, hQ0]
          simp
        rw [hcoeff0] at hc
        exact hc.symm
      · have hQdeg : Q.natDegree < p := by
          have hdeg : (Audit.A2548.auxFoldPoly p s).natDegree = (p - 1) * p + Q.natDegree := by
            rw [hQ, Polynomial.natDegree_mul (Audit.A2548.aux_phi3_ne_zero hp0) hQ0,
              Audit.A2548.aux_phi3_natDegree hp0]
          have hlt := Audit.A2548.aux_fold_natDegree_lt hp0 s
          have hde : (p - 1) * p + p = p ^ 2 := by
            have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp0
            calc (p - 1) * p + p = ((p - 1) + 1) * p := by ring
              _ = p * p := by rw [h1]
              _ = p ^ 2 := by rw [pow_two]
          omega
        have hFoldEq : Audit.A2548.auxFoldPoly p s =
            ∑ j' ∈ Finset.range p, ∑ l' ∈ Finset.range p,
              Polynomial.monomial (j' + l' * p) (Q.coeff j') := by
          calc Audit.A2548.auxFoldPoly p s = Audit.A2548.phi3 p * Q := hQ
            _ = Audit.A2548.phi3 p * (∑ j ∈ Finset.range p,
                  Polynomial.monomial j (Q.coeff j)) :=
                congrArg (fun T => Audit.A2548.phi3 p * T) (Audit.A2548.aux_poly_eq_sum_monomial hQdeg)
            _ = ∑ j' ∈ Finset.range p, ∑ l' ∈ Finset.range p,
                  Polynomial.monomial (j' + l' * p) (Q.coeff j') :=
                Audit.A2548.aux_phi_mul_sum _
        have hcc : ∀ l : ℕ, l < p →
            s (j + l * p) + s (j + p ^ 2 + l * p) = Q.coeff j := by
          intro l hl
          have hc1 := Audit.A2548.aux_coeff_fold s hj hl
          have hc2 : (∑ j' ∈ Finset.range p, ∑ l' ∈ Finset.range p,
              Polynomial.monomial (j' + l' * p) (Q.coeff j')).coeff (j + l * p) =
              Q.coeff j :=
            Audit.A2548.aux_coeff_double (fun j l => Q.coeff j) hj hl
          rw [hFoldEq] at hc1
          rw [← hc1]
          exact hc2
        rcases Audit.A2548.aux_zmod2_eq_zero_or_one (Q.coeff j) with h0 | h1
        · left
          apply Audit.A2548.aux_wtV_eq_zero_of_forall
          intro l hl
          rw [hcc l hl, h0]
        · right
          apply Audit.A2548.aux_wtV_eq_p_of_forall
          intro l hl
          rw [hcc l hl, h1]
          exact one_ne_zero
    · intro hwtv
      have hterm : Audit.A2548.phi3 p ∣ (Polynomial.X ^ (p ^ 2) - 1) * Audit.A2548.auxHighPoly p s :=
        dvd_mul_of_dvd_left (Audit.A2548.aux_phi3_dvd p) _
      have hcd : ∀ j : ℕ, j < p → ∀ l : ℕ, l < p →
          s (j + l * p) + s (j + p ^ 2 + l * p) =
            (if Audit.A2548.wtV p s j = p then (1 : ZMod 2) else 0) := by
        intro j hj l hl
        rcases hwtv j hj with h0 | hp_eq
        · have hne : Audit.A2548.wtV p s j ≠ p := by
            rw [h0]
            omega
          rw [if_neg hne]
          exact Audit.A2548.aux_forall_of_wtV_eq_zero s j h0 l hl
        · rw [if_pos hp_eq]
          have hne := Audit.A2548.aux_forall_of_wtV_eq_p s j hp_eq l hl
          rcases Audit.A2548.aux_zmod2_eq_zero_or_one
              (s (j + l * p) + s (j + p ^ 2 + l * p)) with hz | ho
          · exact absurd hz hne
          · exact ho
      have hfold_dvd : Audit.A2548.phi3 p ∣ Audit.A2548.auxFoldPoly p s := by
        refine ⟨∑ j ∈ Finset.range p, Polynomial.monomial j
          (if Audit.A2548.wtV p s j = p then (1 : ZMod 2) else 0), ?_⟩
        rw [Audit.A2548.aux_phi_mul_sum]
        unfold Audit.A2548.auxFoldPoly
        apply Finset.sum_congr rfl
        intro j hjmem
        apply Finset.sum_congr rfl
        intro l hlmem
        rw [Finset.mem_range] at hjmem hlmem
        rw [hcd j hjmem l hlmem]
      rw [Audit.A2548.aux_seqPoly_eq hp0 s]
      exact dvd_add hfold_dvd hterm
  constructor
  · intro _hclaim p hp hodd s
    rw [← hphi p, ← hgen p s]
    simp only [hwt]
    exact general p hp.pos s
  · intro _hclaim p hp h3 s
    exact general p hp.pos s

end Sub.S2548s4

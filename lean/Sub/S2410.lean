import Mathlib
import Audit.A1673

set_option autoImplicit false

namespace Sub.S2410

theorem solution : ¬ Audit.A1673.claim_9 := by
  intro h
  obtain ⟨I, hI_trans, hI_ass⟩ := (h 1 le_rfl ℚ).1 (∅ : Set (Finset (Fin 1))) (by simp) (by simp)
  rcases hI_trans with ⟨r, F, hr, hF_ne, rfl⟩
  have hF0 : ∀ i : Fin r, F i = ({0} : Finset (Fin 1)) := by
    intro i
    ext x
    obtain ⟨y, hy⟩ := hF_ne i
    have hx0 : x = 0 := Subsingleton.elim x 0
    have hy0 : y = 0 := Subsingleton.elim y 0
    subst hx0 hy0
    simp [hy]
  have hP_eq : Audit.A1673.monomPrime ℚ ({0} : Finset (Fin 1)) =
      Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)} := by
    unfold Audit.A1673.monomPrime
    refine congrArg Ideal.span ?_
    ext f
    simp [eq_comm]
  have hI_eq : (∏ i : Fin r, Audit.A1673.monomPrime ℚ (F i)) =
      Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ r} := by
    have hprod : (∏ i : Fin r, Audit.A1673.monomPrime ℚ (F i)) =
        ∏ _i : Fin r, Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)} := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hF0 i, hP_eq]
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Ideal.span_singleton_pow]
  have hker : RingHom.ker (MvPolynomial.eval (0 : Fin 1 → ℚ)) =
      Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)} := by
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      rw [← MvPolynomial.support_sum_monomial_coeff f]
      refine Ideal.sum_mem _ fun v hv => ?_
      have hv0 : v ≠ 0 := by
        intro hveq
        subst hveq
        have heval : MvPolynomial.eval (0 : Fin 1 → ℚ) f = f.coeff 0 := by
          rw [← MvPolynomial.support_sum_monomial_coeff f, map_sum, Finset.sum_eq_single 0]
          · simp
          · intro w _ hw0
            rw [MvPolynomial.eval_monomial, mul_eq_zero]
            right
            rw [Finsupp.prod]
            have hw0_pos : w 0 ≠ 0 := fun h0 =>
              hw0 (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact h0)
            have h0_supp : (0 : Fin 1) ∈ w.support := Finsupp.mem_support_iff.mpr hw0_pos
            refine Finset.prod_eq_zero h0_supp ?_
            simp [hw0_pos]
          · intro h0n; exact absurd hv h0n
        rw [hf] at heval
        exact MvPolynomial.mem_support_iff.mp hv heval.symm
      have hv_pos : 0 < v 0 := Nat.pos_of_ne_zero fun h0 =>
        hv0 (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact h0)
      have hv_split : v = Finsupp.single 0 1 + (v - Finsupp.single 0 1) := by
        apply Finsupp.ext
        intro i
        rw [Subsingleton.elim i 0]
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have hterm : MvPolynomial.monomial v (f.coeff v) =
          MvPolynomial.C (f.coeff v) * MvPolynomial.monomial (v - Finsupp.single 0 1) 1 *
            MvPolynomial.X 0 := by
        have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) =
            MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
          rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
          rw [Finsupp.prod_single_index (pow_zero (MvPolynomial.X 0)), pow_one]
        rw [hX, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
          add_comm (v - Finsupp.single 0 1), ← hv_split]
      rw [hterm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_le]
      rintro _ rfl
      simp [RingHom.mem_ker]
  let P : Ideal (MvPolynomial (Fin 1) ℚ) := Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)}
  have hP_prime : P.IsPrime := by
    dsimp only [P]
    rw [← hker]
    exact RingHom.ker_isPrime _
  let I : Ideal (MvPolynomial (Fin 1) ℚ) := ∏ i : Fin r, Audit.A1673.monomPrime ℚ (F i)
  have hmem : P ∈ Audit.A1673.assSet I := by
    rw [Audit.A1673.assSet, associatedPrimes, Set.mem_ofPred_eq, isAssociatedPrime_iff]
    refine ⟨hP_prime, Ideal.Quotient.mk I ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ (r - 1)), ?_⟩
    ext g
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    have hsmul : g • Ideal.Quotient.mk I ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ (r - 1)) =
        Ideal.Quotient.mk I (g * (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ (r - 1)) := rfl
    rw [hsmul, Ideal.Quotient.eq_zero_iff_mem]
    change g ∈ P ↔ g * (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ (r - 1) ∈ I
    dsimp only [P, I]
    rw [hI_eq, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    have hpow_eq : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ r =
        (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ (r - 1) * MvPolynomial.X 0 := by
      rw [← pow_succ, show r - 1 + 1 = r from by omega]
    rw [hpow_eq]
    have hpow_nz : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ (r - 1) ≠ 0 :=
      pow_ne_zero _ (MvPolynomial.X_ne_zero 0)
    rw [mul_comm g ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ (r - 1))]
    exact (mul_dvd_mul_iff_left hpow_nz).symm
  rw [hI_ass] at hmem
  simp at hmem

end Sub.S2410

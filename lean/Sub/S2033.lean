import Audit.A1673

set_option autoImplicit false

namespace Sub.S2033

theorem solution : ¬ Audit.A1673.claim_16 := by
  classical
  let P : Ideal (MvPolynomial (Fin 1) ℚ) := MvPolynomial.idealOfVars (Fin 1) ℚ
  have hprime : P.IsPrime := MvPolynomial.isPrime_idealOfVars _ _
  have hker : P = RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 1) ℚ →+* ℚ) := by
    ext f
    change f ∈ MvPolynomial.idealOfVars (Fin 1) ℚ ↔ _
    rw [← pow_one (MvPolynomial.idealOfVars (Fin 1) ℚ), MvPolynomial.mem_pow_idealOfVars_iff']
    simp [Finsupp.degree_eq_zero_iff, MvPolynomial.constantCoeff]
  have hmax : P.IsMaximal := by
    rw [hker]
    exact RingHom.ker_isMaximal_of_surjective _ (fun q => ⟨MvPolynomial.C q, by simp⟩)
  have hP : Audit.A1673.monomPrime ℚ (Finset.univ : Finset (Fin 1)) = P := by
    change Ideal.span (MvPolynomial.X '' (↑(Finset.univ : Finset (Fin 1)) : Set (Fin 1))) =
      Ideal.span (Set.range MvPolynomial.X)
    rw [Finset.coe_univ, Set.image_univ]
  have hI : Audit.A1673.veroneseIdeal ℚ 2 (fun _ : Fin 1 => 3) = P ^ 2 := by
    have hp : P = Ideal.span ({MvPolynomial.X (0 : Fin 1)} : Set (MvPolynomial (Fin 1) ℚ)) := by
      change Ideal.span (Set.range MvPolynomial.X) = _
      congr 1
      ext f
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        congr 1
        exact Subsingleton.elim _ _
      · intro hf
        exact ⟨0, hf.symm⟩
    rw [hp, Ideal.span_singleton_pow]
    apply congrArg Ideal.span
    ext f
    change (∃ u : Fin 1 → ℕ, (∀ i, u i ≤ 3) ∧ (∑ i, u i = 2) ∧
      f = Audit.A1673.monomOf ℚ u) ↔ f = MvPolynomial.X (0 : Fin 1) ^ 2
    simp only [Fin.sum_univ_one, Audit.A1673.monomOf, Fin.prod_univ_one]
    constructor
    · rintro ⟨u, hu, hd, rfl⟩
      rw [hd]
    · intro hf
      exact ⟨fun _ => 2, by decide, rfl, hf⟩
  have hass (k : ℕ) (hk : 1 ≤ k) :
      Audit.A1673.assSet ((Audit.A1673.veroneseIdeal ℚ 2 (fun _ : Fin 1 => 3)) ^ k) = {P} := by
    have hn : 2 * k ≠ 0 := by omega
    have hr : (P ^ (2 * k)).radical = P := by
      rw [Ideal.radical_pow P hn, hprime.radical]
    have hm : (P ^ (2 * k)).radical.IsMaximal := hr.symm ▸ hmax
    have hp := Ideal.isPrimary_of_isMaximal_radical hm
    rw [hI, ← pow_mul]
    exact (associatedPrimes.eq_singleton_of_isPrimary hp).trans (congrArg Singleton.singleton hr)
  have hinf : Audit.A1673.monomPrime ℚ (Finset.univ : Finset (Fin 1)) ∈
      Audit.A1673.assInf (Audit.A1673.veroneseIdeal ℚ 2 (fun _ : Fin 1 => 3)) := by
    refine ⟨1, by omega, ?_, ?_⟩
    · intro m hm
      rw [hass m hm, hass 1 (by omega)]
    · rw [hass 1 (by omega), hP]
      exact Set.mem_singleton P
  intro h
  have hc : Audit.A1673.cond8 2 (fun _ : Fin 1 => 3) := by
    norm_num [Audit.A1673.cond8, Fin.sum_univ_one]
  have ht := (h 1 2 ℚ (fun _ => 3) Finset.univ (by omega) hc hinf).1.1.1
  norm_num [Fin.sum_univ_one] at ht

end Sub.S2033

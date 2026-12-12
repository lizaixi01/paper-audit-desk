import Mathlib
import Audit.A2185
import Audit.A2185s9

set_option autoImplicit false

namespace Sub.S2185s9

theorem solution : Audit.A2185.claim_9 ↔ Audit.A2185s9.claim_1 := by
  have h9 : ¬ Audit.A2185.claim_9 := by
    intro h
    unfold Audit.A2185.claim_9 at h
    obtain ⟨I, htrans, hass⟩ := (h 1 (by omega) ℚ).1 ∅ (by simp) (by
      intro A hA
      simp at hA)
    unfold Audit.A2185.isTransversal at htrans
    obtain ⟨r, F, hr, _hF, hIeq⟩ := htrans
    have hfactor : Audit.A2185.monomPrime ℚ (F ⟨0, hr⟩) ≠ ⊤ := by
      intro htop
      have h1mem : (1 : MvPolynomial (Fin 1) ℚ) ∈
          Audit.A2185.monomPrime ℚ (F ⟨0, hr⟩) := by
        rw [htop]
        exact Submodule.mem_top
      have hle : Audit.A2185.monomPrime ℚ (F ⟨0, hr⟩) ≤
          RingHom.ker (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℚ))) := by
        unfold Audit.A2185.monomPrime Audit.A2185.monomPrimeOn
        rw [Ideal.span_le]
        rintro y ⟨j, _, rfl⟩
        simp
      have h1ker := hle h1mem
      simp at h1ker
    have hprodle : (∏ i : Fin r, Audit.A2185.monomPrime ℚ (F i)) ≤
        Audit.A2185.monomPrime ℚ (F ⟨0, hr⟩) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => Audit.A2185.monomPrime ℚ (F i)) (Finset.mem_univ ⟨0, hr⟩)]
      exact Ideal.mul_le_left
    have hIne : I ≠ ⊤ := by
      rw [hIeq]
      intro htop
      apply hfactor
      rw [Ideal.eq_top_iff_one]
      apply hprodle
      rw [htop]
      exact Submodule.mem_top
    haveI : Nontrivial (MvPolynomial (Fin 1) ℚ ⧸ I) := by
      refine ⟨⟨1, 0, ?_⟩⟩
      intro h10
      apply hIne
      rw [Ideal.eq_top_iff_one]
      have hmk : Ideal.Quotient.mk I (1 : MvPolynomial (Fin 1) ℚ) =
          Ideal.Quotient.mk I 0 := by
        simpa using h10
      rw [Ideal.Quotient.eq] at hmk
      simpa using hmk
    have hne : (Audit.A2185.assSet I).Nonempty := by
      unfold Audit.A2185.assSet
      first
        | exact associatedPrimes_nonempty
        | exact associatedPrimes_nonempty_iff.mpr inferInstance
        | exact?
    have hassempty : Audit.A2185.assSet I = ∅ := by
      rw [hass]
      simp
    obtain ⟨P, hP⟩ := hne
    rw [hassempty] at hP
    simp at hP
  have hs9 : ¬ Audit.A2185s9.claim_1 := by
    intro h
    unfold Audit.A2185s9.claim_1 at h
    obtain ⟨I, hI, _hass⟩ := (h 0 ℚ ∅ (by simp) (by
      intro A hA
      simp at hA)).1
    unfold Audit.A2185s9.IsTransversalPolymatroidalIdeal at hI
    obtain ⟨r, F, hr, hF, _hIeq⟩ := hI
    have hi := hF ⟨0, hr⟩
    obtain ⟨x, _hx⟩ := Finset.nonempty_iff_ne_empty.mpr hi
    exact absurd x.isLt (Nat.not_lt_zero _)
  exact ⟨fun h => absurd h h9, fun h => absurd h hs9⟩

end Sub.S2185s9

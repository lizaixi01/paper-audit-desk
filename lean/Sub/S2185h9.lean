import Mathlib
import Audit.A2185

set_option autoImplicit false

namespace Sub.S2185h9

theorem solution : ¬ Audit.A2185.claim_9 := by
  intro h
  obtain ⟨hExist, _⟩ := h 1 (le_refl 1) ℚ
  obtain ⟨I, hItrans, hass⟩ := hExist ∅ (by simp) (by intro A hA; simp at hA)
  simp only [Set.image_empty] at hass
  obtain ⟨r, F, hr, hFne, hIeq⟩ := hItrans
  set i0 : Fin r := ⟨0, hr⟩ with hi0
  have hle : (∏ i : Fin r, Audit.A2185.monomPrime ℚ (F i)) ≤ Audit.A2185.monomPrime ℚ (F i0) := by
    first
      | (rw [← Finset.mul_prod_erase Finset.univ (fun i => Audit.A2185.monomPrime ℚ (F i)) (Finset.mem_univ i0)]; exact Ideal.mul_le_left)
      | (rw [← Finset.mul_prod_erase (s := Finset.univ) (f := fun i => Audit.A2185.monomPrime ℚ (F i)) (Finset.mem_univ i0)]; exact Ideal.mul_le_left)
      | exact?
  have hker : Audit.A2185.monomPrime ℚ (F i0) ≤ RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id ℚ) (fun _ => (0 : ℚ))) := by
    unfold Audit.A2185.monomPrime Audit.A2185.monomPrimeOn
    rw [Ideal.span_le]
    rintro y ⟨i, -, rfl⟩
    simp
  have h1ker : (1 : MvPolynomial (Fin 1) ℚ) ∉ Audit.A2185.monomPrime ℚ (F i0) := by
    intro h1
    have h2 := hker h1
    simp at h2
  have h1I : (1 : MvPolynomial (Fin 1) ℚ) ∉ I := by
    rw [hIeq]
    intro h1
    exact h1ker (hle h1)
  have hne : I ≠ ⊤ := by
    intro htop
    apply h1I
    rw [htop]
    simp
  haveI : Nontrivial (MvPolynomial (Fin 1) ℚ ⧸ I) := by
    first
      | exact Ideal.Quotient.nontrivial_iff_ne_top.mpr hne
      | exact Ideal.Quotient.nontrivial_iff.mpr hne
      | (refine ⟨⟨1, 0, ?_⟩⟩; intro hh; apply h1I; simpa [Ideal.Quotient.eq] using hh)
      | (refine ⟨⟨1, 0, ?_⟩⟩; intro hh; apply h1I; simpa [Ideal.Quotient.mk_eq_mk_iff_sub_mem] using hh)
      | exact?
  have hnonempty : (Audit.A2185.assSet I).Nonempty := by
    unfold Audit.A2185.assSet
    first
      | exact associatedPrimes_nonempty _ _
      | exact Module.associatedPrimes_nonempty _ _
      | exact associatedPrimes_nonempty_of_isNoetherian _ _
      | exact Module.nonempty_associatedPrimes _ _
      | exact associatedPrimes_nonempty
      | exact Module.associatedPrimes_nonempty
      | exact?
  obtain ⟨p, hp⟩ := hnonempty
  rw [hass] at hp
  simp at hp

end Sub.S2185h9

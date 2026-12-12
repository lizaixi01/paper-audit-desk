import Mathlib
import Audit.A1673
import Audit.A1673s9

set_option autoImplicit false

namespace Sub.S1673s9

theorem solution : Audit.A1673.claim_9 ↔ Audit.A1673s9.claim_1 := by
  constructor
  · intro hA
    exfalso
    have h := (hA 1 (by norm_num) ℚ).1 (∅ : Set (Finset (Fin 1))) (by simp) (by simp)
    obtain ⟨I, hItrans, hass⟩ := h
    obtain ⟨r, F, hr, hF, hIeq⟩ := hItrans
    have hle : I ≤ Audit.A1673.monomPrime ℚ (F ⟨0, hr⟩) := by
      rw [hIeq]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => Audit.A1673.monomPrime ℚ (F i)) (Finset.mem_univ ⟨0, hr⟩)]
      exact Ideal.mul_le_left
    have h1notP : (1 : MvPolynomial (Fin 1) ℚ) ∉
        Audit.A1673.monomPrime ℚ (F ⟨0, hr⟩) := by
      intro h1
      have hleker : Audit.A1673.monomPrime ℚ (F ⟨0, hr⟩) ≤
          RingHom.ker (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℚ))) := by
        unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
        rw [Ideal.span_le]
        rintro _ ⟨j, hj, rfl⟩
        simp
      have hker := hleker h1
      simp at hker
    have h1notI : (1 : MvPolynomial (Fin 1) ℚ) ∉ I :=
      fun h1 => h1notP (hle h1)
    have hne1 : (1 : MvPolynomial (Fin 1) ℚ ⧸ I) ≠ 0 := by
      intro hzero
      apply h1notI
      have hmk : Ideal.Quotient.mk I (1 : MvPolynomial (Fin 1) ℚ) = 0 := by
        simpa using hzero
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
    haveI : Nontrivial (MvPolynomial (Fin 1) ℚ ⧸ I) := ⟨⟨1, 0, hne1⟩⟩
    have hne : (Audit.A1673.assSet I).Nonempty := by
      unfold Audit.A1673.assSet
      first
        | exact associatedPrimes_nonempty _ _
        | exact associatedPrimes_nonempty
        | exact?
    obtain ⟨P, hP⟩ := hne
    rw [hass] at hP
    simp at hP
  · intro hS
    exfalso
    have h := hS 0 (ULift ℚ) (∅ : Set (Finset (Fin 0))) (by simp) (by simp)
    obtain ⟨⟨I, hItrans, hassI⟩, hclosed⟩ := h
    obtain ⟨r, F, hr, hF, hIeq⟩ := hItrans
    have hFi := hF ⟨0, hr⟩
    obtain ⟨x, _hx⟩ := Finset.nonempty_iff_ne_empty.mpr hFi
    have hx := x.isLt
    omega

end Sub.S1673s9

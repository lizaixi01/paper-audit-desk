import Mathlib
import Audit.A1634

set_option autoImplicit false

namespace Sub.S2274

open Polynomial

/-- If every irreducible factor of F has zero X^1 coefficient, then so does F. -/
private lemma coeff_one_eq_zero_of_forall_irreducible {K : Type*} [Field K] :
    ∀ n : ℕ, ∀ F : K[X], F.natDegree ≤ n →
      (∀ g : K[X], Irreducible g → g ∣ F → g.coeff 1 = 0) → F.coeff 1 = 0 := by
  intro n
  induction n with
  | zero =>
      intro F hdeg _
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | succ n ih =>
      intro F hdeg H
      by_cases hF0 : F.natDegree = 0
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      obtain ⟨g, hgirr, hgF⟩ :=
        Polynomial.exists_irreducible_of_natDegree_pos (Nat.pos_of_ne_zero hF0)
      obtain ⟨h, rfl⟩ := hgF
      have hg1 : g.coeff 1 = 0 := H g hgirr (dvd_mul_right g h)
      have hne : g * h ≠ 0 := by
        intro hz
        exact hF0 (by rw [hz]; simp)
      have hgpos : 0 < g.natDegree := Irreducible.natDegree_pos hgirr
      have hdegh : h.natDegree ≤ n := by
        have hmul := natDegree_mul hgirr.ne_zero (right_ne_zero_of_mul hne)
        omega
      have hh1 : h.coeff 1 = 0 :=
        ih h hdegh (fun g' hg' hdvd' => H g' hg' (hdvd'.trans (dvd_mul_left h g)))
      have hcoeff : (g * h).coeff 1 = g.coeff 0 * h.coeff 1 + g.coeff 1 * h.coeff 0 := by
        rw [coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g.coeff i * h.coeff j) 1]
        simp [Finset.sum_range_succ]
      rw [hcoeff, hg1, hh1]
      simp

/-- Two monic polynomials of the same degree, one dividing the other, are equal. -/
private lemma eq_of_monic_of_dvd_of_natDegree_eq {K : Type*} [Field K] {P Q : K[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hdvd : P ∣ Q) (hdeg : P.natDegree = Q.natDegree) :
    P = Q := by
  obtain ⟨r, hr⟩ := hdvd
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hQ.ne_zero)
  have hdegr : r.natDegree = 0 := by
    have hmul := natDegree_mul hP.ne_zero hr0
    rw [← hr] at hmul
    omega
  have hrC : r = C (r.coeff 0) := eq_C_of_natDegree_eq_zero hdegr
  have hcoeff : r.coeff 0 = 1 := by
    have hlead : (P * r).leadingCoeff = 1 := by rw [← hr]; exact hQ
    rw [leadingCoeff_mul, hP, hrC] at hlead
    simpa using hlead
  have hr1 : r = 1 := by rw [hrC, hcoeff]; simp
  rw [hr, hr1, mul_one]

/-- The characteristic of a finite field of cardinality r^e (r prime) is r. -/
private lemma ringChar_eq_of_card {K : Type*} [Field K] [Fintype K] {r e : ℕ}
    (hr : r.Prime) (he : 1 ≤ e) (hcard : Nat.card K = r ^ e) : ringChar K = r := by
  obtain ⟨n, hpc, hcard2⟩ := FiniteField.card K (ringChar K)
  have hcard3 : Fintype.card K = r ^ e := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  rw [hcard3] at hcard2
  have hdvd : ringChar K ∣ r ^ e := by
    rw [hcard2]
    exact dvd_pow_self (ringChar K) (by exact_mod_cast n.pos.ne')
  have hdvd1 : ringChar K ∣ r := hpc.dvd_of_dvd_pow hdvd
  exact (Nat.prime_dvd_prime_iff_eq hpc hr).mp hdvd1

/-- Primes different from the characteristic are nonzero in K. -/
private lemma natCast_ne_zero_of_prime_ne_of_card {K : Type*} [Field K] [Fintype K]
    {r e ℓ : ℕ} (hr : r.Prime) (he : 1 ≤ e) (hcard : Nat.card K = r ^ e)
    (hℓ : ℓ.Prime) (hℓr : ℓ ≠ r) : (ℓ : K) ≠ 0 := by
  intro hzero
  have hdvd : ringChar K ∣ ℓ := (ringChar.spec (R := K) ℓ).mp hzero
  rw [ringChar_eq_of_card hr he hcard] at hdvd
  exact hℓr ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp hdvd).symm

/-- Key necessity step: for odd prime p different from the characteristic,
3-sparsity of X^p - 1 forces p ∣ q^2 - 1, where q = #K. -/
private lemma dvd_card_sq_sub_one_of_sparse {K : Type*} [Field K] [Fintype K] {r e p : ℕ}
    (hr : r.Prime) (hrodd : Odd r) (he : 1 ≤ e) (hcard : Nat.card K = r ^ e)
    (hp : p.Prime) (hpodd : Odd p) (hpr : p ≠ r)
    (hsparse : Audit.A1634.sparsePred K p) :
    p ∣ (Nat.card K) ^ 2 - 1 := by
  by_contra hdvd
  have h2r : r ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ Odd (2 : ℕ)) hrodd
  have hpK : (p : K) ≠ 0 :=
    natCast_ne_zero_of_prime_ne_of_card hr he hcard hp hpr
  have h2K : (2 : K) ≠ 0 := by
    have h := natCast_ne_zero_of_prime_ne_of_card hr he hcard Nat.prime_two
      (fun h2 => h2r h2.symm)
    simpa using h
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2le : 2 ≤ p := hp.two_le
  have hcoeffΦ : (cyclotomic p K).coeff 1 = 1 := by
    rw [cyclotomic_prime]
    simp [show 1 < p by omega]
  obtain ⟨g0, hg0irr, hg0dvd, hg0coeff⟩ :
      ∃ g : K[X], Irreducible g ∧ g ∣ cyclotomic p K ∧ g.coeff 1 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h0 := coeff_one_eq_zero_of_forall_irreducible (cyclotomic p K).natDegree
      (cyclotomic p K) le_rfl hcon
    rw [hcoeffΦ] at h0
    exact one_ne_zero h0
  set c := g0.leadingCoeff with hcdef
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hg0irr.ne_zero
  set g := g0 * C c⁻¹ with hgdef
  have hgmonic : g.Monic := monic_mul_leadingCoeff_inv hg0irr.ne_zero
  have hgirr : Irreducible g := by
    have hu : IsUnit (C c⁻¹ : K[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc0))
    rw [hgdef]
    exact (associated_mul_unit_right g0 (C c⁻¹) hu).irreducible_iff.mp hg0irr
  have hgΦ : g ∣ cyclotomic p K := by
    apply dvd_trans _ hg0dvd
    refine ⟨C c, ?_⟩
    rw [hgdef, mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, mul_one]
  have hΦdvdX : cyclotomic p K ∣ (X ^ p - 1 : K[X]) :=
    ⟨X - 1, (cyclotomic_prime_mul_X_sub_one K p).symm⟩
  have hgdvdX : g ∣ (X ^ p - 1 : K[X]) := dvd_trans hgΦ hΦdvdX
  obtain ⟨hX, hhX⟩ := hgdvdX
  have ha0 : g.coeff 1 ≠ 0 := by
    rw [hgdef, coeff_mul_C]
    exact mul_ne_zero hg0coeff (inv_ne_zero hc0)
  have hb0 : g.coeff 0 ≠ 0 := by
    intro hb
    have h0 := congrArg (fun P : K[X] => P.coeff 0) hhX
    simp [coeff_sub, coeff_X_pow, show (0 : ℕ) ≠ p by omega, hb] at h0
  have htpos : 0 < g.natDegree := Irreducible.natDegree_pos hgirr
  obtain ⟨ξ, hξroot⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) g
    (degree_pos_of_irreducible hgirr).ne'
  have hintξ : IsIntegral K ξ := ⟨g, hgmonic, hξroot⟩
  have hξp : ξ ^ p = 1 := by
    have h := congrArg (aeval ξ) hhX
    simp only [map_mul, hξroot, zero_mul] at h
    simp only [map_sub, map_pow, aeval_X, aeval_one] at h
    exact sub_eq_zero.mp h
  have hξΦ : aeval ξ (cyclotomic p K) = 0 := by
    obtain ⟨h, hh⟩ := hgΦ
    have h1 := congrArg (aeval ξ) hh
    simp only [map_mul, hξroot, zero_mul] at h1
    exact h1
  have hξne1 : ξ ≠ 1 := by
    intro h1
    rw [h1] at hξΦ
    have h1eq : aeval (1 : AlgebraicClosure K) (cyclotomic p K) =
        algebraMap K (AlgebraicClosure K) (p : K) := by
      rw [aeval_def, eval₂_at_one]
      simp [eval_one_cyclotomic_prime]
    rw [h1eq] at hξΦ
    exact hpK (FaithfulSMul.algebraMap_injective K (AlgebraicClosure K)
      (by simpa using hξΦ))
  have hξne0 : ξ ≠ 0 := by
    intro h0
    rw [h0] at hξroot
    rw [aeval_def, eval₂_at_zero] at hξroot
    exact hb0 (FaithfulSMul.algebraMap_injective K (AlgebraicClosure K)
      (by simpa using hξroot))
  set uξ : (AlgebraicClosure K)ˣ := Units.mk0 ξ hξne0 with huξdef
  have huξpow : uξ ^ p = 1 := by
    apply Units.ext
    simp [huξdef, hξp]
  have huξne : uξ ≠ 1 := by
    intro h
    apply hξne1
    have h1 := congrArg Units.val h
    simpa [huξdef] using h1
  have hordξ : orderOf uξ = p := orderOf_eq_prime huξpow huξne
  have hminξ : minpoly K ξ = g := by
    obtain ⟨q, hq⟩ := minpoly.dvd K ξ hξroot
    have hqunit : IsUnit q := by
      rw [hq] at hgirr
      rcases hgirr.isUnit_or_isUnit rfl with h1 | h1
      · exact absurd h1 (minpoly.not_isUnit K ξ)
      · exact h1
    obtain ⟨u, hu⟩ := hqunit
    have hassoc : Associated (minpoly K ξ) g := by
      refine ⟨u, ?_⟩
      rw [hq, ← hu]
    exact eq_of_monic_of_associated (minpoly.monic hintξ) hgmonic hassoc
  have hfinξ : Module.finrank K (IntermediateField.adjoin K {ξ}) = g.natDegree := by
    rw [IntermediateField.adjoin.finrank hintξ, hminξ]
  have hdvdQt : p ∣ (Nat.card K) ^ g.natDegree - 1 := by
    haveI : Module.Finite K (IntermediateField.adjoin K {ξ}) :=
      IntermediateField.adjoin.finiteDimensional hintξ
    have hξmem : ξ ∈ IntermediateField.adjoin K {ξ} :=
      IntermediateField.subset_adjoin K {ξ} (Set.mem_singleton ξ)
    have hξL0 : (⟨ξ, hξmem⟩ : IntermediateField.adjoin K {ξ}) ≠ 0 := by
      intro h
      apply hξne0
      have h1 := congrArg Subtype.val h
      simpa using h1
    have hξLpow : (⟨ξ, hξmem⟩ : IntermediateField.adjoin K {ξ}) ^ p = 1 := by
      apply Subtype.ext
      simp [hξp]
    have hξLne : (⟨ξ, hξmem⟩ : IntermediateField.adjoin K {ξ}) ≠ 1 := by
      intro h
      apply hξne1
      have h1 := congrArg Subtype.val h
      simpa using h1
    have hordL : orderOf (Units.mk0 (⟨ξ, hξmem⟩ : IntermediateField.adjoin K {ξ}) hξL0) = p := by
      apply orderOf_eq_prime
      · apply Units.ext
        simp [hξLpow]
      · intro h
        apply hξLne
        have h1 := congrArg Units.val h
        simpa using h1
    have h1 : p ∣ Nat.card (IntermediateField.adjoin K {ξ}) - 1 := by
      have h2 := orderOf_dvd_natCard
        (Units.mk0 (⟨ξ, hξmem⟩ : IntermediateField.adjoin K {ξ}) hξL0)
      rw [hordL, Nat.card_units] at h2
      exact h2
    have hcardL : Nat.card (IntermediateField.adjoin K {ξ}) =
        (Nat.card K) ^ g.natDegree := by
      have h := Module.natCard_eq_pow_finrank (K := K)
        (V := IntermediateField.adjoin K {ξ})
      rw [hfinξ] at h
      exact h
    rwa [hcardL] at h1
  have ht3 : 3 ≤ g.natDegree := by
    by_contra hlt
    push_neg at hlt
    have hcases : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
    have hdvd2 : (Nat.card K) ^ g.natDegree - 1 ∣ (Nat.card K) ^ 2 - 1 := by
      rcases hcases with h1 | h1
      · rw [h1]
        obtain ⟨n, hn⟩ : ∃ n : ℕ, Nat.card K = n + 1 :=
          ⟨Nat.card K - 1, by have := Nat.card_pos (α := K); omega⟩
        refine ⟨n + 2, ?_⟩
        rw [hn]
        have e1 : (n + 1) ^ 2 - 1 = n * (n + 2) := by
          have hrw : (n + 1) ^ 2 = n * (n + 2) + 1 := by ring
          omega
        rw [e1, pow_one]
        simp
      · rw [h1]
    exact hdvd (dvd_trans hdvdQt hdvd2)
  have hsupp01t : ({0, 1, g.natDegree} : Finset ℕ) ⊆ g.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_support_iff.mpr hb0
    · exact mem_support_iff.mpr ha0
    · exact mem_support_iff.mpr (by
        have h1 : g.coeff g.natDegree = 1 := by
          rw [← leadingCoeff, hgmonic]
        rw [h1]
        exact one_ne_zero)
  have hsupcard : g.support.card ≤ 3 := by
    rcases hsparse g hgirr (dvd_trans hgΦ hΦdvdX) with h | h <;> omega
  have hcard01t : ({0, 1, g.natDegree} : Finset ℕ).card = 3 := by
    have ht1 : g.natDegree ≠ 1 := by omega
    have ht0 : g.natDegree ≠ 0 := by omega
    simp [Finset.card_insert_of_notMem, ht0, ht1, Ne.symm ht0, Ne.symm ht1]
  have hsuppeq : g.support = {0, 1, g.natDegree} :=
    (Finset.eq_of_subset_of_card_le hsupp01t (by rw [hcard01t]; exact hsupcard)).symm
  have hgeq : g = X ^ g.natDegree + C (g.coeff 1) * X + C (g.coeff 0) := by
    ext n
    by_cases hnt : n = g.natDegree
    · subst hnt
      have h1 : g.coeff g.natDegree = 1 := by rw [← leadingCoeff, hgmonic]
      rw [h1]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      simp [show g.natDegree ≠ 1 by omega, show (1 : ℕ) ≠ g.natDegree by omega,
        show g.natDegree ≠ 0 by omega, show (0 : ℕ) ≠ g.natDegree by omega]
    · by_cases hn1 : n = 1
      · subst hn1
        simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        simp [show (1 : ℕ) ≠ g.natDegree by omega, show (1 : ℕ) ≠ 0 by omega]
      · by_cases hn0 : n = 0
        · subst hn0
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
          simp [show (0 : ℕ) ≠ g.natDegree by omega]
        · have hc0 : g.coeff n = 0 := by
            by_contra hc
            have hmem : n ∈ g.support := mem_support_iff.mpr hc
            rw [hsuppeq] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · exact hn0 h
            · exact hn1 h
            · exact hnt h
          rw [hc0]
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
          simp [hnt, hn1, hn0, show (1 : ℕ) ≠ n by omega]
  have hξeq : ξ ^ g.natDegree +
      algebraMap K (AlgebraicClosure K) (g.coeff 1) * ξ +
      algebraMap K (AlgebraicClosure K) (g.coeff 0) = 0 := by
    have h := hξroot
    rw [hgeq] at h
    simpa [map_add, map_mul, map_pow, aeval_X, aeval_C] using h
  set η := ξ ^ 2 with hηdef
  have hintη : IsIntegral K η := by
    rw [hηdef]
    exact hintξ.pow 2
  obtain ⟨k, hkp⟩ := hpodd
  have hξ_of_η : ξ = η ^ (k + 1) := by
    rw [hηdef, ← pow_mul]
    have e : 2 * (k + 1) = p + 1 := by omega
    rw [e, pow_add, hξp, pow_one, one_mul]
  have hadjη : IntermediateField.adjoin K {η} = IntermediateField.adjoin K {ξ} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [hηdef]
      exact pow_mem (IntermediateField.subset_adjoin K {ξ} (Set.mem_singleton ξ)) 2
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [hξ_of_η]
      exact pow_mem (IntermediateField.subset_adjoin K {η} (Set.mem_singleton η)) (k + 1)
  have hminηdeg : (minpoly K η).natDegree = g.natDegree := by
    have h1 := IntermediateField.adjoin.finrank hintη
    rw [hadjη] at h1
    rw [← h1]
    exact hfinξ
  have hηp : η ^ p = 1 := by
    rw [hηdef, ← pow_mul, mul_comm 2 p, pow_mul, hξp, one_pow]
  have hηne1 : η ≠ 1 := by
    intro hη1
    have hdvd2 : orderOf uξ ∣ 2 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      apply Units.ext
      have hξ2 : ξ ^ 2 = 1 := by rw [← hηdef]; exact hη1
      simpa [huξdef] using hξ2
    rw [hordξ] at hdvd2
    have hp2eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd2
    omega
  have hΦη : aeval η (cyclotomic p K) = 0 := by
    have h := congrArg (aeval η) (cyclotomic_prime_mul_X_sub_one K p)
    simp only [map_mul, map_sub, map_pow, aeval_X, aeval_one, hηp, sub_self] at h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact h1
    · exfalso
      exact hηne1 (sub_eq_zero.mp h1)
  rcases Nat.even_or_odd g.natDegree with htev | htod
  · obtain ⟨s, hs⟩ := htev
    have hts : g.natDegree = 2 * s := by omega
    have hs2 : 2 ≤ s := by omega
    set G : K[X] := X ^ g.natDegree + C (2 * g.coeff 0) * X ^ s +
      C (-(g.coeff 1) ^ 2) * X ^ 1 + C ((g.coeff 0) ^ 2) with hGdef
    have hGcoefft : G.coeff g.natDegree = 1 := by
      simp only [hGdef, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
      simp [show g.natDegree ≠ s by omega, show g.natDegree ≠ 1 by omega,
        show g.natDegree ≠ 0 by omega]
    have hGdeg : G.natDegree = g.natDegree := by
      apply le_antisymm
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro n hn
        simp only [hGdef, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
        simp [show n ≠ g.natDegree by omega, show n ≠ s by omega,
          show n ≠ 1 by omega, show n ≠ 0 by omega]
      · exact le_natDegree_of_ne_zero (by rw [hGcoefft]; exact one_ne_zero)
    have hGmonic : G.Monic := by
      show G.leadingCoeff = 1
      rw [leadingCoeff, hGdeg]
      exact hGcoefft
    have hGcoeffs : G.coeff s = 2 * g.coeff 0 ∧ G.coeff 1 = -((g.coeff 1) ^ 2) ∧
        G.coeff 0 = (g.coeff 0) ^ 2 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [hGdef, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C] <;>
        simp [show s ≠ g.natDegree by omega, show s ≠ 1 by omega, show s ≠ 0 by omega,
          show (1 : ℕ) ≠ g.natDegree by omega, show (1 : ℕ) ≠ s by omega,
          show (1 : ℕ) ≠ 0 by omega,
          show (0 : ℕ) ≠ g.natDegree by omega, show (0 : ℕ) ≠ s by omega,
          show (0 : ℕ) ≠ 1 by omega]
    have hGcard4 : 4 ≤ G.support.card := by
      have hsub : ({0, 1, s, g.natDegree} : Finset ℕ) ⊆ G.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact mem_support_iff.mpr (by rw [hGcoeffs.2.2]; exact pow_ne_zero 2 hb0)
        · exact mem_support_iff.mpr (by
            rw [hGcoeffs.2.1]; exact neg_ne_zero.mpr (pow_ne_zero 2 ha0))
        · exact mem_support_iff.mpr (by
            rw [hGcoeffs.1]; exact mul_ne_zero h2K hb0)
        · exact mem_support_iff.mpr (by rw [hGcoefft]; exact one_ne_zero)
      have hcardset : ({0, 1, s, g.natDegree} : Finset ℕ).card = 4 :=
        Finset.card_eq_four.mpr ⟨0, 1, s, g.natDegree, by omega, by omega, by omega,
          by omega, by omega, by omega, rfl⟩
      calc 4 = ({0, 1, s, g.natDegree} : Finset ℕ).card := hcardset.symm
        _ ≤ G.support.card := Finset.card_le_card hsub
    have hGroot : aeval η G = 0 := by
      have hfac : aeval η G =
          (ξ ^ g.natDegree +
            algebraMap K (AlgebraicClosure K) (g.coeff 1) * ξ +
            algebraMap K (AlgebraicClosure K) (g.coeff 0)) *
          (ξ ^ g.natDegree -
            algebraMap K (AlgebraicClosure K) (g.coeff 1) * ξ +
            algebraMap K (AlgebraicClosure K) (g.coeff 0)) := by
        rw [hGdef]
        simp only [map_add, map_mul, map_pow, map_neg, aeval_X, aeval_C, pow_one]
        rw [hηdef]
        have e1 : (ξ ^ 2) ^ g.natDegree = (ξ ^ g.natDegree) ^ 2 := by
          rw [← pow_mul, ← pow_mul, mul_comm]
        have e2 : (ξ ^ 2) ^ s = ξ ^ g.natDegree := by
          rw [← pow_mul, hts]
        rw [e1, e2]
        simp only [map_mul, map_pow, map_neg, map_ofNat]
        ring
      rw [hfac, hξeq, zero_mul]
    have hminηeqG : minpoly K η = G :=
      eq_of_monic_of_dvd_of_natDegree_eq (minpoly.monic hintη) hGmonic
        (minpoly.dvd K η hGroot) (by rw [hminηdeg, hGdeg])
    have hsuppη := hsparse (minpoly K η) (minpoly.irreducible hintη)
      (dvd_trans (minpoly.dvd K η hΦη) hΦdvdX)
    rw [hminηeqG] at hsuppη
    rcases hsuppη with h | h <;> omega
  · obtain ⟨s, hs⟩ := htod
    have ht2s : g.natDegree = 2 * s + 1 := hs
    have hs1 : 1 ≤ s := by omega
    set G : K[X] := X ^ g.natDegree + C (2 * g.coeff 1) * X ^ (s + 1) +
      C ((g.coeff 1) ^ 2) * X ^ 1 + C (-(g.coeff 0) ^ 2) with hGdef
    have hGcoefft : G.coeff g.natDegree = 1 := by
      simp only [hGdef, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
      simp [show g.natDegree ≠ s + 1 by omega, show g.natDegree ≠ 1 by omega,
        show g.natDegree ≠ 0 by omega]
    have hGdeg : G.natDegree = g.natDegree := by
      apply le_antisymm
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro n hn
        simp only [hGdef, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
        simp [show n ≠ g.natDegree by omega, show n ≠ s + 1 by omega,
          show n ≠ 1 by omega, show n ≠ 0 by omega]
      · exact le_natDegree_of_ne_zero (by rw [hGcoefft]; exact one_ne_zero)
    have hGmonic : G.Monic := by
      show G.leadingCoeff = 1
      rw [leadingCoeff, hGdeg]
      exact hGcoefft
    have hGcoeffs : G.coeff (s + 1) = 2 * g.coeff 1 ∧ G.coeff 1 = (g.coeff 1) ^ 2 ∧
        G.coeff 0 = -((g.coeff 0) ^ 2) := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [hGdef, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C] <;>
        simp [show s + 1 ≠ g.natDegree by omega, show s + 1 ≠ 1 by omega,
          show s + 1 ≠ 0 by omega,
          show (1 : ℕ) ≠ g.natDegree by omega, show (1 : ℕ) ≠ s + 1 by omega,
          show (1 : ℕ) ≠ 0 by omega,
          show (0 : ℕ) ≠ g.natDegree by omega, show (0 : ℕ) ≠ s + 1 by omega,
          show (0 : ℕ) ≠ 1 by omega] <;>
        (try intro hs0) <;> (try exact absurd hs0 (by omega))
    have hGcard4 : 4 ≤ G.support.card := by
      have hsub : ({0, 1, s + 1, g.natDegree} : Finset ℕ) ⊆ G.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact mem_support_iff.mpr (by rw [hGcoeffs.2.2]; exact neg_ne_zero.mpr (pow_ne_zero 2 hb0))
        · exact mem_support_iff.mpr (by rw [hGcoeffs.2.1]; exact pow_ne_zero 2 ha0)
        · exact mem_support_iff.mpr (by rw [hGcoeffs.1]; exact mul_ne_zero h2K ha0)
        · exact mem_support_iff.mpr (by rw [hGcoefft]; exact one_ne_zero)
      have hcardset : ({0, 1, s + 1, g.natDegree} : Finset ℕ).card = 4 :=
        Finset.card_eq_four.mpr ⟨0, 1, s + 1, g.natDegree, by omega, by omega, by omega,
          by omega, by omega, by omega, rfl⟩
      calc 4 = ({0, 1, s + 1, g.natDegree} : Finset ℕ).card := hcardset.symm
        _ ≤ G.support.card := Finset.card_le_card hsub
    have hGroot : aeval η G = 0 := by
      have hfac : aeval η G =
          (ξ ^ g.natDegree +
            algebraMap K (AlgebraicClosure K) (g.coeff 1) * ξ +
            algebraMap K (AlgebraicClosure K) (g.coeff 0)) *
          (ξ ^ g.natDegree +
            algebraMap K (AlgebraicClosure K) (g.coeff 1) * ξ -
            algebraMap K (AlgebraicClosure K) (g.coeff 0)) := by
        rw [hGdef]
        simp only [map_add, map_mul, map_pow, map_neg, aeval_X, aeval_C, pow_one]
        rw [hηdef]
        have e1 : (ξ ^ 2) ^ g.natDegree = (ξ ^ g.natDegree) ^ 2 := by
          rw [← pow_mul, ← pow_mul, mul_comm]
        have e2 : (ξ ^ 2) ^ (s + 1) = ξ ^ (g.natDegree + 1) := by
          rw [← pow_mul]
          congr 1
          omega
        rw [e1, e2, pow_add]
        simp only [map_mul, map_pow, map_neg, map_ofNat]
        ring
      rw [hfac, hξeq, zero_mul]
    have hminηeqG : minpoly K η = G :=
      eq_of_monic_of_dvd_of_natDegree_eq (minpoly.monic hintη) hGmonic
        (minpoly.dvd K η hGroot) (by rw [hminηdeg, hGdeg])
    have hsuppη := hsparse (minpoly K η) (minpoly.irreducible hintη)
      (dvd_trans (minpoly.dvd K η hΦη) hΦdvdX)
    rw [hminηeqG] at hsuppη
    rcases hsuppη with h | h <;> omega

theorem solution : Audit.A1634.claim_2 := by
  intro r e K _ _ hr hrodd he hcard
  have hqodd : Odd (Nat.card K) := by
    rw [hcard]
    exact hrodd.pow
  have hqge : 3 ≤ Nat.card K := by
    have hr3 : 3 ≤ r := by
      obtain ⟨k, hk⟩ := hrodd
      have := hr.two_le
      omega
    rw [hcard]
    calc 3 ≤ r ^ 1 := by simpa using hr3
      _ ≤ r ^ e := Nat.pow_le_pow_right (by omega) he
  have hsubset : {p : ℕ | p.Prime ∧ Audit.A1634.sparsePred K p} ⊆
      ↑({r} ∪ ((Nat.card K) ^ 2 - 1).divisors) := by
    intro p hp
    obtain ⟨hpprime, hpsparse⟩ := hp
    have hpos : (Nat.card K) ^ 2 - 1 ≠ 0 := by
      have h9 : 9 ≤ (Nat.card K) ^ 2 := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ (Nat.card K) ^ 2 := Nat.pow_le_pow_left hqge 2
      omega
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff,
      Finset.mem_coe, Nat.mem_divisors]
    by_cases hpr : p = r
    · exact Or.inl hpr
    · right
      by_cases hp2 : p = 2
      · subst hp2
        refine ⟨?_, hpos⟩
        obtain ⟨k, hk⟩ := hqodd
        refine ⟨2 * k * (k + 1), ?_⟩
        rw [hk]
        have e : (2 * k + 1) ^ 2 = 4 * k * (k + 1) + 1 := by ring
        rw [e]
        simp [Nat.add_sub_cancel]
        ring
      · have hpodd : Odd p := by
          rcases hpprime.eq_two_or_odd with h | h
          · exact absurd h hp2
          · exact Nat.odd_iff.mpr h
        exact ⟨dvd_card_sq_sub_one_of_sparse hr hrodd he hcard hpprime hpodd hpr
          hpsparse, hpos⟩
  refine Set.Finite.subset (Finset.finite_toSet ({r} ∪ ((Nat.card K) ^ 2 - 1).divisors)) ?_
  simpa using hsubset

end Sub.S2274

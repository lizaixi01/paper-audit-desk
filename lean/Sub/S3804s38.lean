import Mathlib
import Audit.A3804
import Audit.A3804s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3804s38

theorem isLinearized_iff_ntLinearized
    (Fq K : Type) [Field Fq] [Fintype Fq] [Field K]
    (p : Polynomial K) :
    Audit.A3804.ntLinearized Fq K p ↔
      Audit.A3804s38.IsLinearized Fq K p := by
  unfold Audit.A3804.ntLinearized Audit.A3804s38.IsLinearized
  constructor
  · rintro ⟨k, coeff, rfl⟩
    let g : ℕ → K := fun i => if h : i < k then coeff ⟨i, h⟩ else 0
    refine ⟨Finset.range k, g, ?_⟩
    unfold Audit.A3804.ntPolynomial
    have hfin :
        Finset.univ.sum (fun j : Fin k =>
            Polynomial.monomial ((Fintype.card Fq) ^ (j : ℕ)) (coeff j))
          = Finset.sum (Finset.range k) (fun i : ℕ =>
              Polynomial.monomial ((Fintype.card Fq) ^ i) (g i)) := by
      calc
        Finset.univ.sum (fun j : Fin k =>
            Polynomial.monomial ((Fintype.card Fq) ^ (j : ℕ)) (coeff j))
            = Finset.univ.sum (fun j : Fin k =>
                Polynomial.monomial ((Fintype.card Fq) ^ (j : ℕ)) (g (j : ℕ))) := by
              apply Finset.sum_congr rfl
              intro j hj
              have hg : g (j : ℕ) = coeff j := by
                simp [g, j.isLt]
              rw [hg]
        _ = Finset.sum (Finset.range k) (fun i : ℕ =>
                Polynomial.monomial ((Fintype.card Fq) ^ i) (g i)) := by
              exact Fin.sum_univ_eq_sum_range
                (fun i : ℕ =>
                  Polynomial.monomial ((Fintype.card Fq) ^ i) (g i)) k
    calc
      Finset.univ.sum (fun j : Fin k =>
          Polynomial.monomial ((Fintype.card Fq) ^ (j : ℕ)) (coeff j))
          = Finset.sum (Finset.range k) (fun i : ℕ =>
              Polynomial.monomial ((Fintype.card Fq) ^ i) (g i)) := hfin
      _ = Finset.sum (Finset.range k) (fun i : ℕ =>
              Polynomial.C (g i) * Polynomial.X ^ ((Fintype.card Fq) ^ i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Polynomial.C_mul_X_pow_eq_monomial]
  · rintro ⟨s, a, hp⟩
    let k : ℕ := Finset.sum s (fun i : ℕ => i) + 1
    have hs_subset : s ⊆ Finset.range k := by
      intro i hi
      refine Finset.mem_range.mpr ?_
      have hle : i ≤ Finset.sum s (fun j : ℕ => j) :=
        Finset.single_le_sum (f := fun j : ℕ => j)
          (fun j hj => Nat.zero_le j) hi
      exact Nat.lt_succ_of_le hle
    let coeff : Fin k → K := fun j =>
      if (j : ℕ) ∈ s then a (j : ℕ) else 0
    refine ⟨k, coeff, ?_⟩
    rw [hp]
    unfold Audit.A3804.ntPolynomial
    have h1 :
        Finset.sum s (fun i : ℕ =>
            Polynomial.C (a i) * Polynomial.X ^ ((Fintype.card Fq) ^ i))
          = Finset.sum s (fun i : ℕ =>
              Polynomial.monomial ((Fintype.card Fq) ^ i) (a i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    have h2 :
        Finset.sum s (fun i : ℕ =>
              Polynomial.monomial ((Fintype.card Fq) ^ i) (a i))
          = Finset.sum (Finset.range k) (fun i : ℕ =>
              Polynomial.monomial ((Fintype.card Fq) ^ i)
                (if i ∈ s then a i else 0)) := by
      have hsame :
          Finset.sum s (fun i : ℕ =>
                Polynomial.monomial ((Fintype.card Fq) ^ i) (a i))
            = Finset.sum s (fun i : ℕ =>
                Polynomial.monomial ((Fintype.card Fq) ^ i)
                  (if i ∈ s then a i else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [hi]
      rw [hsame]
      exact Finset.sum_subset hs_subset (by
        intro i hi hni
        simp [hni])
    have h3 :
        Finset.univ.sum (fun j : Fin k =>
            Polynomial.monomial ((Fintype.card Fq) ^ (j : ℕ)) (coeff j))
          = Finset.sum (Finset.range k) (fun i : ℕ =>
              Polynomial.monomial ((Fintype.card Fq) ^ i)
                (if i ∈ s then a i else 0)) := by
      have hfin := Fin.sum_univ_eq_sum_range
        (fun i : ℕ =>
          Polynomial.monomial ((Fintype.card Fq) ^ i)
            (if i ∈ s then a i else 0)) k
      simpa [coeff] using hfin
    exact h1.trans (h2.trans h3.symm)

theorem solution : Audit.A3804.claim_38 ↔ Audit.A3804s38.claim_1 := by
  unfold Audit.A3804.claim_38
  unfold Audit.A3804.ncPrintedSubspacePolynomial
  unfold Audit.A3804s38.claim_1
  constructor
  · intro hA
    intro Fq K hFq hFqFin hK hAlg n V hV hn
    letI : Finite V := hV
    haveI : Module.Finite Fq V := Module.Finite.of_finite
    have hres := hA Fq K V
    refine ⟨hres.1, ?_⟩
    exact (isLinearized_iff_ntLinearized Fq K _).mp hres.2
  · intro hB
    intro R K hR hRFin hK hAlg V hMod
    have hV : Finite V := Nat.finite_of_card_ne_zero (by
      rw [Module.natCard_eq_pow_finrank (K := R), Nat.card_eq_fintype_card]
      exact pow_ne_zero _ Fintype.card_pos.ne')
    letI : Finite V := hV
    letI : Fintype V := Fintype.ofFinite V
    have hres := hB R K (Module.finrank R V) V hV rfl
    refine ⟨hres.1, ?_⟩
    exact (isLinearized_iff_ntLinearized R K _).mpr hres.2

end Sub.S3804s38

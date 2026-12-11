import Mathlib
import Audit.A1673

set_option autoImplicit false

namespace Sub.S2211

private lemma exists_vec_between {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ (t : ℕ) (l u : ι → ℕ) (target : ℕ),
      (∀ i, l i ≤ u i) → ∑ i, l i ≤ target → target ≤ ∑ i, u i →
      target - ∑ i, l i = t →
      ∃ v : ι → ℕ, (∀ i, l i ≤ v i ∧ v i ≤ u i) ∧ ∑ i, v i = target
  | 0, l, u, target, hlu, hl, hu, ht => by
    refine ⟨l, fun i => ⟨le_rfl, hlu i⟩, by omega⟩
  | t + 1, l, u, target, hlu, hl, hu, ht => by
    have hlt : ∑ i, l i < ∑ i, u i := by omega
    have hex : ∃ i, l i < u i := by
      by_contra h
      push Not at h
      have hle : ∑ i, u i ≤ ∑ i, l i := Finset.sum_le_sum fun i _ => h i
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    let l' : ι → ℕ := fun i => if i = i₀ then l i + 1 else l i
    have hl'u : ∀ i, l' i ≤ u i := fun i => by
      dsimp [l']; split_ifs with h
      · subst h; omega
      · exact hlu i
    have hsum_l' : ∑ i, l' i = ∑ i, l i + 1 := by
      have h1 : ∀ i, l' i = l i + (if i = i₀ then 1 else 0) := fun i => by
        dsimp [l']; split_ifs <;> rfl
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    have hl' : ∑ i, l' i ≤ target := by omega
    have ht' : target - ∑ i, l' i = t := by omega
    obtain ⟨v, hv_bnd, hv_sum⟩ := exists_vec_between t l' u target hl'u hl' hu ht'
    refine ⟨v, fun i => ?_, hv_sum⟩
    have hbi := hv_bnd i
    dsimp [l'] at hbi
    split_ifs at hbi
    · exact ⟨by omega, hbi.2⟩
    · exact hbi

private lemma monomOf_eq_monomial {n : ℕ} (K : Type) [Field K] (u : Fin n → ℕ) :
    Audit.A1673.monomOf K u =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u) (1 : K) := by
  unfold Audit.A1673.monomOf
  rw [← MvPolynomial.prod_X_pow_eq_monomial]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  have h0 : (Finsupp.equivFunOnFinite.symm u) i = 0 := Finsupp.notMem_support_iff.mp hi
  change u i = 0 at h0
  change MvPolynomial.X i ^ u i = 1
  rw [h0, pow_zero]

private lemma prod_X_pow_univ {n : ℕ} (K : Type) [Field K] (v : Fin n →₀ ℕ) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ v i) =
      MvPolynomial.monomial v (1 : K) := by
  rw [← MvPolynomial.prod_X_pow_eq_monomial]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

private lemma eval_zero_hom_monomial {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n))
    (v : Fin n →₀ ℕ) (c : K) :
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin n => if i ∈ A then (0 : MvPolynomial (Fin n) K) else MvPolynomial.X i)
      (MvPolynomial.monomial v c) =
      if ∀ i ∈ A, v i = 0 then MvPolynomial.monomial v c else 0 := by
  rw [show MvPolynomial.monomial v c = MvPolynomial.C c * MvPolynomial.monomial v (1 : K) by
    rw [MvPolynomial.C_mul_monomial, mul_one]]
  rw [map_mul, MvPolynomial.eval₂Hom_C, ← prod_X_pow_univ K v, map_prod]
  split_ifs with hA
  · have hprod : (∏ i : Fin n,
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun j : Fin n => if j ∈ A then (0 : MvPolynomial (Fin n) K) else MvPolynomial.X j))
          (MvPolynomial.X i ^ v i)) =
        ∏ i : Fin n, MvPolynomial.X i ^ v i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, MvPolynomial.eval₂Hom_X']
      by_cases hi : i ∈ A
      · simp [hi, hA i hi]
      · simp [hi]
    rw [hprod, prod_X_pow_univ, MvPolynomial.C_mul_monomial, mul_one]
  · push Not at hA
    obtain ⟨i₀, hi₀A, hi₀pos⟩ := hA
    have hzero :
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun j : Fin n => if j ∈ A then (0 : MvPolynomial (Fin n) K) else MvPolynomial.X j))
          (MvPolynomial.X i₀ ^ v i₀) = 0 := by
      rw [map_pow, MvPolynomial.eval₂Hom_X']
      simp [hi₀A, hi₀pos]
    have hprod0 :
        (∏ i : Fin n,
          (MvPolynomial.eval₂Hom MvPolynomial.C
            (fun j : Fin n => if j ∈ A then (0 : MvPolynomial (Fin n) K) else MvPolynomial.X j))
            (MvPolynomial.X i ^ v i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
    rw [hprod0, mul_zero]

private lemma monomPrime_eq_ker {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n)) :
    Audit.A1673.monomPrime K A =
      RingHom.ker (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin n => if i ∈ A then (0 : MvPolynomial (Fin n) K) else MvPolynomial.X i)) := by
  let φ := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin n => if i ∈ A then (0 : MvPolynomial (Fin n) K) else MvPolynomial.X i)
  apply le_antisymm
  · unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
    rw [Ideal.span_le]
    rintro _ ⟨i, hiA, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change MvPolynomial.eval₂Hom MvPolynomial.C
      (fun j : Fin n => if j ∈ A then (0 : MvPolynomial (Fin n) K) else MvPolynomial.X j)
      (MvPolynomial.X i) = 0
    rw [MvPolynomial.eval₂Hom_X']
    rw [Finset.mem_coe] at hiA
    simp [hiA]
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hdecomp : f = ∑ v ∈ f.support, MvPolynomial.monomial v (f.coeff v) :=
      (MvPolynomial.support_sum_monomial_coeff f).symm
    have hφ_sum : φ f = ∑ v ∈ f.support with (∀ i ∈ A, v i = 0), MvPolynomial.monomial v (f.coeff v) := by
      conv_lhs => rw [hdecomp, map_sum]
      simp_rw [show ∀ v, φ (MvPolynomial.monomial v (f.coeff v)) =
        if ∀ i ∈ A, v i = 0 then MvPolynomial.monomial v (f.coeff v) else 0 from
          fun v => eval_zero_hom_monomial K A v (f.coeff v)]
      rw [Finset.sum_filter]
    have hcoeff0 : ∀ v ∈ f.support, ¬ (∀ i ∈ A, v i = 0) := by
      intro v hv hA
      have h0 : (φ f).coeff v = 0 := by
        change (φ f).coeff v = 0
        rw [hf]
        simp
      rw [hφ_sum, MvPolynomial.coeff_sum] at h0
      have hsingle : (∑ u ∈ f.support with (∀ i ∈ A, u i = 0),
          (MvPolynomial.monomial u (f.coeff u)).coeff v) = f.coeff v := by
        rw [Finset.sum_eq_single v]
        · rw [MvPolynomial.coeff_monomial]; simp
        · intro u _ huv
          rw [MvPolynomial.coeff_monomial]; simp [huv]
        · intro hv'
          exact absurd (Finset.mem_filter.mpr ⟨hv, hA⟩) hv'
      rw [hsingle] at h0
      exact MvPolynomial.mem_support_iff.mp hv h0
    rw [hdecomp]
    refine Ideal.sum_mem _ fun v hv => ?_
    have hnot := hcoeff0 v hv
    push Not at hnot
    obtain ⟨i, hiA, hi_pos⟩ := hnot
    have hmem_X : (MvPolynomial.X i : MvPolynomial (Fin n) K) ∈ Audit.A1673.monomPrime K A := by
      unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
      exact Ideal.subset_span ⟨i, hiA, rfl⟩
    have hdvd : (MvPolynomial.X i : MvPolynomial (Fin n) K) ∣ MvPolynomial.monomial v (f.coeff v) := by
      rw [show MvPolynomial.monomial v (f.coeff v) =
          MvPolynomial.C (f.coeff v) * MvPolynomial.monomial v (1 : K) by
        rw [MvPolynomial.C_mul_monomial, mul_one]]
      rw [← prod_X_pow_univ K v]
      refine dvd_mul_of_dvd_right ?_ _
      exact dvd_trans (dvd_pow_self _ hi_pos) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact (Audit.A1673.monomPrime K A).mem_of_dvd hdvd hmem_X

private lemma mem_monomPrime_iff {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n))
    (f : MvPolynomial (Fin n) K) :
    f ∈ Audit.A1673.monomPrime K A ↔ ∀ v ∈ f.support, ∃ i ∈ A, 0 < v i := by
  let φ := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin n => if i ∈ A then (0 : MvPolynomial (Fin n) K) else MvPolynomial.X i)
  have hker := monomPrime_eq_ker K A
  constructor
  · intro hf v hv
    rw [hker, RingHom.mem_ker] at hf
    by_contra hnone
    push Not at hnone
    have hA : ∀ i ∈ A, v i = 0 := fun i hi => Nat.eq_zero_of_le_zero (hnone i hi)
    have hdecomp : f = ∑ u ∈ f.support, MvPolynomial.monomial u (f.coeff u) :=
      (MvPolynomial.support_sum_monomial_coeff f).symm
    have h0 : (φ f).coeff v = 0 := by
      change (φ f).coeff v = 0
      rw [hf]
      simp
    conv_lhs at h0 => rw [hdecomp, map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ u ∈ f.support, (φ (MvPolynomial.monomial u (f.coeff u))).coeff v =
        if u = v then f.coeff v else 0 := fun u _ => by
      change (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin n => if i ∈ A then (0 : MvPolynomial (Fin n) K) else MvPolynomial.X i)
        (MvPolynomial.monomial u (f.coeff u))).coeff v = _
      rw [eval_zero_hom_monomial]
      split_ifs with h1 h2 h2
      · simp [MvPolynomial.coeff_monomial, h2]
      · simp [MvPolynomial.coeff_monomial, h2]
      · subst h2; exact absurd hA h1
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
    simp [hv] at h0
    exact MvPolynomial.mem_support_iff.mp hv h0
  · intro hv
    rw [← (MvPolynomial.support_sum_monomial_coeff f)]
    refine Ideal.sum_mem _ fun u hu => ?_
    obtain ⟨i, hiA, hi_pos⟩ := hv u hu
    have hmem_X : (MvPolynomial.X i : MvPolynomial (Fin n) K) ∈ Audit.A1673.monomPrime K A := by
      unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
      exact Ideal.subset_span ⟨i, hiA, rfl⟩
    have hdvd : (MvPolynomial.X i : MvPolynomial (Fin n) K) ∣ MvPolynomial.monomial u (f.coeff u) := by
      rw [show MvPolynomial.monomial u (f.coeff u) =
          MvPolynomial.C (f.coeff u) * MvPolynomial.monomial u (1 : K) by
        rw [MvPolynomial.C_mul_monomial, mul_one]]
      rw [← prod_X_pow_univ K u]
      refine dvd_mul_of_dvd_right ?_ _
      exact dvd_trans (dvd_pow_self _ (Nat.ne_of_gt hi_pos))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact (Audit.A1673.monomPrime K A).mem_of_dvd hdvd hmem_X

private lemma monomPrime_isPrime {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n)) :
    (Audit.A1673.monomPrime K A).IsPrime := by
  rw [monomPrime_eq_ker]
  exact RingHom.ker_isPrime _

private lemma veroneseIdeal_mem_iff {n d : ℕ} (K : Type) [Field K] (a : Fin n → ℕ)
    (f : MvPolynomial (Fin n) K) :
    f ∈ Audit.A1673.veroneseIdeal K d a ↔
      ∀ v ∈ f.support, d ≤ ∑ i : Fin n, min (v i) (a i) := by
  letI : DecidableEq K := Classical.decEq K
  let J : Ideal (MvPolynomial (Fin n) K) :=
    { carrier := {f | ∀ v ∈ f.support, d ≤ ∑ i : Fin n, min (v i) (a i)}
      zero_mem' := fun v hv => by simp at hv
      add_mem' := fun hf hg v hv => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hv) with h | h
        · exact hf v h
        · exact hg v h
      smul_mem' := fun g f hf w hw => by
        have hm := MvPolynomial.support_mul g f hw
        rcases Finset.mem_add.mp hm with ⟨u, _, v, hv, rfl⟩
        exact (hf v hv).trans (Finset.sum_le_sum fun i _ => min_le_min (Nat.le_add_left _ _) le_rfl) }
  constructor
  · intro hf
    have hle : Audit.A1673.veroneseIdeal K d a ≤ J := by
      unfold Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
      rw [Ideal.span_le]
      rintro _ ⟨u, hua, hsum, rfl⟩ v hv
      change v ∈ (Audit.A1673.monomOf K u).support at hv
      rw [monomOf_eq_monomial, MvPolynomial.support_monomial,
        if_neg one_ne_zero, Finset.mem_singleton] at hv
      subst hv
      change d ≤ ∑ i : Fin n, min (u i) (a i)
      have hmin : ∀ i, min (u i) (a i) = u i := fun i => min_eq_left (hua i)
      simp_rw [hmin]
      exact hsum.ge
    exact hle hf
  · intro hf
    rw [← MvPolynomial.support_sum_monomial_coeff f]
    refine Ideal.sum_mem _ fun v hv => ?_
    have hdv := hf v hv
    obtain ⟨u, hub, husum⟩ := exists_vec_between d (fun _ => 0) (fun i => min (v i) (a i)) d
      (fun _ => Nat.zero_le _) (by simp) hdv (by simp)
    have hua : ∀ i, u i ≤ a i := fun i => (hub i).2.trans (min_le_right _ _)
    have huv : ∀ i, u i ≤ v i := fun i => (hub i).2.trans (min_le_left _ _)
    let r : Fin n → ℕ := fun i => v i - u i
    have hv_eq : v = Finsupp.equivFunOnFinite.symm r + Finsupp.equivFunOnFinite.symm u := by
      ext i
      have := huv i
      change v i = r i + u i
      dsimp [r]
      omega
    have hmon_eq : MvPolynomial.monomial v (f.coeff v) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm r) (f.coeff v) *
          Audit.A1673.monomOf K u := by
      rw [monomOf_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, hv_eq]
    rw [hmon_eq]
    refine Ideal.mul_mem_left _ _ ?_
    unfold Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
    exact Ideal.subset_span ⟨u, hua, husum, rfl⟩

private lemma coeff_mul_X_shift {n : ℕ} (K : Type) [Field K]
    (f : MvPolynomial (Fin n) K) (i : Fin n) (v : Fin n →₀ ℕ) :
    (f * MvPolynomial.X i).coeff (v + Finsupp.single i 1) = f.coeff v := by
  rw [MvPolynomial.coeff_mul_X]

theorem solution : Audit.A1673.claim_12 := by
  intro n d K _ a A hn ⟨hd_sum, hd1, ha_pos⟩
  letI : DecidableEq K := Classical.decEq K
  let R := MvPolynomial (Fin n) K
  let I := Audit.A1673.veroneseIdeal K d a
  let P := Audit.A1673.monomPrime K A
  have hPrime : P.IsPrime := monomPrime_isPrime K A
  constructor
  · intro hP
    rw [Audit.A1673.assSet, associatedPrimes, Set.mem_setOf_eq,
      isAssociatedPrime_iff] at hP
    obtain ⟨_, x, hcol⟩ := hP
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hf_not : f ∉ I := by
      intro hfI
      have hx0 : Ideal.Quotient.mk I f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfI
      have h1 : (1 : R) ∈ P := by
        dsimp [P]
        rw [hcol, Submodule.mem_colon_singleton, one_smul]
        exact hx0
      exact hPrime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    have hex_v : ∃ v ∈ f.support, ∑ j : Fin n, min (v j) (a j) < d := by
      by_contra h
      push Not at h
      exact hf_not ((veroneseIdeal_mem_iff K a f).mpr h)
    obtain ⟨v, hv_supp, hv_lt⟩ := hex_v
    have hI_le_P : I ≤ P := by
      intro g hg
      dsimp [P]
      rw [hcol, Submodule.mem_colon_singleton]
      change Ideal.Quotient.mk I (g * f) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right f I hg)
    have hA_sub : ∀ i ∈ A, v i < a i := by
      intro i hiA
      have hXi_P : (MvPolynomial.X i : R) ∈ P := by
        unfold P Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
        exact Ideal.subset_span ⟨i, hiA, rfl⟩
      have hXif_I : f * MvPolynomial.X i ∈ I := by
        have hx0 : (MvPolynomial.X i : R) • Ideal.Quotient.mk I f ∈ (⊥ : Submodule R (R ⧸ I)) := by
          rw [← Submodule.mem_colon_singleton]
          dsimp [P] at hXi_P
          rw [← hcol]
          exact hXi_P
        rw [Submodule.mem_bot] at hx0
        change Ideal.Quotient.mk I (MvPolynomial.X i * f) = 0 at hx0
        rw [mul_comm] at hx0
        exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
      have hv_in_supp : v + Finsupp.single i (1 : ℕ) ∈ (f * MvPolynomial.X i).support := by
        rw [MvPolynomial.mem_support_iff, coeff_mul_X_shift]
        exact MvPolynomial.mem_support_iff.mp hv_supp
      have hge := (veroneseIdeal_mem_iff K a (f * MvPolynomial.X i)).mp hXif_I _ hv_in_supp
      have hsum_step : ∑ j : Fin n, min ((v + Finsupp.single i (1 : ℕ)) j) (a j) =
          ∑ j : Fin n, min (v j) (a j) + (if v i < a i then 1 else 0) := by
        have hterm : ∀ j : Fin n,
            min ((v + Finsupp.single i (1 : ℕ)) j) (a j) =
              min (v j) (a j) + if j = i then (if v i < a i then 1 else 0) else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ↓reduceIte]
            split_ifs <;> omega
          · simp [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (Ne.symm hji), hji]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [Finset.mem_univ]
      rw [hsum_step] at hge
      by_contra hnot
      simp only [hnot, ↓reduceIte, add_zero] at hge
      omega
    have hsum_v : ∑ j : Fin n, min (v j) (a j) = d - 1 := by
      by_cases hA : A.Nonempty
      · obtain ⟨i, hiA⟩ := hA
        have hXi_P : (MvPolynomial.X i : R) ∈ P := by
          unfold P Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
          exact Ideal.subset_span ⟨i, hiA, rfl⟩
        have hXif_I : f * MvPolynomial.X i ∈ I := by
          have hx0 : (MvPolynomial.X i : R) • Ideal.Quotient.mk I f ∈ (⊥ : Submodule R (R ⧸ I)) := by
            rw [← Submodule.mem_colon_singleton]
            dsimp [P] at hXi_P
            rw [← hcol]
            exact hXi_P
          rw [Submodule.mem_bot] at hx0
          change Ideal.Quotient.mk I (MvPolynomial.X i * f) = 0 at hx0
          rw [mul_comm] at hx0
          exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
        have hv_in_supp : v + Finsupp.single i (1 : ℕ) ∈ (f * MvPolynomial.X i).support := by
          rw [MvPolynomial.mem_support_iff, coeff_mul_X_shift]
          exact MvPolynomial.mem_support_iff.mp hv_supp
        have hge := (veroneseIdeal_mem_iff K a (f * MvPolynomial.X i)).mp hXif_I _ hv_in_supp
        have hle1 : ∑ j : Fin n, min ((v + Finsupp.single i (1 : ℕ)) j) (a j) ≤
            ∑ j : Fin n, min (v j) (a j) + 1 := by
          have hterm : ∀ j : Fin n,
              min ((v + Finsupp.single i (1 : ℕ)) j) (a j) ≤
                min (v j) (a j) + if j = i then 1 else 0 := by
            intro j
            by_cases hji : j = i
            · subst hji
              simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ↓reduceIte]
              omega
            · simp [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (Ne.symm hji), hji]
          calc ∑ j : Fin n, min ((v + Finsupp.single i (1 : ℕ)) j) (a j)
              ≤ ∑ j : Fin n, (min (v j) (a j) + if j = i then 1 else 0) :=
                Finset.sum_le_sum fun j _ => hterm j
            _ = ∑ j : Fin n, min (v j) (a j) + 1 := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
                simp [Finset.mem_univ]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hA
        have hI_ne_bot : I ≠ ⊥ := by
          obtain ⟨u, hub, husum⟩ := exists_vec_between d (fun _ => 0) a d
            (fun _ => Nat.zero_le _) (by simp) hd_sum.le (by simp)
          intro hbot
          have hmem : Audit.A1673.monomOf K u ∈ I := by
            unfold I Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
            exact Ideal.subset_span ⟨u, fun i => (hub i).2, husum, rfl⟩
          rw [hbot, Ideal.mem_bot, monomOf_eq_monomial] at hmem
          have h0 : (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u) (1 : K)).coeff
              (Finsupp.equivFunOnFinite.symm u) = 0 := by
            rw [hmem]
            simp
          simp at h0
        have hP_bot : P = ⊥ := by
          unfold P Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
          simp [hA]
        rw [hP_bot, le_bot_iff] at hI_le_P
        exact absurd hI_le_P hI_ne_bot
    have hcomp_le : ∑ j ∈ Finset.univ \ A, a j ≤ d - 1 := by
      by_contra hgt
      push Not at hgt
      have hge : d ≤ ∑ j ∈ Finset.univ \ A, a j := by omega
      let u_max : Fin n → ℕ := fun j => if j ∈ A then 0 else a j
      have hu_max_sum : d ≤ ∑ j : Fin n, u_max j := by
        have hs : ∑ j : Fin n, u_max j = ∑ j ∈ Finset.univ \ A, a j := by
          rw [← Finset.sum_sdiff (Finset.subset_univ A)]
          have h1 : ∑ j ∈ A, u_max j = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [u_max, hj]
          have h2 : ∑ j ∈ Finset.univ \ A, u_max j = ∑ j ∈ Finset.univ \ A, a j :=
            Finset.sum_congr rfl fun j hj => by
              have hjA := (Finset.mem_sdiff.mp hj).2
              simp [u_max, hjA]
          rw [h1, h2, add_zero]
        omega
      obtain ⟨u, hub, husum⟩ := exists_vec_between d (fun _ => 0) u_max d
        (fun _ => Nat.zero_le _) (by simp) hu_max_sum (by simp)
      have hua : ∀ j, u j ≤ a j := fun j => by
        have := (hub j).2
        dsimp [u_max] at this
        split_ifs at this <;> omega
      have hu_I : Audit.A1673.monomOf K u ∈ I := by
        unfold I Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
        exact Ideal.subset_span ⟨u, hua, husum, rfl⟩
      have hu_P := (mem_monomPrime_iff K A _).mp (hI_le_P hu_I)
      have hsupp_mem : Finsupp.equivFunOnFinite.symm u ∈ (Audit.A1673.monomOf K u).support := by
        rw [monomOf_eq_monomial, MvPolynomial.support_monomial, if_neg one_ne_zero]
        exact Finset.mem_singleton_self _
      obtain ⟨i, hiA, hi_pos⟩ := hu_P _ hsupp_mem
      have hui : u i ≤ 0 := by simpa [u_max, hiA] using (hub i).2
      change 0 < u i at hi_pos
      omega
    have hcard_le : d - 1 + A.card ≤ ∑ j : Fin n, a j := by
      have h1 : ∑ j : Fin n, min (v j) (a j) ≤
          ∑ j ∈ Finset.univ \ A, a j + ∑ j ∈ A, (a j - 1) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ A)]
        refine Nat.add_le_add ?_ ?_
        · exact Finset.sum_le_sum fun j _ => min_le_right _ _
        · refine Finset.sum_le_sum fun j hj => ?_
          have hlt := hA_sub j hj
          exact le_trans (min_le_left _ _) (Nat.le_sub_one_of_lt hlt)
      have h2 : ∑ j ∈ A, (a j - 1) + A.card = ∑ j ∈ A, a j := by
        have hterm : ∀ j ∈ A, (a j - 1) + 1 = a j := fun j _ => by
          have := ha_pos j; omega
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hterm
      have h3 : ∑ j ∈ Finset.univ \ A, a j + ∑ j ∈ A, a j = ∑ j : Fin n, a j :=
        Finset.sum_sdiff (Finset.subset_univ A)
      omega
    exact ⟨hcard_le, hcomp_le⟩
  · rintro ⟨hcard_le, hcomp_le⟩
    let l : Fin n → ℕ := fun j => if j ∈ A then 0 else a j
    let u : Fin n → ℕ := fun j => if j ∈ A then a j - 1 else a j
    have hlu : ∀ j, l j ≤ u j := fun j => by
      dsimp [l, u]; split_ifs <;> omega
    have hsum_l : ∑ j : Fin n, l j ≤ d - 1 := by
      have h1 : ∑ j : Fin n, l j = ∑ j ∈ Finset.univ \ A, a j := by
        rw [← Finset.sum_sdiff (Finset.subset_univ A)]
        have hA0 : ∑ j ∈ A, l j = 0 := Finset.sum_eq_zero fun j hj => by simp [l, hj]
        have hc : ∑ j ∈ Finset.univ \ A, l j = ∑ j ∈ Finset.univ \ A, a j :=
          Finset.sum_congr rfl fun j hj => by
            have hjA := (Finset.mem_sdiff.mp hj).2
            simp [l, hjA]
        rw [hA0, hc, add_zero]
      omega
    have hsum_u : d - 1 ≤ ∑ j : Fin n, u j := by
      have h2 : ∑ j ∈ A, (a j - 1) + A.card = ∑ j ∈ A, a j := by
        have hterm : ∀ j ∈ A, (a j - 1) + 1 = a j := fun j _ => by
          have := ha_pos j; omega
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hterm
      have h3 : ∑ j ∈ Finset.univ \ A, a j + ∑ j ∈ A, a j = ∑ j : Fin n, a j :=
        Finset.sum_sdiff (Finset.subset_univ A)
      have h4 : ∑ j : Fin n, u j = ∑ j ∈ Finset.univ \ A, a j + ∑ j ∈ A, (a j - 1) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ A)]
        congr 1
        · exact Finset.sum_congr rfl fun j hj => by
            have hjA := (Finset.mem_sdiff.mp hj).2
            simp [u, hjA]
        · exact Finset.sum_congr rfl fun j hj => by simp [u, hj]
      omega
    obtain ⟨v, hvb, hvsum⟩ := exists_vec_between (d - 1 - ∑ j, l j) l u (d - 1) hlu hsum_l hsum_u rfl
    have hv_le_a : ∀ j, v j ≤ a j := fun j => by
      have := (hvb j).2
      dsimp [u] at this
      split_ifs at this <;> omega
    have hv_A : ∀ j ∈ A, v j < a j := fun j hj => by
      have hvbj := (hvb j).2
      have := ha_pos j
      dsimp [u] at hvbj
      simp [hj] at hvbj
      omega
    have hv_cA : ∀ j ∉ A, v j = a j := fun j hj => by
      have h1 := (hvb j).1
      have h2 := (hvb j).2
      dsimp [l, u] at h1 h2
      simp [hj] at h1 h2
      omega
    have hv_min : ∑ j : Fin n, min (v j) (a j) = d - 1 := by
      have hmin : ∀ j, min (v j) (a j) = v j := fun j => min_eq_left (hv_le_a j)
      simp_rw [hmin]
      exact hvsum
    let fv : R := Audit.A1673.monomOf K v
    have hcol : P = Submodule.colon (⊥ : Submodule R (R ⧸ I)) {Ideal.Quotient.mk I fv} := by
      apply le_antisymm
      · intro g hg
        rw [Submodule.mem_colon_singleton]
        change Ideal.Quotient.mk I (g * fv) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, veroneseIdeal_mem_iff]
        intro w hw
        have hm := MvPolynomial.support_mul g fv hw
        rcases Finset.mem_add.mp hm with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        have hw₂_eq : w₂ = Finsupp.equivFunOnFinite.symm v := by
          dsimp [fv] at hw₂
          rw [monomOf_eq_monomial, MvPolynomial.support_monomial, if_neg one_ne_zero,
            Finset.mem_singleton] at hw₂
          exact hw₂
        obtain ⟨i, hiA, hi_pos⟩ := (mem_monomPrime_iff K A g).mp hg w₁ hw₁
        have hlt_i := hv_A i hiA
        have hterm : ∀ j : Fin n,
            min ((w₁ + w₂) j) (a j) ≥ min (v j) (a j) + if j = i then 1 else 0 := fun j => by
          change min (w₁ j + w₂ j) (a j) ≥ _
          rw [hw₂_eq]
          change min (w₁ j + v j) (a j) ≥ _
          by_cases hji : j = i
          · subst hji; simp; omega
          · simp [hji]
        have hsum : ∑ j : Fin n, min ((w₁ + w₂) j) (a j) ≥
            (∑ j : Fin n, min (v j) (a j)) + 1 := by
          calc ∑ j : Fin n, min ((w₁ + w₂) j) (a j)
              ≥ ∑ j : Fin n, (min (v j) (a j) + if j = i then 1 else 0) :=
                Finset.sum_le_sum fun j _ => hterm j
            _ = ∑ j : Fin n, min (v j) (a j) + 1 := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
                simp [Finset.mem_univ]
        rw [hv_min] at hsum
        omega
      · intro g hg
        rw [Submodule.mem_colon_singleton] at hg
        change Ideal.Quotient.mk I (g * fv) = 0 at hg
        rw [Ideal.Quotient.eq_zero_iff_mem, veroneseIdeal_mem_iff] at hg
        rw [mem_monomPrime_iff]
        intro w₁ hw₁
        by_contra hnone
        push Not at hnone
        have hw₁_A : ∀ j ∈ A, w₁ j = 0 := fun j hj => Nat.eq_zero_of_le_zero (hnone j hj)
        have hcoeff_prod : (g * fv).coeff (w₁ + Finsupp.equivFunOnFinite.symm v) = g.coeff w₁ := by
          dsimp [fv]
          rw [monomOf_eq_monomial, MvPolynomial.coeff_mul_monomial, mul_one]
        have hw_supp : w₁ + Finsupp.equivFunOnFinite.symm v ∈ (g * fv).support := by
          rw [MvPolynomial.mem_support_iff, hcoeff_prod]
          exact MvPolynomial.mem_support_iff.mp hw₁
        have hge := hg _ hw_supp
        have hmin_eq : ∀ j : Fin n,
            min ((w₁ + Finsupp.equivFunOnFinite.symm v) j) (a j) = min (v j) (a j) := fun j => by
          change min (w₁ j + v j) (a j) = min (v j) (a j)
          by_cases hj : j ∈ A
          · rw [hw₁_A j hj, zero_add]
          · have hvj := hv_cA j hj
            omega
        simp_rw [hmin_eq, hv_min] at hge
        omega
    rw [Audit.A1673.assSet, associatedPrimes, Set.mem_ofPred_eq]
    exact ⟨hPrime, Ideal.Quotient.mk I fv, by rw [← hcol, hPrime.radical]⟩

end Sub.S2211

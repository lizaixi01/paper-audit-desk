import Mathlib
import Audit.A1673

set_option autoImplicit false

namespace Sub.S2218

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

private lemma monomOf_add {ι : Type} [Fintype ι] [DecidableEq ι] (K : Type) [Field K]
    (u v : ι → ℕ) :
    Audit.A1673.monomOf K (fun i => u i + v i) =
      Audit.A1673.monomOf K u * Audit.A1673.monomOf K v := by
  unfold Audit.A1673.monomOf
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_add]

private lemma ideal_span_pow_le {n d k : ℕ} (K : Type) [Field K] (a : Fin n → ℕ)
    (hk : 1 ≤ k) :
    (Audit.A1673.veroneseIdeal K d a) ^ k ≤
      Audit.A1673.veroneseIdeal K (k * d) (fun i => k * a i) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    unfold Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨f, ⟨u, hua, hsu, rfl⟩, g, ⟨v, hva, hsv, rfl⟩, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, ← monomOf_add]
    refine Ideal.subset_span ⟨fun j => u j + v j, ?_, ?_, rfl⟩
    · intro j; have := hua j; have := hva j; dsimp only at *; rw [add_mul, one_mul]; omega
    · rw [Finset.sum_add_distrib, hsu, hsv, add_mul, one_mul]

private lemma le_ideal_span_pow {n d k : ℕ} (K : Type) [Field K] (a : Fin n → ℕ)
    (hk : 1 ≤ k) :
    Audit.A1673.veroneseIdeal K (k * d) (fun i => k * a i) ≤
      (Audit.A1673.veroneseIdeal K d a) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    unfold Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
    rw [Ideal.span_le]
    rintro f ⟨w, hwa, hsw, rfl⟩
    let l : Fin n → ℕ := fun j => w j - k * a j
    let u : Fin n → ℕ := fun j => min (w j) (a j)
    have hlu : ∀ j, l j ≤ u j := by
      intro j
      have := hwa j
      dsimp only at this
      rw [add_mul, one_mul] at this
      dsimp [l, u]
      omega
    have hkl : ∀ j, (k + 1) * l j ≤ w j := by
      intro j
      have := hwa j
      dsimp only at this
      rw [add_mul, one_mul] at this
      dsimp [l]
      by_cases h : w j ≤ k * a j
      · rw [Nat.sub_eq_zero_of_le h, mul_zero]; exact Nat.zero_le _
      · have hle : k * a j ≤ w j := Nat.le_of_not_le h
        have hm : w j - k * a j ≤ a j := by omega
        calc (k + 1) * (w j - k * a j) = k * (w j - k * a j) + (w j - k * a j) := by ring
          _ ≤ k * a j + (w j - k * a j) := Nat.add_le_add_right (Nat.mul_le_mul_left k hm) _
          _ = w j := by omega
    have hsum_l : ∑ j, l j ≤ d := by
      have h1 : (k + 1) * ∑ j, l j ≤ (k + 1) * d := by
        calc (k + 1) * ∑ j, l j = ∑ j, (k + 1) * l j := Finset.mul_sum _ _ _
          _ ≤ ∑ j, w j := Finset.sum_le_sum fun j _ => hkl j
          _ = (k + 1) * d := hsw
      exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos k)
    have hku : ∀ j, w j ≤ (k + 1) * u j := by
      intro j
      have := hwa j
      dsimp only at this
      rw [add_mul, one_mul] at this
      dsimp [u]
      rcases le_total (w j) (a j) with h | h
      · rw [min_eq_left h]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
      · rw [min_eq_right h]; nlinarith
    have hsum_u : d ≤ ∑ j, u j := by
      have h1 : (k + 1) * d ≤ (k + 1) * ∑ j, u j := by
        calc (k + 1) * d = ∑ j, w j := hsw.symm
          _ ≤ ∑ j, (k + 1) * u j := Finset.sum_le_sum fun j _ => hku j
          _ = (k + 1) * ∑ j, u j := (Finset.mul_sum _ _ _).symm
      exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos k)
    obtain ⟨v, hv_bnd, hv_sum⟩ := exists_vec_between (d - ∑ j, l j) l u d hlu hsum_l hsum_u rfl
    let w' : Fin n → ℕ := fun j => w j - v j
    have hw_eq : ∀ j, w' j + v j = w j := fun j => by
      have h1 : v j ≤ u j := (hv_bnd j).2
      have h2 : u j ≤ w j := min_le_left _ _
      exact Nat.sub_add_cancel (h1.trans h2)
    have hmon : Audit.A1673.monomOf K w = Audit.A1673.monomOf K w' * Audit.A1673.monomOf K v := by
      rw [← monomOf_add]
      congr 1
      ext j
      exact (hw_eq j).symm
    have hw'_in : Audit.A1673.monomOf K w' ∈ (Audit.A1673.veroneseIdeal K d a) ^ k := by
      refine ih (Ideal.subset_span ⟨w', ?_, ?_, rfl⟩)
      · intro j
        have h1 : l j ≤ v j := (hv_bnd j).1
        dsimp [l, w'] at h1 ⊢
        omega
      · have hsum_add : ∑ j, w' j + ∑ j, v j = ∑ j, w j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => hw_eq j
        rw [hv_sum, hsw, add_mul, one_mul] at hsum_add
        omega
    have hv_in : Audit.A1673.monomOf K v ∈ Audit.A1673.veroneseIdeal K d a := by
      unfold Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
      exact Ideal.subset_span ⟨v, fun j => (hv_bnd j).2.trans (min_le_right _ _), hv_sum, rfl⟩
    rw [SetLike.mem_coe, hmon, pow_succ]
    exact Ideal.mul_mem_mul hw'_in hv_in

private lemma veroneseIdeal_pow {n d k : ℕ} (K : Type) [Field K] (a : Fin n → ℕ) (hk : 1 ≤ k) :
    (Audit.A1673.veroneseIdeal K d a) ^ k =
      Audit.A1673.veroneseIdeal K (k * d) (fun i => k * a i) :=
  le_antisymm (ideal_span_pow_le K a hk) (le_ideal_span_pow K a hk)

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
      have h0 : (φ f).coeff v = 0 := by rw [hf]; simp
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
    have h0 : (φ f).coeff v = 0 := by rw [hf]; simp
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
      rw [monomOf_eq_monomial] at hv
      simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hv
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

private lemma sum_pow_lt {n : ℕ} (B : ℕ) (hB : 0 < B) :
    ∀ (m : ℕ) (w : Fin n → ℕ), (∀ i : Fin n, i.1 < m → w i < B) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), w i * B ^ i.1 < B ^ m
  | 0, w, _ => by
    have h0 : Finset.univ.filter (fun i : Fin n => i.1 < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ => by omega
    rw [h0, Finset.sum_empty, pow_zero]
    exact Nat.zero_lt_one
  | m + 1, w, hw => by
    by_cases hm : m < n
    · let im : Fin n := ⟨m, hm⟩
      have hsplit : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
          insert im (Finset.univ.filter (fun i : Fin n => i.1 < m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        dsimp only [im]
        omega
      have him_not : im ∉ Finset.univ.filter (fun i : Fin n => i.1 < m) := by
        simp [im]
      have ih := sum_pow_lt B hB m w fun i hi => hw i (Nat.lt_succ_of_lt hi)
      have hwm : w im + 1 ≤ B := hw im (Nat.lt_succ_self m)
      rw [hsplit, Finset.sum_insert him_not]
      have hmul : w im * B ^ m + B ^ m ≤ B * B ^ m := by
        calc w im * B ^ m + B ^ m = (w im + 1) * B ^ m := by ring
          _ ≤ B * B ^ m := Nat.mul_le_mul_right _ hwm
      rw [pow_succ']
      dsimp only [im] at hmul ⊢
      omega
    · have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
          Finset.univ.filter (fun i : Fin n => i.1 < m) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi := i.isLt
        omega
      have ih := sum_pow_lt B hB m w fun i hi => hw i (Nat.lt_succ_of_lt hi)
      have hpow : B ^ m ≤ B ^ (m + 1) := by
        rw [pow_succ']
        exact Nat.le_mul_of_pos_left _ hB
      rw [hfilt]
      omega

private lemma weight_inj {n : ℕ} (B : ℕ) (hB : 0 < B) (w₁ w₂ : Fin n →₀ ℕ)
    (hw₁ : ∀ i : Fin n, w₁ i < B) (hw₂ : ∀ i : Fin n, w₂ i < B)
    (heq : ∑ i : Fin n, w₁ i * B ^ i.1 = ∑ i : Fin n, w₂ i * B ^ i.1) :
    w₁ = w₂ := by
  by_contra hne
  let diff := Finset.univ.filter (fun i : Fin n => w₁ i ≠ w₂ i)
  have hne_diff : diff.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hne
    ext i
    by_contra hi
    have hmem : i ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [h0] at hmem
    exact Finset.notMem_empty i hmem
  let im := diff.max' hne_diff
  have him_mem : im ∈ diff := Finset.max'_mem diff hne_diff
  have him_ne : w₁ im ≠ w₂ im := (Finset.mem_filter.mp him_mem).2
  have hgt_eq : ∀ i : Fin n, im < i → w₁ i = w₂ i := fun i hi => by
    by_contra hni
    have hle := Finset.le_max' diff i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩)
    exact absurd hi (not_lt_of_ge hle)
  have hsplit : ∀ w : Fin n →₀ ℕ,
      ∑ i : Fin n, w i * B ^ i.1 =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < im.1), w i * B ^ i.1) +
        w im * B ^ im.1 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w i * B ^ i.1) := by
    intro w
    have h1 : (Finset.univ : Finset (Fin n)) =
        Finset.univ.filter (fun i => i.1 < im.1) ∪ ({im} ∪ Finset.univ.filter (fun i => im < i)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, Fin.lt_def, true_iff]
      omega
    have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin n => i.1 < im.1))
        ({im} ∪ Finset.univ.filter (fun i : Fin n => im < i)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1
      rcases Finset.mem_union.mp hi2 with hi2' | hi2'
      · rw [Finset.mem_singleton] at hi2'; subst hi2'; omega
      · rw [Finset.mem_filter] at hi2'; exact absurd hi2'.2 (not_lt_of_gt hi1.2)
    have hdisj2 : Disjoint ({im} : Finset (Fin n)) (Finset.univ.filter (fun i : Fin n => im < i)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_filter]
      exact fun h => absurd h.2 (lt_irrefl _)
    conv_lhs =>
      rw [h1, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, ← add_assoc]
  rw [hsplit w₁, hsplit w₂] at heq
  have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w₁ i * B ^ i.1 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => im < i), w₂ i * B ^ i.1 :=
    Finset.sum_congr rfl fun i hi => by
      rw [hgt_eq i (Finset.mem_filter.mp hi).2]
  rw [htail] at heq
  have hlow1 := sum_pow_lt B hB im.1 w₁ fun i _ => hw₁ i
  have hlow2 := sum_pow_lt B hB im.1 w₂ fun i _ => hw₂ i
  rcases lt_or_gt_of_ne him_ne with hlt | hlt
  · have hmul : w₁ im * B ^ im.1 + B ^ im.1 ≤ w₂ im * B ^ im.1 := by
      calc w₁ im * B ^ im.1 + B ^ im.1 = (w₁ im + 1) * B ^ im.1 := by ring
        _ ≤ w₂ im * B ^ im.1 := Nat.mul_le_mul_right _ hlt
    omega
  · have hmul : w₂ im * B ^ im.1 + B ^ im.1 ≤ w₁ im * B ^ im.1 := by
      calc w₂ im * B ^ im.1 + B ^ im.1 = (w₂ im + 1) * B ^ im.1 := by ring
        _ ≤ w₁ im * B ^ im.1 := Nat.mul_le_mul_right _ hlt
    omega

private lemma assSet_monomial_is_monomPrime {n : ℕ} (K : Type) [Field K]
    (J : Ideal (MvPolynomial (Fin n) K))
    (hJ_mon : ∀ f ∈ J, ∀ v ∈ f.support, MvPolynomial.monomial v (1 : K) ∈ J)
    (P : Ideal (MvPolynomial (Fin n) K))
    (hP : P ∈ Audit.A1673.assSet J) :
    ∃ A : Finset (Fin n), P = Audit.A1673.monomPrime K A := by
  letI : DecidableEq K := Classical.decEq K
  let R := MvPolynomial (Fin n) K
  letI : DecidablePred (fun v : Fin n →₀ ℕ => MvPolynomial.monomial v (1 : K) ∈ J) :=
    Classical.decPred _
  letI : DecidablePred (fun w : Fin n →₀ ℕ => MvPolynomial.monomial w (1 : K) ∈ P) :=
    Classical.decPred _
  letI : DecidablePred (fun i : Fin n => (MvPolynomial.X i : R) ∈ P) :=
    Classical.decPred _
  rw [Audit.A1673.assSet, associatedPrimes, Set.mem_ofPred_eq, isAssociatedPrime_iff] at hP
  obtain ⟨hPrime, x, hcol⟩ := hP
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hP_mon : ∀ k : ℕ, ∀ f0 : R,
      P = Submodule.colon (⊥ : Submodule R (R ⧸ J)) {Ideal.Quotient.mk J f0} →
      (f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J)).card = k →
      ∀ g ∈ P, ∀ u ∈ g.support, MvPolynomial.monomial u (1 : K) ∈ P := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro f0 hf0_col hf0_card g hgP u hu
      let f_out : R := ∑ v ∈ f0.support with MvPolynomial.monomial v (1 : K) ∉ J,
        MvPolynomial.monomial v (f0.coeff v)
      have hf_diff : f0 - f_out ∈ J := by
        have hdecomp : f0 = ∑ v ∈ f0.support, MvPolynomial.monomial v (f0.coeff v) :=
          (MvPolynomial.support_sum_monomial_coeff f0).symm
        have hsub : f0 - f_out = ∑ v ∈ f0.support with MvPolynomial.monomial v (1 : K) ∈ J,
            MvPolynomial.monomial v (f0.coeff v) := by
          apply sub_eq_iff_eq_add.mpr
          conv_lhs => rw [hdecomp]
          rw [← Finset.sum_filter_add_sum_filter_not f0.support
            (fun v => MvPolynomial.monomial v (1 : K) ∈ J)]
        rw [hsub]
        refine Ideal.sum_mem _ fun v hv => ?_
        have hvJ : MvPolynomial.monomial v (1 : K) ∈ J := (Finset.mem_filter.mp hv).2
        rw [show MvPolynomial.monomial v (f0.coeff v) =
            MvPolynomial.C (f0.coeff v) * MvPolynomial.monomial v (1 : K) by
          rw [MvPolynomial.C_mul_monomial, mul_one]]
        exact J.mul_mem_left _ hvJ
      have hmk_eq : Ideal.Quotient.mk J f0 = Ideal.Quotient.mk J f_out :=
        Ideal.Quotient.eq.mpr hf_diff
      rw [hmk_eq] at hf0_col
      have hf_out_not_J : f_out ∉ J := by
        intro hmem
        have hx0 : Ideal.Quotient.mk J f_out = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        have h1 : (1 : R) ∈ P := by
          rw [hf0_col, Submodule.mem_colon_singleton, one_smul, hx0]
          exact Submodule.zero_mem _
        exact hPrime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
      have hf_out_ne : f_out.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        apply hf_out_not_J
        rw [MvPolynomial.support_eq_empty.mp h0]
        exact J.zero_mem
      have hf_out_supp : f_out.support ⊆ f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J) := by
        intro v hv
        by_contra hnot
        have h0 : f_out.coeff v = 0 := by
          dsimp [f_out]
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun w hw => ?_
          have hne : w ≠ v := fun h => hnot (h ▸ hw)
          rw [MvPolynomial.coeff_monomial]; simp [hne]
        exact MvPolynomial.mem_support_iff.mp hv h0
      by_contra hu_not
      let g_bad : R := ∑ w ∈ g.support with MvPolynomial.monomial w (1 : K) ∉ P,
        MvPolynomial.monomial w (g.coeff w)
      have hg_diff : g - g_bad ∈ P := by
        have hdecomp : g = ∑ w ∈ g.support, MvPolynomial.monomial w (g.coeff w) :=
          (MvPolynomial.support_sum_monomial_coeff g).symm
        have hsub : g - g_bad = ∑ w ∈ g.support with MvPolynomial.monomial w (1 : K) ∈ P,
            MvPolynomial.monomial w (g.coeff w) := by
          apply sub_eq_iff_eq_add.mpr
          conv_lhs => rw [hdecomp]
          rw [← Finset.sum_filter_add_sum_filter_not g.support
            (fun w => MvPolynomial.monomial w (1 : K) ∈ P)]
        rw [hsub]
        refine Ideal.sum_mem _ fun w hw => ?_
        have hwP : MvPolynomial.monomial w (1 : K) ∈ P := (Finset.mem_filter.mp hw).2
        rw [show MvPolynomial.monomial w (g.coeff w) =
            MvPolynomial.C (g.coeff w) * MvPolynomial.monomial w (1 : K) by
          rw [MvPolynomial.C_mul_monomial, mul_one]]
        exact P.mul_mem_left _ hwP
      have hg_bad_P : g_bad ∈ P := by
        have h := P.sub_mem hgP hg_diff
        simpa using h
      have hu_in_gbad : u ∈ g_bad.support := by
        rw [MvPolynomial.mem_support_iff]
        dsimp [g_bad]
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single u]
        · rw [MvPolynomial.coeff_monomial]; simp
          exact MvPolynomial.mem_support_iff.mp hu
        · intro w _ hwu
          rw [MvPolynomial.coeff_monomial]; simp [hwu]
        · intro hu'
          exact absurd (Finset.mem_filter.mpr ⟨hu, hu_not⟩) hu'
      have hg_bad_ne : g_bad.support.Nonempty := ⟨u, hu_in_gbad⟩
      have hg_bad_supp : ∀ w ∈ g_bad.support, MvPolynomial.monomial w (1 : K) ∉ P := by
        intro w hw
        by_contra hP_mem
        have h0 : g_bad.coeff w = 0 := by
          dsimp [g_bad]
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun y hy => ?_
          have hne : y ≠ w := fun h => (Finset.mem_filter.mp hy).2 (h ▸ hP_mem)
          rw [MvPolynomial.coeff_monomial]; simp [hne]
        exact MvPolynomial.mem_support_iff.mp hw h0
      let S := g_bad.support ∪ f_out.support
      let B : ℕ := S.sup (fun w => Finset.univ.sup (fun i : Fin n => w i)) + 1
      have hB : 0 < B := Nat.succ_pos _
      let wt (w : Fin n →₀ ℕ) : ℕ := ∑ i : Fin n, w i * B ^ i.1
      have hB_lt : ∀ w ∈ S, ∀ i : Fin n, w i < B := fun w hw i => by
        have h1 : w i ≤ Finset.univ.sup (fun j : Fin n => w j) :=
          Finset.le_sup (f := fun j : Fin n => w j) (Finset.mem_univ i)
        have h2 : Finset.univ.sup (fun j : Fin n => w j) ≤
            S.sup (fun w => Finset.univ.sup (fun j : Fin n => w j)) :=
          Finset.le_sup (f := fun w => Finset.univ.sup (fun j : Fin n => w j)) hw
        omega
      have hwt_add : ∀ w₁ w₂ : Fin n →₀ ℕ, wt (w₁ + w₂) = wt w₁ + wt w₂ := fun w₁ w₂ => by
        dsimp [wt]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (w₁ i + w₂ i) * B ^ i.1 = w₁ i * B ^ i.1 + w₂ i * B ^ i.1
        rw [add_mul]
      obtain ⟨u_max, hu_max_mem, hu_max_wt⟩ := Finset.exists_mem_eq_sup g_bad.support hg_bad_ne wt
      obtain ⟨v_max, hv_max_mem, hv_max_wt⟩ := Finset.exists_mem_eq_sup f_out.support hf_out_ne wt
      have hprod_coeff : (g_bad * f_out).coeff (u_max + v_max) = g_bad.coeff u_max * f_out.coeff v_max := by
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_single (u_max, v_max) ?_ ?_
        · rintro ⟨w₁, w₂⟩ hw hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hw
          by_cases hw1 : g_bad.coeff w₁ = 0
          · rw [hw1, zero_mul]
          · by_cases hw2 : f_out.coeff w₂ = 0
            · rw [hw2, mul_zero]
            · exfalso
              have hmem1 : w₁ ∈ g_bad.support := MvPolynomial.mem_support_iff.mpr hw1
              have hmem2 : w₂ ∈ f_out.support := MvPolynomial.mem_support_iff.mpr hw2
              have hle1 : wt w₁ ≤ wt u_max := by
                rw [← hu_max_wt]
                exact Finset.le_sup hmem1
              have hle2 : wt w₂ ≤ wt v_max := by
                rw [← hv_max_wt]
                exact Finset.le_sup hmem2
              have hsum_wt : wt w₁ + wt w₂ = wt u_max + wt v_max := by
                rw [← hwt_add, ← hwt_add, hw]
              have hw1_wt : wt w₁ = wt u_max := by omega
              have hw2_wt : wt w₂ = wt v_max := by omega
              have hw1_eq : w₁ = u_max := weight_inj B hB w₁ u_max
                (hB_lt w₁ (Finset.mem_union_left _ hmem1))
                (hB_lt u_max (Finset.mem_union_left _ hu_max_mem)) hw1_wt
              have hw2_eq : w₂ = v_max := weight_inj B hB w₂ v_max
                (hB_lt w₂ (Finset.mem_union_right _ hmem2))
                (hB_lt v_max (Finset.mem_union_right _ hv_max_mem)) hw2_wt
              exact hne (Prod.ext hw1_eq hw2_eq)
        · intro hnot
          exfalso
          exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
      have hprod_in_supp : u_max + v_max ∈ (g_bad * f_out).support := by
        rw [MvPolynomial.mem_support_iff, hprod_coeff]
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hu_max_mem)
          (MvPolynomial.mem_support_iff.mp hv_max_mem)
      have hprod_in_J : g_bad * f_out ∈ J := by
        have hx0 : g_bad • Ideal.Quotient.mk J f_out ∈ (⊥ : Submodule R (R ⧸ J)) := by
          rw [← Submodule.mem_colon_singleton, ← hf0_col]
          exact hg_bad_P
        rw [Submodule.mem_bot] at hx0
        exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
      have huv_in_J : MvPolynomial.monomial (u_max + v_max) (1 : K) ∈ J :=
        hJ_mon (g_bad * f_out) hprod_in_J (u_max + v_max) hprod_in_supp
      let m : R := MvPolynomial.monomial u_max (1 : K)
      have hm_not_P : m ∉ P := hg_bad_supp u_max hu_max_mem
      let f_next : R := m * f_out
      have hfnext_col : P = Submodule.colon (⊥ : Submodule R (R ⧸ J)) {Ideal.Quotient.mk J f_next} := by
        apply le_antisymm
        · intro q hqP
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
          change Ideal.Quotient.mk J (q * f_next) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          have hqf : q * f_out ∈ J := by
            have hx0 : q • Ideal.Quotient.mk J f_out ∈ (⊥ : Submodule R (R ⧸ J)) := by
              rw [← Submodule.mem_colon_singleton, ← hf0_col]
              exact hqP
            rw [Submodule.mem_bot] at hx0
            exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
          rw [show q * f_next = m * (q * f_out) by dsimp [f_next]; ring]
          exact J.mul_mem_left m hqf
        · intro q hq
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hq
          change Ideal.Quotient.mk J (q * f_next) = 0 at hq
          rw [Ideal.Quotient.eq_zero_iff_mem] at hq
          have hqm_P : q * m ∈ P := by
            rw [hf0_col, Submodule.mem_colon_singleton, Submodule.mem_bot]
            change Ideal.Quotient.mk J ((q * m) * f_out) = 0
            rw [mul_assoc]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
          rcases hPrime.mem_or_mem hqm_P with hqP | hmP
          · exact hqP
          · exact absurd hmP hm_not_P
      have hcard_lt : (f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J)).card < k := by
        have hsub : f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J) ⊆
            (f_out.support.erase v_max).image (fun v => u_max + v) := by
          intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨hw_supp, hw_not_J⟩ := hw
          have hm_add := MvPolynomial.support_mul m f_out hw_supp
          rcases Finset.mem_add.mp hm_add with ⟨u1, hu1, v1, hv1, rfl⟩
          have hu1_eq : u1 = u_max := by
            dsimp [m] at hu1
            simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hu1
            exact hu1
          subst hu1_eq
          have hv1_ne : v1 ≠ v_max := by
            intro h
            subst h
            exact hw_not_J huv_in_J
          exact Finset.mem_image.mpr ⟨v1, Finset.mem_erase.mpr ⟨hv1_ne, hv1⟩, rfl⟩
        calc (f_next.support.filter (fun w => MvPolynomial.monomial w (1 : K) ∉ J)).card
            ≤ ((f_out.support.erase v_max).image (fun v => u_max + v)).card := Finset.card_le_card hsub
          _ ≤ (f_out.support.erase v_max).card := Finset.card_image_le
          _ < f_out.support.card := Finset.card_erase_lt_of_mem hv_max_mem
          _ ≤ (f0.support.filter (fun v => MvPolynomial.monomial v (1 : K) ∉ J)).card :=
            Finset.card_le_card hf_out_supp
          _ = k := hf0_card
      exact hu_not (ih _ hcard_lt f_next hfnext_col rfl g hgP u hu)
  have hP_is_mon : ∀ g ∈ P, ∀ u ∈ g.support, MvPolynomial.monomial u (1 : K) ∈ P :=
    hP_mon _ f hcol rfl
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => MvPolynomial.X i ∈ P)
  refine ⟨A, le_antisymm ?_ ?_⟩
  · intro g hgP
    rw [mem_monomPrime_iff]
    intro u hu
    have hmonP : MvPolynomial.monomial u (1 : K) ∈ P := hP_is_mon g hgP u hu
    rw [← prod_X_pow_univ K u] at hmonP
    by_contra hnone
    push Not at hnone
    have hex : ∃ i : Fin n, u i ≠ 0 ∧ (MvPolynomial.X i : R) ∈ P := by
      have hp := hPrime.prod_mem_iff.mp hmonP
      obtain ⟨i, _, hi⟩ := hp
      by_cases hui : u i = 0
      · exfalso
        rw [hui, pow_zero] at hi
        exact hPrime.ne_top (Ideal.eq_top_of_isUnit_mem P hi isUnit_one)
      · exact ⟨i, hui, hPrime.mem_of_pow_mem _ hi⟩
    obtain ⟨i, hui_ne, hiP⟩ := hex
    have hle0 := hnone i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiP⟩)
    omega
  · unfold Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
    rw [Ideal.span_le]
    rintro _ ⟨i, hiA, rfl⟩
    rw [Finset.mem_coe] at hiA
    exact (Finset.mem_filter.mp hiA).2

private lemma mem_VStar_veronese_iff {n d : ℕ} (K : Type) [Field K] (a : Fin n → ℕ)
    (hd1 : 1 < d) (A : Finset (Fin n)) :
    Audit.A1673.monomPrime K A ∈ Audit.A1673.VStar (Audit.A1673.veroneseIdeal K d a) ↔
      ∑ i ∈ Finset.univ \ A, a i ≤ d - 1 := by
  letI : DecidableEq K := Classical.decEq K
  constructor
  · intro hmem
    obtain ⟨_, hle⟩ := hmem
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
    have hu_I : Audit.A1673.monomOf K u ∈ Audit.A1673.veroneseIdeal K d a := by
      unfold Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
      exact Ideal.subset_span ⟨u, hua, husum, rfl⟩
    have hu_P := (mem_monomPrime_iff K A _).mp (hle hu_I)
    have hsupp_mem : Finsupp.equivFunOnFinite.symm u ∈ (Audit.A1673.monomOf K u).support := by
      rw [monomOf_eq_monomial]
      simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton_self]
    obtain ⟨i, hiA, hi_pos⟩ := hu_P _ hsupp_mem
    have hui : u i ≤ 0 := by simpa [u_max, hiA] using (hub i).2
    change 0 < u i at hi_pos
    omega
  · intro hcomp_le
    refine ⟨⟨A, rfl⟩, ?_⟩
    unfold Audit.A1673.veroneseIdeal Audit.A1673.veroneseIdealOn
    rw [Ideal.span_le]
    rintro _ ⟨u, hua, husum, rfl⟩
    rw [SetLike.mem_coe, mem_monomPrime_iff]
    intro v hv
    rw [monomOf_eq_monomial] at hv
    simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hv
    subst hv
    by_contra hnone
    push Not at hnone
    have huA : ∀ i ∈ A, u i = 0 := fun i hi => Nat.eq_zero_of_le_zero (hnone i hi)
    have hsum_le : ∑ i : Fin n, u i ≤ ∑ i ∈ Finset.univ \ A, a i := by
      rw [← Finset.sum_sdiff (Finset.subset_univ A)]
      have h1 : ∑ i ∈ A, u i = 0 := Finset.sum_eq_zero fun i hi => huA i hi
      have h2 : ∑ i ∈ Finset.univ \ A, u i ≤ ∑ i ∈ Finset.univ \ A, a i :=
        Finset.sum_le_sum fun i _ => hua i
      rw [h1, add_zero]
      exact h2
    omega

private lemma monomPrime_mem_assSet_veronese_iff {n d : ℕ} (K : Type) [Field K]
    (a : Fin n → ℕ) (A : Finset (Fin n)) (hn : 1 ≤ n)
    (hd_sum : d < ∑ i : Fin n, a i) (hd1 : 1 < d) (ha_pos : ∀ i : Fin n, 1 ≤ a i) :
    Audit.A1673.monomPrime K A ∈ Audit.A1673.assSet (Audit.A1673.veroneseIdeal K d a) ↔
      d - 1 + A.card ≤ ∑ i : Fin n, a i ∧ ∑ i ∈ Finset.univ \ A, a i ≤ d - 1 := by
  letI : DecidableEq K := Classical.decEq K
  let R := MvPolynomial (Fin n) K
  let I := Audit.A1673.veroneseIdeal K d a
  let P := Audit.A1673.monomPrime K A
  have hPrime : P.IsPrime := monomPrime_isPrime K A
  constructor
  · intro hP
    rw [Audit.A1673.assSet, associatedPrimes, Set.mem_ofPred_eq,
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
          · simp [Finsupp.coe_add, Pi.add_apply, hji]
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
            · simp [Finsupp.coe_add, Pi.add_apply, hji]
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
            rw [hmem]; simp
          simp at h0
        have hP_bot : P = ⊥ := by
          unfold P Audit.A1673.monomPrime Audit.A1673.monomPrimeOn
          simp [hA]
        rw [hP_bot, le_bot_iff] at hI_le_P
        exact absurd hI_le_P hI_ne_bot
    have hcomp_le : ∑ j ∈ Finset.univ \ A, a j ≤ d - 1 :=
      (mem_VStar_veronese_iff K a hd1 A).mp ⟨⟨A, rfl⟩, hI_le_P⟩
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
          rw [monomOf_eq_monomial] at hw₂
          simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hw₂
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

private lemma prove_claim_13 : Audit.A1673.claim_13 := by
  intro n d K _ a hn ⟨hd_sum, hd1, ha_pos⟩
  let I := Audit.A1673.veroneseIdeal K d a
  have hpow_ass : ∀ m : ℕ, n ≤ m → 1 ≤ m →
      Audit.A1673.assSet (I ^ m) = Audit.A1673.VStar I := by
    intro m hm_n hm1
    have hpow_eq : I ^ m = Audit.A1673.veroneseIdeal K (m * d) (fun i => m * a i) :=
      veroneseIdeal_pow K a hm1
    have hmd_sum : m * d < ∑ i : Fin n, m * a i := by
      rw [← Finset.mul_sum]
      exact Nat.mul_lt_mul_of_pos_left hd_sum hm1
    have hmd1 : 1 < m * d := by nlinarith
    have hma_pos : ∀ i : Fin n, 1 ≤ m * a i := fun i => by have := ha_pos i; nlinarith
    have hJ_mon : ∀ f ∈ Audit.A1673.veroneseIdeal K (m * d) (fun i => m * a i),
        ∀ v ∈ f.support, MvPolynomial.monomial v (1 : K) ∈
          Audit.A1673.veroneseIdeal K (m * d) (fun i => m * a i) := by
      letI : DecidableEq K := Classical.decEq K
      intro f hf v hv
      rw [veroneseIdeal_mem_iff] at hf ⊢
      intro w hw
      simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hw
      rw [hw]
      exact hf v hv
    ext P
    constructor
    · intro hP
      rw [hpow_eq] at hP
      obtain ⟨A, rfl⟩ := assSet_monomial_is_monomPrime K _ hJ_mon P hP
      rw [monomPrime_mem_assSet_veronese_iff K (fun i => m * a i) A hn hmd_sum hmd1 hma_pos] at hP
      rw [mem_VStar_veronese_iff K a hd1 A]
      have hcomp_mul : m * ∑ i ∈ Finset.univ \ A, a i ≤ m * d - 1 := by
        calc m * ∑ i ∈ Finset.univ \ A, a i = ∑ i ∈ Finset.univ \ A, m * a i := Finset.mul_sum _ _ _
          _ ≤ m * d - 1 := hP.2
      by_contra hgt
      push Not at hgt
      have h1 : m * d ≤ m * ∑ i ∈ Finset.univ \ A, a i := Nat.mul_le_mul_left m (by omega)
      omega
    · intro hP
      obtain ⟨⟨A, rfl⟩, hle⟩ := hP
      have hcomp := (mem_VStar_veronese_iff K a hd1 A).mp ⟨⟨A, rfl⟩, hle⟩
      rw [hpow_eq, monomPrime_mem_assSet_veronese_iff K (fun i => m * a i) A hn hmd_sum hmd1 hma_pos]
      constructor
      · have hA_le : A.card ≤ n := by simpa using Finset.card_le_univ A
        have hsum_eq : ∑ i : Fin n, m * a i = m * ∑ i : Fin n, a i := (Finset.mul_sum _ _ _).symm
        have hgap : m ≤ m * (∑ i : Fin n, a i - d) :=
          Nat.le_mul_of_pos_right m (by omega)
        have hmul_eq : m * ∑ i : Fin n, a i = m * d + m * (∑ i : Fin n, a i - d) := by
          rw [← mul_add, Nat.add_sub_cancel' hd_sum.le]
        omega
      · have hmul : ∑ i ∈ Finset.univ \ A, m * a i = m * ∑ i ∈ Finset.univ \ A, a i :=
          (Finset.mul_sum _ _ _).symm
        have h1 : m * ∑ i ∈ Finset.univ \ A, a i ≤ m * (d - 1) := Nat.mul_le_mul_left m hcomp
        have h2 : m * (d - 1) + m = m * d := by
          calc m * (d - 1) + m = m * (d - 1 + 1) := by ring
            _ = m * d := by rw [Nat.sub_add_cancel hd1.le]
        omega
  ext P
  constructor
  · rintro ⟨k₁, _, hstab, hPk⟩
    have hm_n : n ≤ max k₁ n := le_max_right _ _
    have hm1 : 1 ≤ max k₁ n := le_trans hn hm_n
    rw [← hstab (max k₁ n) (le_max_left _ _)] at hPk
    exact (hpow_ass (max k₁ n) hm_n hm1).subset hPk
  · intro hP
    refine ⟨n, hn, fun m hm => ?_, (hpow_ass n le_rfl hn).symm.subset hP⟩
    rw [hpow_ass m hm (hn.trans hm), hpow_ass n le_rfl hn]

theorem solution : Audit.A1673.claim_15 := by
  intro n d K _ a hn ⟨hd_sum, hd1, ha_pos⟩
  let I := Audit.A1673.veroneseIdeal K d a
  have h13 : Audit.A1673.assInf I = Audit.A1673.VStar I :=
    prove_claim_13 n d K a hn ⟨hd_sum, hd1, ha_pos⟩
  have hmax : Audit.A1673.monomPrime K (Finset.univ : Finset (Fin n)) ∈ Audit.A1673.assSet I ↔
      d - 1 + n ≤ ∑ i : Fin n, a i := by
    rw [monomPrime_mem_assSet_veronese_iff K a Finset.univ hn hd_sum hd1 ha_pos]
    simp only [Finset.card_univ, Fintype.card_fin, Finset.sdiff_self, Finset.sum_empty,
      Nat.zero_le, and_true]
  have heq_iff : Audit.A1673.assSet I = Audit.A1673.assInf I ↔
      d - 1 + n ≤ ∑ i : Fin n, a i := by
    constructor
    · intro h
      have hV : Audit.A1673.monomPrime K (Finset.univ : Finset (Fin n)) ∈ Audit.A1673.VStar I := by
        rw [mem_VStar_veronese_iff K a hd1 Finset.univ, Finset.sdiff_self, Finset.sum_empty]
        exact Nat.zero_le _
      rw [← h13, ← h] at hV
      exact hmax.mp hV
    · intro hle
      rw [h13]
      have hJ_mon : ∀ f ∈ I, ∀ v ∈ f.support, MvPolynomial.monomial v (1 : K) ∈ I := by
        letI : DecidableEq K := Classical.decEq K
        intro f hf v hv
        rw [veroneseIdeal_mem_iff] at hf ⊢
        intro w hw
        simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte,
          Finset.mem_singleton] at hw
        rw [hw]
        exact hf v hv
      ext P
      constructor
      · intro hP
        obtain ⟨A, rfl⟩ := assSet_monomial_is_monomPrime K I hJ_mon P hP
        rw [monomPrime_mem_assSet_veronese_iff K a A hn hd_sum hd1 ha_pos] at hP
        exact (mem_VStar_veronese_iff K a hd1 A).mpr hP.2
      · intro hP
        obtain ⟨⟨A, rfl⟩, hsub⟩ := hP
        have hcomp := (mem_VStar_veronese_iff K a hd1 A).mp ⟨⟨A, rfl⟩, hsub⟩
        rw [monomPrime_mem_assSet_veronese_iff K a A hn hd_sum hd1 ha_pos]
        refine ⟨?_, hcomp⟩
        have hA_le : A.card ≤ n := by simpa using Finset.card_le_univ A
        omega
  exact ⟨hmax.trans heq_iff.symm, heq_iff⟩

end Sub.S2218

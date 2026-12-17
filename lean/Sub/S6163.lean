import Audit.A4637

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6163

open scoped BigOperators

theorem prove_claim_5 : Audit.A4637.claim_5 := by
  classical
  intro t _ht n hn hf
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hgeo (x : ℝ) (hx : x ≠ 0) (a : ℕ) :
      (∑ j ∈ Finset.range (a + 1), x ^ j) =
        x ^ a * ∑ j ∈ Finset.range (a + 1), 1 / x ^ j := by
    calc
      (∑ j ∈ Finset.range (a + 1), x ^ j) =
          ∑ j ∈ Finset.range (a + 1), x ^ (a + 1 - 1 - j) :=
        (Finset.sum_range_reflect (fun j : ℕ => x ^ j) (a + 1)).symm
      _ = x ^ a * ∑ j ∈ Finset.range (a + 1), 1 / x ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hja : j ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have he : a + 1 - 1 - j = a - j := by omega
        rw [he, ← mul_div_assoc, mul_one]
        apply (eq_div_iff (pow_ne_zero j hx)).2
        rw [← pow_add, Nat.sub_add_cancel hja]
  have hs :
      Audit.A4637.divisorSum n =
        ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1),
          (p : ℝ) ^ j := by
    calc
      Audit.A4637.divisorSum n = (ArithmeticFunction.sigma 1 n : ℝ) := by
        simp only [Audit.A4637.divisorSum,
          ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
      _ = _ := by
        simpa only [Nat.mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow] using
          congrArg (fun m : ℕ => (m : ℝ))
            (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
              (k := 1) hn0)
  have hnprod :
      (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun m : ℕ => (m : ℝ)) (Nat.prod_primeFactors_pow_factorization hn0)
  calc
    Audit.A4637.divisorSum n =
        ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1),
          (p : ℝ) ^ j := hs
    _ ≤ ∏ p ∈ n.primeFactors,
          (p : ℝ) ^ n.factorization p *
            (∑ j ∈ Finset.range t, 1 / (p : ℝ) ^ j) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        positivity
      · intro p hp
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpR : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
        have hlt : n.factorization p < t := by
          apply lt_of_not_ge
          intro hle
          exact hf p hprime ((hprime.pow_dvd_iff_le_factorization hn0).2 hle)
        have hlen : n.factorization p + 1 ≤ t := Nat.succ_le_of_lt hlt
        rw [hgeo (p : ℝ) (ne_of_gt hpR) (n.factorization p)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlen)
        intro j _ _
        positivity
    _ = Audit.A4637.dedekind t n := by
      rw [Audit.A4637.dedekind, Finset.prod_mul_distrib, ← hnprod]

private theorem firstPrimes_mono_a4637 : Monotone Audit.A4637.firstPrimesProduct := by
  intro a b hab
  unfold Audit.A4637.firstPrimesProduct
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hab)
    (fun i _ _ => (Nat.prime_nth_prime i).one_lt.le)

private theorem firstPrimes_factors_a4637 (k : ℕ) :
    (Audit.A4637.firstPrimesProduct k).primeFactors =
      (Finset.range k).image (Nat.nth Nat.Prime) := by
  have hprod : Audit.A4637.firstPrimesProduct k =
      ∏ p ∈ (Finset.range k).image (Nat.nth Nat.Prime), p := by
    symm
    exact Finset.prod_image (fun x _ y _ h =>
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  rw [hprod]
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  exact Nat.prime_nth_prime j

private theorem nth_le_sorted_primes_a4637 {r : ℕ} (q : Fin r ↪o ℕ)
    (hq : ∀ i, (q i).Prime) (i : Fin r) : Nat.nth Nat.Prime i ≤ q i := by
  obtain ⟨j, hj⟩ := i
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    apply (Nat.isLeast_nth_of_infinite Nat.infinite_setOfPred_prime j).2
    refine ⟨hq ⟨j, hj⟩, ?_⟩
    intro u hu
    exact (ih u hu (hu.trans hj)).trans_lt
      (q.strictMono (show (⟨u, hu.trans hj⟩ : Fin r) < ⟨j, hj⟩ from hu))

private noncomputable def primeTerm_a4637 (t p : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t, 1 / (p : ℝ) ^ j

private theorem primeTerm_one_le_a4637 {t : ℕ} (ht : 0 < t) (p : ℕ) :
    1 ≤ primeTerm_a4637 t p := by
  unfold primeTerm_a4637
  have h := Finset.single_le_sum
    (f := fun j : ℕ => (1 : ℝ) / (p : ℝ) ^ j)
    (fun j _ => by positivity) (Finset.mem_range.mpr ht)
  simpa using h

private theorem primeTerm_antitone_a4637 (t : ℕ) {a b : ℕ}
    (ha : 0 < a) (hab : a ≤ b) : primeTerm_a4637 t b ≤ primeTerm_a4637 t a := by
  unfold primeTerm_a4637
  apply Finset.sum_le_sum
  intro j _
  have hpos : 0 < (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  exact one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hab' _)

theorem prove_claim_6 : Audit.A4637.claim_6 := by
  classical
  intro t ht k hk n hkn hn
  let r := n.primeFactors.card
  let q : Fin r ↪o ℕ := n.primeFactors.orderEmbOfFin rfl
  have hqmem (i : Fin r) : q i ∈ n.primeFactors :=
    Finset.orderEmbOfFin_mem _ rfl i
  have hqprime (i : Fin r) : (q i).Prime := Nat.prime_of_mem_primeFactors (hqmem i)
  have hqmap : Finset.map q.toEmbedding Finset.univ = n.primeFactors :=
    Finset.map_orderEmbOfFin_univ _ rfl
  have hqprod {M : Type} [CommMonoid M] (f : ℕ → M) :
      (∏ i : Fin r, f (q i)) = ∏ p ∈ n.primeFactors, f p := by
    rw [← hqmap, Finset.prod_map]
    rfl
  have hrank (i : Fin r) : Nat.nth Nat.Prime i ≤ q i :=
    nth_le_sorted_primes_a4637 q hqprime i
  have h6k : 6 ≤ Audit.A4637.firstPrimesProduct k := by
    have h6 : Audit.A4637.firstPrimesProduct 2 = 6 := by
      norm_num [Audit.A4637.firstPrimesProduct, Finset.prod_range_succ,
        Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    rw [← h6]
    exact firstPrimes_mono_a4637 hk
  have hnpos : 0 < n := (by omega)
  have hprodle : Audit.A4637.firstPrimesProduct r ≤ n := by
    calc
      Audit.A4637.firstPrimesProduct r = ∏ i : Fin r, Nat.nth Nat.Prime i := by
        exact (Fin.prod_univ_eq_prod_range (Nat.nth Nat.Prime) r).symm
      _ ≤ ∏ i : Fin r, q i := Finset.prod_le_prod (fun i _ => hrank i)
      _ = ∏ p ∈ n.primeFactors, p := hqprod id
      _ ≤ n := Nat.le_of_dvd hnpos (Nat.prod_primeFactors_dvd n)
  have hrk : r ≤ k := by
    by_contra! h
    exact (not_lt_of_ge ((firstPrimes_mono_a4637 (Nat.succ_le_of_lt h)).trans hprodle)) hn
  have hnum :
      (∏ p ∈ n.primeFactors, primeTerm_a4637 t p) ≤
        ∏ p ∈ (Audit.A4637.firstPrimesProduct k).primeFactors, primeTerm_a4637 t p := by
    calc
      (∏ p ∈ n.primeFactors, primeTerm_a4637 t p) =
          ∏ i : Fin r, primeTerm_a4637 t (q i) := (hqprod _).symm
      _ ≤ ∏ i : Fin r, primeTerm_a4637 t (Nat.nth Nat.Prime i) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact (primeTerm_one_le_a4637 (by omega) _).trans' zero_le_one
        · intro i _
          exact primeTerm_antitone_a4637 _ (Nat.prime_nth_prime _).pos (hrank i)
      _ = ∏ i ∈ Finset.range r, primeTerm_a4637 t (Nat.nth Nat.Prime i) :=
        Fin.prod_univ_eq_prod_range (fun i => primeTerm_a4637 t (Nat.nth Nat.Prime i)) r
      _ ≤ ∏ i ∈ Finset.range k, primeTerm_a4637 t (Nat.nth Nat.Prime i) := by
        apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono hrk)
        · intro i _
          exact zero_le_one.trans (primeTerm_one_le_a4637 (by omega) _)
        · intro i _ _
          exact primeTerm_one_le_a4637 (by omega) _
      _ = _ := by
        rw [firstPrimes_factors_a4637]
        symm
        exact Finset.prod_image (fun x _ y _ h =>
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  let m := Audit.A4637.firstPrimesProduct k
  have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h6k
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hmpos : 0 < (m : ℝ) := by linarith
  have hnposR : 0 < (n : ℝ) := hmpos.trans_le hmnR
  have hmlog : 1 < Real.log (m : ℝ) :=
    (Real.lt_log_iff_exp_lt hmpos).2 (Real.exp_one_lt_three.trans_le (by linarith))
  have hmlogn : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hmpos hmnR
  have hllpos : 0 < Real.log (Real.log (m : ℝ)) := Real.log_pos hmlog
  have hden : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (zero_lt_one.trans hmlog) hmlogn
  have hnorm (x : ℕ) (hx : (x : ℝ) ≠ 0) :
      Audit.A4637.normalizedPsi t x =
        (∏ p ∈ x.primeFactors, primeTerm_a4637 t p) / Real.log (Real.log (x : ℝ)) := by
    unfold Audit.A4637.normalizedPsi Audit.A4637.dedekind primeTerm_a4637
    exact mul_div_mul_left _ _ hx
  change Audit.A4637.normalizedPsi t n ≤ Audit.A4637.normalizedPsi t m
  rw [hnorm n hnposR.ne', hnorm m hmpos.ne']
  have hnonneg : 0 ≤ ∏ p ∈ n.primeFactors, primeTerm_a4637 t p := by
    apply Finset.prod_nonneg
    intro p _
    exact zero_le_one.trans (primeTerm_one_le_a4637 (by omega) p)
  exact (div_le_div_of_nonneg_left hnonneg hllpos hden).trans
    (div_le_div_of_nonneg_right hnum hllpos.le)

open scoped BigOperators Topology
open Filter

private noncomputable def a4637EulerFactor (t p : ℕ) : ℝ := (1 - 1 / (p : ℝ)^t)⁻¹

private theorem a4637EulerFactor_pos {t p : ℕ} (ht : 0 < t) (hp : p.Prime) :
    0 < 1 - 1 / (p : ℝ)^t := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpow : (1 : ℝ) < (p : ℝ)^t := one_lt_pow₀ h (Nat.ne_of_gt ht)
  have hdiv : (1 : ℝ) / (p : ℝ)^t < 1 := (div_lt_iff₀ (zero_lt_one.trans hpow)).2 (by simpa)
  exact sub_pos.mpr hdiv

private theorem a4637EulerFactor_one_le {t p : ℕ} (ht : 0 < t) (hp : p.Prime) :
    1 ≤ a4637EulerFactor t p := by
  unfold a4637EulerFactor
  rw [← one_div]
  apply (le_div_iff₀ (a4637EulerFactor_pos ht hp)).2
  have : 0 ≤ (1 : ℝ) / (p : ℝ)^t := by positivity
  linarith

private theorem a4637Euler_real {t : ℕ} (ht : 2 ≤ t) :
    HasProd (fun p : Nat.Primes => a4637EulerFactor t p.val) (riemannZeta (t : ℂ)).re := by
  have hs : 1 < (t : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (show 1 < t by omega)
  have hz := riemannZeta_eulerProduct_hasProd hs
  have hz' : HasProd (fun p : Nat.Primes => (a4637EulerFactor t p.val : ℂ))
      (riemannZeta (t : ℂ)) := by
    apply hz.congr_fun
    intro p
    simp [a4637EulerFactor, Complex.cpow_neg, Complex.cpow_natCast, one_div]
  unfold HasProd at hz' ⊢
  simpa only [Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re] using
    (Complex.continuous_re.continuousAt.tendsto.comp hz')

private theorem a4637PrimeFirst_cutoff {k : ℕ} (hk : 0 < k) :
    (Finset.range k).image (Nat.nth Nat.Prime) =
      (Finset.range (Audit.A4637.primeAt k + 1)).filter Nat.Prime := by
  have hi := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  ext p
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
  change (∃ i, i < k ∧ Nat.nth Nat.Prime i = p) ↔
      p < Nat.nth Nat.Prime (k - 1) + 1 ∧ p.Prime
  constructor
  · rintro ⟨i, hi', rfl⟩
    exact ⟨Nat.lt_succ_of_le (hi.monotone (by omega)), Nat.prime_nth_prime i⟩
  · rintro ⟨hcut, hp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
    have hle : Nat.nth Nat.Prime (Nat.count Nat.Prime p) ≤ Nat.nth Nat.Prime (k-1) := by
      rw [Nat.nth_count hp]
      omega
    have := hi.le_iff_le.mp hle
    omega

private theorem a4637PrimeFactors_cutoff {k : ℕ} (hk : 0 < k) :
    (Audit.A4637.firstPrimesProduct k).primeFactors =
      (Finset.range (Audit.A4637.primeAt k + 1)).filter Nat.Prime := by
  have hprod : Audit.A4637.firstPrimesProduct k =
      ∏ p ∈ (Finset.range k).image (Nat.nth Nat.Prime), p := by
    symm
    exact Finset.prod_image (fun _ _ _ _ h =>
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  rw [hprod, ← a4637PrimeFirst_cutoff hk]
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  exact Nat.prime_nth_prime j

private theorem a4637LogPrimorial {k : ℕ} (hk : 0 < k) :
    Real.log (Audit.A4637.firstPrimesProduct k : ℝ) =
      Chebyshev.theta (Audit.A4637.primeAt k : ℝ) := by
  have hs : (Finset.range (Audit.A4637.primeAt k + 1)).filter Nat.Prime =
      (Audit.A4637.primeAt k).primesLE := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE, Nat.lt_succ_iff]
  rw [Chebyshev.theta_eq_sum_primesLE_log, ← hs, ← a4637PrimeFirst_cutoff hk]
  rw [Audit.A4637.firstPrimesProduct, Nat.cast_prod, Real.log_prod]
  · symm
    exact Finset.sum_image (fun _ _ _ _ h =>
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  · intro i _
    exact_mod_cast (Nat.prime_nth_prime i).ne_zero

private theorem a4637FiniteGeom (t : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ j ∈ Finset.range t, 1 / (p : ℝ)^j) =
      (1 - 1 / (p : ℝ)^t) * ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hgt : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hne : 1 - 1 / (p : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt
    ((div_lt_iff₀ hpos).2 (by simpa only [one_mul] using hgt)))
  have hinv : (1 : ℝ) / (1 - 1 / (p : ℝ)) = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp [hpos.ne', hgt.ne', sub_ne_zero.mpr hgt.ne', hne]
  have hgeo := geom_sum_mul_neg ((1 : ℝ) / p) t
  simp only [one_div_pow] at hgeo
  rw [← hinv, mul_one_div]
  exact (eq_div_iff hne).mpr hgeo

private theorem a4637EulerTail {t cutoff : ℕ} (ht : 2 ≤ t) :
    HasProd (fun p : {p : ℕ // p.Prime ∧ cutoff < p} => a4637EulerFactor t p.val)
      ((riemannZeta (t : ℂ)).re /
        ∏ p ∈ (Finset.range (cutoff + 1)).filter Nat.Prime, a4637EulerFactor t p) := by
  classical
  let f : ℕ → ℝ := fun p => if p.Prime then a4637EulerFactor t p else 1
  let g : ℕ → ℝ := fun p => if p.Prime ∧ cutoff < p then a4637EulerFactor t p else 1
  let s := Finset.range (cutoff + 1)
  have hf : HasProd f (riemannZeta (t : ℂ)).re := by
    have h := (hasProd_subtype_iff_mulIndicator
      (s := {p : ℕ | p.Prime}) (f := a4637EulerFactor t)).mp (a4637Euler_real ht)
    apply h.congr_fun
    intro p
    by_cases hp : p.Prime <;> simp [f, Set.mulIndicator, hp]
  have hnon : ∀ p ∈ s, f p ≠ 0 := by
    intro p _
    by_cases hp : p.Prime
    · simpa [f, hp] using (ne_of_gt (zero_lt_one.trans_le
        (a4637EulerFactor_one_le (by omega) hp)))
    · simp [f, hp]
  have hsame : ∀ p ∉ s, f p = g p := by
    intro p hp
    have h := Nat.le_of_not_gt (fun h => hp (Finset.mem_range.mpr h))
    have hcut : cutoff < p := by omega
    simp [f, g, hcut]
  have hprodg : (∏ p ∈ s, g p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    have hcut : ¬ cutoff < p := by
      have := Finset.mem_range.mp hp
      omega
    simp [g, hcut]
  have hprodf : (∏ p ∈ s, f p) = ∏ p ∈ s.filter Nat.Prime, a4637EulerFactor t p :=
    (Finset.prod_filter _ _).symm
  have h := hf.congr_cofinite₀ hnon hsame
  rw [hprodg, hprodf, mul_one_div] at h
  apply (hasProd_subtype_iff_mulIndicator
    (s := {p : ℕ | p.Prime ∧ cutoff < p}) (f := a4637EulerFactor t)).mpr
  apply h.congr_fun
  intro p
  by_cases hp : p.Prime ∧ cutoff < p <;> simp [g, Set.mulIndicator, hp]

private theorem a4637EulerZeta_ne_zero {t : ℕ} (ht : 2 ≤ t) :
    (riemannZeta (t : ℂ)).re ≠ 0 := by
  have h : 1 ≤ (riemannZeta (t : ℂ)).re := by
    apply ge_of_tendsto (a4637Euler_real ht)
    apply Filter.Eventually.of_forall
    intro s
    apply Finset.one_le_prod₀
    intro p _
    exact a4637EulerFactor_one_le (by omega) p.property
  exact (zero_lt_one.trans_le h).ne'

theorem prove_claim_8 : Audit.A4637.claim_8 := by
  classical
  intro t ht k hk
  let m := Audit.A4637.firstPrimesProduct k
  let c := Audit.A4637.primeAt k
  let S := (Finset.range (c + 1)).filter Nat.Prime
  let Z := (riemannZeta (t : ℂ)).re
  let P := ∏ p ∈ S, a4637EulerFactor t p
  let L := Real.log (Chebyshev.theta (c : ℝ))
  refine ⟨Z / P, a4637EulerTail ht, ?_⟩
  have hZ : Z ≠ 0 := a4637EulerZeta_ne_zero ht
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (zero_lt_one.trans_le (a4637EulerFactor_one_le (by omega)
      (Finset.mem_filter.mp hp).2)).ne'
  have hm : (m : ℝ) ≠ 0 := by
    unfold m Audit.A4637.firstPrimesProduct
    rw [Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by
      exact_mod_cast (Nat.prime_nth_prime i).ne_zero)
  have hnorm : Audit.A4637.normalizedPsi t m =
      (∏ p ∈ S, ∑ j ∈ Finset.range t, 1 / (p : ℝ)^j) / L := by
    unfold Audit.A4637.normalizedPsi Audit.A4637.dedekind
    rw [mul_div_mul_left _ _ hm, a4637PrimeFactors_cutoff hk, a4637LogPrimorial hk]
  have hnum :
      (∏ p ∈ S, ∑ j ∈ Finset.range t, 1 / (p : ℝ)^j) =
        (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)) / P := by
    rw [show P = ∏ p ∈ S, a4637EulerFactor t p from rfl, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [a4637FiniteGeom t (Finset.mem_filter.mp hp).2]
    unfold a4637EulerFactor
    rw [div_inv_eq_mul, mul_comm]
  change Audit.A4637.normalizedPsi t m =
      (Z / P) / (Z * L) * (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1))
  rw [hnorm, hnum]
  by_cases hL : L = 0
  · simp [hL]
  · field_simp

end Sub.S6163

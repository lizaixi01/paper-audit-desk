import Mathlib
import Audit.A2648
import Audit.A2648s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2648s4

lemma Qpref_eq_Q_prefix {K : Type} [Field K] {J : ℕ}
    (p : Fin J → Polynomial K) (ν : Fin J → ℕ) (k : ℕ) :
    Audit.A2648.Qpref p ν k = Audit.A2648s4.Q_prefix K J p ν k := by
  unfold Audit.A2648.Qpref Audit.A2648s4.Q_prefix
  rw [Finset.prod_filter]

lemma Qpoly_monic {K : Type*} [Field K] {J : ℕ}
    {p : Fin J → Polynomial K} (hp : ∀ i, (p i).Monic) (ν : Fin J → ℕ) :
    (Audit.A2648.Qpoly p ν).Monic := by
  unfold Audit.A2648.Qpoly
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ => (hp i).pow (ν i))

lemma Qpref_monic {K : Type*} [Field K] {J : ℕ}
    {p : Fin J → Polynomial K} (hp : ∀ i, (p i).Monic) (ν : Fin J → ℕ) (k : ℕ) :
    (Audit.A2648.Qpref p ν k).Monic := by
  unfold Audit.A2648.Qpref
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ => (hp i).pow (ν i))

lemma Qpref_dvd_Qpoly {K : Type*} [Field K] {J : ℕ}
    (p : Fin J → Polynomial K) (ν : Fin J → ℕ) (k : ℕ) :
    Audit.A2648.Qpref p ν k ∣ Audit.A2648.Qpoly p ν := by
  unfold Audit.A2648.Qpref Audit.A2648.Qpoly
  exact Finset.prod_dvd_prod_of_subset _ Finset.univ _ (Finset.subset_univ _)

lemma Qpref_succ_eq {K : Type*} [Field K] {J : ℕ}
    (p : Fin J → Polynomial K) (ν : Fin J → ℕ) (t : Fin J) :
    Audit.A2648.Qpref p ν (t.1 + 1) = Audit.A2648.Qpref p ν t.1 * p t ^ ν t := by
  unfold Audit.A2648.Qpref
  have hsub : Finset.univ.filter (fun i : Fin J => (i : ℕ) < t.1 + 1) =
      insert t (Finset.univ.filter (fun i : Fin J => (i : ℕ) < t.1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt hlt
  have hnotin : t ∉ Finset.univ.filter (fun i : Fin J => (i : ℕ) < t.1) := by
    simp [Finset.mem_filter]
  rw [hsub, Finset.prod_insert hnotin, mul_comm]

lemma Qpref_congr_lt {K : Type*} [Field K] {J : ℕ}
    (p : Fin J → Polynomial K) (ν ν' : Fin J → ℕ) (t : ℕ)
    (h : ∀ k : Fin J, (k : ℕ) < t → ν' k = ν k) :
    Audit.A2648.Qpref p ν' t = Audit.A2648.Qpref p ν t := by
  unfold Audit.A2648.Qpref
  apply Finset.prod_congr rfl
  intro k hk
  rw [Finset.mem_filter] at hk
  rw [h k hk.2]

lemma modByMonic_eq_iff_dvd {K : Type*} [Field K] {d : Polynomial K} (hd : d.Monic)
    (g a : Polynomial K) : g %ₘ d = a %ₘ d ↔ d ∣ g - a := by
  have hg : g %ₘ d + d * (g /ₘ d) = g := Polynomial.modByMonic_add_div g d
  have ha : a %ₘ d + d * (a /ₘ d) = a := Polynomial.modByMonic_add_div a d
  have hdiff : g - a = (g %ₘ d - a %ₘ d) + d * (g /ₘ d - a /ₘ d) := by
    calc g - a = (g %ₘ d + d * (g /ₘ d)) - (a %ₘ d + d * (a /ₘ d)) := by rw [hg, ha]
    _ = (g %ₘ d - a %ₘ d) + d * (g /ₘ d - a /ₘ d) := by ring
  constructor
  · intro h
    rw [hdiff, h, sub_self, zero_add]
    exact dvd_mul_right d _
  · intro hdvd
    have hdvd2 : d ∣ g %ₘ d - a %ₘ d := by
      have : g %ₘ d - a %ₘ d = (g - a) - d * (g /ₘ d - a /ₘ d) := by rw [hdiff]; ring
      rw [this]
      exact dvd_sub hdvd (dvd_mul_right d _)
    have hdeg1 : (g %ₘ d).degree < d.degree := Polynomial.degree_modByMonic_lt g hd
    have hdeg2 : (a %ₘ d).degree < d.degree := Polynomial.degree_modByMonic_lt a hd
    have hdeg : (g %ₘ d - a %ₘ d).degree < d.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hdeg1 hdeg2)
    have hzero : g %ₘ d - a %ₘ d = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd2 hdeg
    exact sub_eq_zero.mp hzero

lemma dvd_modByMonic_sub_self {K : Type*} [Field K] (g Q : Polynomial K) :
    Q ∣ g %ₘ Q - g :=
  ⟨-(g /ₘ Q), by have h := Polynomial.modByMonic_add_div g Q; nth_rw 2 [← h]; ring⟩

noncomputable def omegaEquivQuot {F : Type*} [Field F] {Q : Polynomial F} (hQ : Q.Monic) :
    ↥(Polynomial.degreeLT F Q.natDegree) ≃ (Polynomial F ⧸ Ideal.span {Q}) where
  toFun g := Ideal.Quotient.mk (Ideal.span {Q}) g.1
  invFun y := ⟨y.out %ₘ Q, by
    rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hQ.ne_zero]
    exact Polynomial.degree_modByMonic_lt y.out hQ⟩
  left_inv g := by
    ext1
    dsimp only
    have hmk : Ideal.Quotient.mk (Ideal.span {Q}) (Quotient.out (Ideal.Quotient.mk (Ideal.span {Q}) g.1)) =
        Ideal.Quotient.mk (Ideal.span {Q}) g.1 := Quotient.out_eq _
    have hdvd : Q ∣ (Ideal.Quotient.mk (Ideal.span {Q}) g.1).out - g.1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
      exact hmk
    have hmod : (Ideal.Quotient.mk (Ideal.span {Q}) g.1).out %ₘ Q = g.1 %ₘ Q :=
      (modByMonic_eq_iff_dvd hQ _ _).mpr hdvd
    rw [hmod]
    rw [Polynomial.modByMonic_eq_self_iff hQ]
    have hg := g.2
    rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hQ.ne_zero] at hg
    exact hg
  right_inv y := by
    dsimp only
    have hdvd : Q ∣ y.out %ₘ Q - y.out := dvd_modByMonic_sub_self y.out Q
    have hmk : Ideal.Quotient.mk (Ideal.span {Q}) (y.out %ₘ Q) =
        Ideal.Quotient.mk (Ideal.span {Q}) y.out := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact hdvd
    rw [hmk]
    exact Quotient.out_eq y

lemma coset_Q_iff_dvd {F : Type} [Field F] {Q : Polynomial F} (f h : Polynomial F) :
    h ∈ Audit.A2648s4.coset_Q F Q (Ideal.Quotient.mk (Ideal.span {Q}) f) ↔ Q ∣ h - f := by
  unfold Audit.A2648s4.coset_Q
  simp only [Set.mem_setOf_eq, Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma alpha_eq_alpha_j {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {J n : ℕ} (p : Fin J → Polynomial F) (ν : Fin J → ℕ) (a d : Fin n → Polynomial F)
    (hp : ∀ i, (p i).Monic) (hd_monic : ∀ i, (d i).Monic)
    (hd_dvd : ∀ i, d i ∣ Audit.A2648.Qpoly p ν)
    (j : Fin J) (f : Audit.A2648.ΩOf p ν) :
    Audit.A2648.alpha p ν a d j.1 f =
      Audit.A2648s4.alpha_j F n a d J p ν (Audit.A2648.Qpoly p ν) j
        (Ideal.Quotient.mk (Ideal.span {Audit.A2648.Qpoly p ν}) f.1) := by
  set Q := Audit.A2648.Qpoly p ν
  have hQ : Q.Monic := Qpoly_monic hp ν
  unfold Audit.A2648.alpha Audit.A2648s4.alpha_j
  let e := omegaEquivQuot hQ
  have hFibre : Audit.A2648s4.fibre_prev F J p ν Q j (e f) =
      e '' (Audit.A2648.Fibre p ν j.1 f : Set _) := by
    ext y
    obtain ⟨g, rfl⟩ := e.surjective y
    simp only [Set.mem_image, SetLike.mem_coe, e.apply_eq_iff_eq, exists_eq_right]
    unfold Audit.A2648s4.fibre_prev Audit.A2648.Fibre
    simp only [Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Qpref_eq_Q_prefix]
    have hQp_monic := Qpref_monic hp ν j.1
    have hQp_dvd := Qpref_dvd_Qpoly p ν j.1
    rw [modByMonic_eq_iff_dvd hQp_monic]
    constructor
    · rintro ⟨g', hg', f', hf', hdvd⟩
      dsimp only [e, omegaEquivQuot, Equiv.coe_fn_mk] at hg' hf'
      rw [coset_Q_iff_dvd] at hg' hf'
      have h1 : Audit.A2648.Qpref p ν j.1 ∣ g' - g.1 := dvd_trans hQp_dvd hg'
      have h2 : Audit.A2648.Qpref p ν j.1 ∣ f' - f.1 := dvd_trans hQp_dvd hf'
      have heq : g.1 - f.1 = (g' - f') - (g' - g.1) + (f' - f.1) := by ring
      rw [heq]
      exact dvd_add (dvd_sub hdvd h1) h2
    · intro hdvd
      refine ⟨g.1, ?_, f.1, ?_, hdvd⟩
      · dsimp only [e, omegaEquivQuot, Equiv.coe_fn_mk]; rw [coset_Q_iff_dvd, sub_self]; exact dvd_zero _
      · dsimp only [e, omegaEquivQuot, Equiv.coe_fn_mk]; rw [coset_Q_iff_dvd, sub_self]; exact dvd_zero _
  have hB : Audit.A2648s4.fibre_prev F J p ν Q j (e f) ∩
        Audit.A2648s4.B_set F n a d J p ν Q j =
      e '' ((Audit.A2648.Fibre p ν j.1 f ∩ Audit.A2648.Bj p ν a d j.1 : Finset _) : Set _) := by
    ext y
    obtain ⟨g, rfl⟩ := e.surjective y
    rw [Set.mem_inter_iff, hFibre]
    simp only [Set.mem_image, SetLike.mem_coe, Finset.coe_inter, Set.mem_inter_iff,
      e.apply_eq_iff_eq, exists_eq_right]
    apply and_congr_right
    intro _
    unfold Audit.A2648s4.B_set Audit.A2648.Bj
    simp only [Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Qpref_eq_Q_prefix, ← Qpref_eq_Q_prefix]
    apply exists_congr
    intro i
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    rw [modByMonic_eq_iff_dvd (hd_monic i)]
    unfold Audit.A2648s4.arith_prog
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h, hh, hdvd⟩
      dsimp only [e, omegaEquivQuot, Equiv.coe_fn_mk] at hh
      rw [coset_Q_iff_dvd] at hh
      have h1 : d i ∣ h - g.1 := dvd_trans (hd_dvd i) hh
      have heq : g.1 - a i = (h - a i) - (h - g.1) := by ring
      rw [heq]
      exact dvd_sub hdvd h1
    · intro hdvd
      refine ⟨g.1, ?_, hdvd⟩
      dsimp only [e, omegaEquivQuot, Equiv.coe_fn_mk]; rw [coset_Q_iff_dvd, sub_self]; exact dvd_zero _
  change _ = ((Audit.A2648s4.fibre_prev F J p ν Q j (e f) ∩
      Audit.A2648s4.B_set F n a d J p ν Q j).ncard : ℝ) /
    ((Audit.A2648s4.fibre_prev F J p ν Q j (e f)).ncard : ℝ)
  rw [hB, hFibre, Set.ncard_image_of_injective _ e.injective,
    Set.ncard_image_of_injective _ e.injective, Set.ncard_coe_finset, Set.ncard_coe_finset]

open Classical in
lemma rhs_eq_rhs_s4 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {J n : ℕ} (p : Fin J → Polynomial F) (ν : Fin J → ℕ) (a d : Fin n → Polynomial F)
    (hp : ∀ i, (p i).Monic) (j : Fin J) (f : Audit.A2648.ΩOf p ν) :
    (∑ r ∈ Finset.Icc 1 (ν j), ∑ g ∈ Audit.A2648.monicDivisors (Audit.A2648.Qpref p ν j.1),
      ∑ i ∈ Finset.univ.filter (fun i => d i = g * (p j) ^ r),
        (if f.1 %ₘ g = (a i) %ₘ g then (1 : ℝ) else 0)
          / (((Fintype.card F : ℝ) ^ ((p j).natDegree)) ^ r)) =
    (∑ r ∈ Finset.Icc 1 (ν j),
      ∑ᶠ g : Polynomial F,
        if g.Monic ∧ g ∣ Audit.A2648s4.Q_prefix F J p ν j.1 then
          ∑ i : Fin n,
            if d i = g * (p j) ^ r then
              (if Audit.A2648s4.coset_Q F (Audit.A2648.Qpoly p ν)
                  (Ideal.Quotient.mk (Ideal.span {Audit.A2648.Qpoly p ν}) f.1) ⊆
                  Audit.A2648s4.arith_prog F (a i) g then (1 : ℝ) else 0) /
                (Audit.A2648s4.q_norm F (p j)) ^ r
            else 0
        else 0) := by
  apply Finset.sum_congr rfl
  intro r _
  have hQp_monic := Qpref_monic hp ν j.1
  have hQp_dvd := Qpref_dvd_Qpoly p ν j.1
  rw [← Qpref_eq_Q_prefix]
  have hsupp : ∀ g : Polynomial F,
      (if g.Monic ∧ g ∣ Audit.A2648.Qpref p ν j.1 then
        ∑ i : Fin n,
          if d i = g * (p j) ^ r then
            (if Audit.A2648s4.coset_Q F (Audit.A2648.Qpoly p ν)
                (Ideal.Quotient.mk (Ideal.span {Audit.A2648.Qpoly p ν}) f.1) ⊆
                Audit.A2648s4.arith_prog F (a i) g then (1 : ℝ) else 0) /
              (Audit.A2648s4.q_norm F (p j)) ^ r
          else 0
      else 0) ≠ 0 → g ∈ Audit.A2648.monicDivisors (Audit.A2648.Qpref p ν j.1) := by
    intro g hg
    by_contra hnot
    apply hg
    rw [if_neg]
    rintro ⟨hg_monic, hg_dvd⟩
    apply hnot
    unfold Audit.A2648.monicDivisors
    rw [Finset.mem_image]
    have hdeg : g.natDegree ≤ (Audit.A2648.Qpref p ν j.1).natDegree :=
      Polynomial.natDegree_le_of_dvd hg_dvd hQp_monic.ne_zero
    exact ⟨⟨g, hg_monic, hg_dvd, hdeg⟩, Finset.mem_univ _, rfl⟩
  rw [finsum_eq_sum_of_support_subset _ (fun g hg => hsupp g (Function.mem_support.mp hg))]
  apply Finset.sum_congr rfl
  intro g hg
  unfold Audit.A2648.monicDivisors at hg
  rw [Finset.mem_image] at hg
  rcases hg with ⟨⟨g', hg'_monic, hg'_dvd, _⟩, _, rfl⟩
  rw [if_pos ⟨hg'_monic, hg'_dvd⟩, ← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hcoset : Audit.A2648s4.coset_Q F (Audit.A2648.Qpoly p ν)
      (Ideal.Quotient.mk (Ideal.span {Audit.A2648.Qpoly p ν}) f.1) ⊆
      Audit.A2648s4.arith_prog F (a i) g' ↔ f.1 %ₘ g' = (a i) %ₘ g' := by
    rw [modByMonic_eq_iff_dvd hg'_monic]
    unfold Audit.A2648s4.arith_prog
    constructor
    · intro hsub
      exact hsub (by rw [coset_Q_iff_dvd, sub_self]; exact dvd_zero _)
    · intro hdvd h hh
      rw [coset_Q_iff_dvd] at hh
      have h1 : g' ∣ h - f.1 := dvd_trans (dvd_trans hg'_dvd hQp_dvd) hh
      have heq : h - a i = (h - f.1) + (f.1 - a i) := by ring
      rw [Set.mem_setOf_eq, heq]
      exact dvd_add h1 hdvd
  rw [hcoset]
  simp only [Audit.A2648s4.q_norm]
  congr 2

lemma isCoprime_of_monic_irred_ne {K : Type*} [Field K] {p₁ p₂ : Polynomial K}
    (hm₁ : p₁.Monic) (hi₁ : Irreducible p₁) (hm₂ : p₂.Monic) (hi₂ : Irreducible p₂)
    (hne : p₁ ≠ p₂) : IsCoprime p₁ p₂ := by
  rw [hi₁.coprime_iff_not_dvd]
  intro hdvd
  rcases hi₂.dvd_iff.mp hdvd with hu | hass
  · exact hi₁.not_isUnit hu
  · exact hne (Polynomial.eq_of_monic_of_associated hm₁ hm₂ hass.symm)

lemma dvd_finset_prod_of_prime {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    {q : Polynomial K} (hq : Prime q) (s : Finset ι) (f : ι → Polynomial K)
    (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hidvd⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hidvd⟩

lemma not_dvd_Qpref_of_gt {K : Type*} [Field K] {J : ℕ}
    (p : Fin J → Polynomial K) (ν : Fin J → ℕ)
    (hm : ∀ i, (p i).Monic) (hi : ∀ i, Irreducible (p i)) (hinj : Function.Injective p)
    {k : Fin J} {t : ℕ} (hkt : t ≤ (k : ℕ)) :
    ¬ (p k ∣ Audit.A2648.Qpref p ν t) := by
  intro hdvd
  unfold Audit.A2648.Qpref at hdvd
  have hprime : Prime (p k) := (hi k).prime
  rcases dvd_finset_prod_of_prime hprime _ _ hdvd with ⟨i, hi_mem, hi_dvd⟩
  rw [Finset.mem_filter] at hi_mem
  have hne : k ≠ i := by
    intro heq
    subst heq
    omega
  have hcop := isCoprime_of_monic_irred_ne (hm k) (hi k) (hm i) (hi i) (fun h => hne (hinj h))
  have hdvd_p : p k ∣ p i := hprime.dvd_of_dvd_pow hi_dvd
  exact (hi k).not_isUnit (hcop.isUnit_of_dvd' (dvd_refl _) hdvd_p)

lemma finset_prod_dvd_of_pairwise_coprime {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial K) (m : Polynomial K)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ m) : (∏ i ∈ s, f i) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a ∣ m := hdvd a (Finset.mem_insert_self a s)
    have h2 : (∏ i ∈ s, f i) ∣ m := ih
      (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    have hcop_a : IsCoprime (f a) (∏ i ∈ s, f i) :=
      IsCoprime.prod_right (fun i hi => hcop a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi)))
    exact hcop_a.mul_dvd h1 h2

lemma Qpoly_split_factor {K : Type*} [Field K] {J : ℕ}
    (p : Fin J → Polynomial K) (ν : Fin J → ℕ) (t : Fin J) :
    Audit.A2648.Qpoly p ν = (∏ k ∈ Finset.univ.erase t, p k ^ ν k) * p t ^ ν t := by
  unfold Audit.A2648.Qpoly
  rw [← Finset.mul_prod_erase Finset.univ (fun k => p k ^ ν k) (Finset.mem_univ t), mul_comm]

lemma div_Qpoly_split {K : Type*} [Field K] {J : ℕ}
    (p : Fin J → Polynomial K) (ν ν' : Fin J → ℕ) (t : Fin J)
    (hν_eq : ∀ k, k ≠ t → ν' k = ν k) (hν_le : ν' t ≤ ν t) :
    Audit.A2648.Qpoly p ν = Audit.A2648.Qpoly p ν' * p t ^ (ν t - ν' t) := by
  rw [Qpoly_split_factor p ν t, Qpoly_split_factor p ν' t]
  have hprod : ∏ k ∈ Finset.univ.erase t, p k ^ ν' k = ∏ k ∈ Finset.univ.erase t, p k ^ ν k := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Finset.mem_erase] at hk
    rw [hν_eq k hk.1]
  rw [hprod, mul_assoc, ← pow_add, Nat.add_sub_of_le hν_le]

lemma alpha_scale_of_dvd {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {J n : ℕ} (p : Fin J → Polynomial K) (ν ν' : Fin J → ℕ) (a d : Fin n → Polynomial K)
    (hp_monic : ∀ i, (p i).Monic) (hp_irred : ∀ i, Irreducible (p i))
    (hp_inj : Function.Injective p)
    (t : Fin J) (hν_eq : ∀ k, k ≠ t → ν' k = ν k) (hν_le : ν' t ≤ ν t)
    (hd_monic : ∀ i, (d i).Monic) (hd_dvd' : ∀ i, d i ∣ Audit.A2648.Qpoly p ν')
    (f : Audit.A2648.ΩOf p ν) :
    Audit.A2648.alpha p ν a d t.1 f =
      Audit.A2648.alpha p ν' a d t.1 ⟨f.1 %ₘ Audit.A2648.Qpoly p ν', by
        rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree (Qpoly_monic hp_monic ν').ne_zero]
        exact Polynomial.degree_modByMonic_lt f.1 (Qpoly_monic hp_monic ν')⟩ := by
  set Q := Audit.A2648.Qpoly p ν
  set Q' := Audit.A2648.Qpoly p ν'
  set M := p t ^ (ν t - ν' t)
  have hQ_monic : Q.Monic := Qpoly_monic hp_monic ν
  have hQ'_monic : Q'.Monic := Qpoly_monic hp_monic ν'
  have hM_monic : M.Monic := (hp_monic t).pow _
  have hQM : Q = Q' * M := div_Qpoly_split p ν ν' t hν_eq hν_le
  have hdegQ : Q.natDegree = Q'.natDegree + M.natDegree := by
    rw [hQM, Polynomial.natDegree_mul hQ'_monic.ne_zero hM_monic.ne_zero]
  let f' : Audit.A2648.ΩOf p ν' := ⟨f.1 %ₘ Q', by
    rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hQ'_monic.ne_zero]
    exact Polynomial.degree_modByMonic_lt f.1 hQ'_monic⟩
  have hQpref_t : Audit.A2648.Qpref p ν' t.1 = Audit.A2648.Qpref p ν t.1 :=
    Qpref_congr_lt p ν ν' t.1 (fun k hk => hν_eq k (Fin.ne_of_lt hk))
  by_cases hM0 : M.natDegree = 0
  · have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM_monic hM0
    have hQQ' : Q = Q' := by rw [hQM, hM1, mul_one]
    have hf_lt : f.1.degree < Q'.degree := by
      have hf := f.2
      rw [Polynomial.mem_degreeLT] at hf
      rw [Polynomial.degree_eq_natDegree hQ'_monic.ne_zero]
      change f.1.degree < ↑Q.natDegree at hf
      rw [hQQ'] at hf
      exact hf
    have hf_eq : f.1 %ₘ Q' = f.1 := (Polynomial.modByMonic_eq_self_iff hQ'_monic).mpr hf_lt
    have hQpref_t1 : Audit.A2648.Qpref p ν' (t.1 + 1) = Audit.A2648.Qpref p ν (t.1 + 1) := by
      rw [Qpref_succ_eq, Qpref_succ_eq, hQpref_t]
      have hpow : p t ^ ν' t = p t ^ ν t := by
        have hMdeg : (ν t - ν' t) * (p t).natDegree = 0 := by
          simpa [M, Polynomial.natDegree_pow] using hM0
        have hpt_pos : 0 < (p t).natDegree := (hp_irred t).natDegree_pos
        have hsub0 : ν t - ν' t = 0 := by
          rcases mul_eq_zero.mp hMdeg with h0 | h0
          · exact h0
          · omega
        have heq : ν' t = ν t := by omega
        rw [heq]
      rw [hpow]
    unfold Audit.A2648.alpha
    have hF : (Audit.A2648.Fibre p ν t.1 f).card = (Audit.A2648.Fibre p ν' t.1 f').card := by
      refine Finset.card_bij (fun g _ => ⟨g.1, by
        change g.1 ∈ Polynomial.degreeLT K Q'.natDegree
        rw [← hQQ']
        exact g.2⟩) ?_ ?_ ?_
      · intro g hg
        simp only [Audit.A2648.Fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        simp only [f', hf_eq, hQpref_t]
        exact hg
      · intro g₁ _ g₂ _ h
        exact Subtype.ext (congrArg (fun x : ↥(Polynomial.degreeLT K Q'.natDegree) => x.1) h)
      · intro g hg
        refine ⟨⟨g.1, by
          change g.1 ∈ Polynomial.degreeLT K Q.natDegree
          rw [hQQ']
          exact g.2⟩, ?_, Subtype.ext rfl⟩
        simp only [Audit.A2648.Fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        simpa [f', hf_eq, hQpref_t] using hg
    have hB : (Audit.A2648.Fibre p ν t.1 f ∩ Audit.A2648.Bj p ν a d t.1).card =
        (Audit.A2648.Fibre p ν' t.1 f' ∩ Audit.A2648.Bj p ν' a d t.1).card := by
      refine Finset.card_bij (fun g _ => ⟨g.1, by
        change g.1 ∈ Polynomial.degreeLT K Q'.natDegree
        rw [← hQQ']
        exact g.2⟩) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_inter, Audit.A2648.Fibre, Audit.A2648.Bj, Finset.mem_filter,
          Finset.mem_univ, true_and] at hg ⊢
        refine ⟨?_, ?_⟩
        · simpa [f', hf_eq, hQpref_t] using hg.1
        · simpa [hQpref_t, hQpref_t1] using hg.2
      · intro g₁ _ g₂ _ h
        exact Subtype.ext (congrArg (fun x : ↥(Polynomial.degreeLT K Q'.natDegree) => x.1) h)
      · intro g hg
        refine ⟨⟨g.1, by
          change g.1 ∈ Polynomial.degreeLT K Q.natDegree
          rw [hQQ']
          exact g.2⟩, ?_, Subtype.ext rfl⟩
        simp only [Finset.mem_inter, Audit.A2648.Fibre, Audit.A2648.Bj, Finset.mem_filter,
          Finset.mem_univ, true_and] at hg ⊢
        refine ⟨?_, ?_⟩
        · simpa [f', hf_eq, hQpref_t] using hg.1
        · simpa [hQpref_t, hQpref_t1] using hg.2
    rw [hF, hB]
  · have hM_pos : 0 < M.natDegree := Nat.pos_of_ne_zero hM0
    let φ : Audit.A2648.ΩOf p ν ≃ Audit.A2648.ΩOf p ν' × ↥(Polynomial.degreeLT K M.natDegree) :=
      { toFun := fun g =>
          (⟨g.1 %ₘ Q', by
            rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hQ'_monic.ne_zero]
            exact Polynomial.degree_modByMonic_lt g.1 hQ'_monic⟩,
           ⟨g.1 /ₘ Q', by
            rw [Polynomial.mem_degreeLT]
            have hg : g.1.degree < ((Q'.natDegree + M.natDegree : ℕ) : WithBot ℕ) := by
              rw [← hdegQ]
              exact Polynomial.mem_degreeLT.mp g.2
            by_cases hdiv0 : g.1 /ₘ Q' = 0
            · rw [hdiv0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree hdiv0]
              apply WithBot.coe_lt_coe.mpr
              have hg0 : g.1 ≠ 0 := by
                intro h0
                rw [h0, Polynomial.zero_divByMonic] at hdiv0
                exact hdiv0 rfl
              have hdeg_g : g.1.natDegree < Q'.natDegree + M.natDegree :=
                WithBot.coe_lt_coe.mp (by rw [Polynomial.degree_eq_natDegree hg0] at hg; exact hg)
              rw [Polynomial.natDegree_divByMonic g.1 hQ'_monic]
              rcases le_or_gt Q'.natDegree g.1.natDegree with hle | hgt
              · exact Nat.sub_lt_left_of_lt_add hle hdeg_g
              · rw [Nat.sub_eq_zero_of_le hgt.le]; exact hM_pos⟩)
        invFun := fun uv =>
          ⟨uv.1.1 + Q' * uv.2.1, by
            change (uv.1.1 + Q' * uv.2.1) ∈ Polynomial.degreeLT K Q.natDegree
            rw [Polynomial.mem_degreeLT, hdegQ]
            have h1 := uv.1.2
            have h2 := uv.2.2
            rw [Polynomial.mem_degreeLT] at h1 h2
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
            · exact lt_of_lt_of_le h1 (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
            · by_cases hv0 : uv.2.1 = 0
              · rw [hv0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
              · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hQ'_monic.ne_zero]
                calc (Q'.natDegree : WithBot ℕ) + uv.2.1.degree
                  _ < (Q'.natDegree : WithBot ℕ) + (M.natDegree : WithBot ℕ) :=
                    WithBot.add_lt_add_left (by intro h; cases h) h2
                  _ = ((Q'.natDegree + M.natDegree : ℕ) : WithBot ℕ) := rfl⟩
        left_inv := fun g => by
          ext1
          exact Polynomial.modByMonic_add_div g.1 Q'
        right_inv := fun uv => by
          ext1
          · apply Subtype.ext
            dsimp only
            have h1 := uv.1.2
            rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hQ'_monic.ne_zero] at h1
            have hdvd : Q' ∣ (uv.1.1 + Q' * uv.2.1) - uv.1.1 := by
              have : (uv.1.1 + Q' * uv.2.1) - uv.1.1 = Q' * uv.2.1 := by ring
              rw [this]; exact dvd_mul_right _ _
            rw [(modByMonic_eq_iff_dvd hQ'_monic _ _).mpr hdvd]
            exact (Polynomial.modByMonic_eq_self_iff hQ'_monic).mpr h1
          · have h1 := uv.1.2
            rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hQ'_monic.ne_zero] at h1
            have hadd := Polynomial.modByMonic_add_div (uv.1.1 + Q' * uv.2.1) Q'
            have hmod : (uv.1.1 + Q' * uv.2.1) %ₘ Q' = uv.1.1 := by
              have hdvd : Q' ∣ (uv.1.1 + Q' * uv.2.1) - uv.1.1 := by
                have : (uv.1.1 + Q' * uv.2.1) - uv.1.1 = Q' * uv.2.1 := by ring
                rw [this]; exact dvd_mul_right _ _
              rw [(modByMonic_eq_iff_dvd hQ'_monic _ _).mpr hdvd]
              exact (Polynomial.modByMonic_eq_self_iff hQ'_monic).mpr h1
            rw [hmod] at hadd
            exact Subtype.ext (mul_left_cancel₀ hQ'_monic.ne_zero (by linear_combination hadd)) }
    have hd_dvd_Qpref : ∀ i : Fin n, d i ∣ Audit.A2648.Qpref p ν (t.1 + 1) ↔
        d i ∣ Audit.A2648.Qpref p ν' (t.1 + 1) := by
      intro i
      constructor
      · intro hdvd_pref
        have h1 : d i ∣ Q' := hd_dvd' i
        rw [Qpref_succ_eq, hQpref_t]
        have hnot : ∀ k : Fin J, (k : ℕ) > t.1 → ¬ (p k ∣ Audit.A2648.Qpref p ν (t.1 + 1)) := by
          intro k hk
          exact not_dvd_Qpref_of_gt p ν hp_monic hp_irred hp_inj hk
        have hsplit : Q' = (Audit.A2648.Qpref p ν t.1 * p t ^ ν' t) *
            (∏ k ∈ Finset.univ.filter (fun k : Fin J => t.1 < (k : ℕ)), p k ^ ν k) := by
          unfold Q' Audit.A2648.Qpoly
          have huniv : (Finset.univ : Finset (Fin J)) =
              (Finset.univ.filter (fun k : Fin J => (k : ℕ) < t.1 + 1)) ∪
              (Finset.univ.filter (fun k : Fin J => t.1 < (k : ℕ))) := by
            ext k; simp [Finset.mem_filter]; omega
          have hdisj : Disjoint (Finset.univ.filter (fun k : Fin J => (k : ℕ) < t.1 + 1))
              (Finset.univ.filter (fun k : Fin J => t.1 < (k : ℕ))) := by
            rw [Finset.disjoint_left]; intro k hk1 hk2; simp [Finset.mem_filter] at hk1 hk2; omega
          nth_rw 1 [huniv]
          rw [Finset.prod_union hdisj]
          have h1' : ∏ k ∈ Finset.univ.filter (fun k : Fin J => (k : ℕ) < t.1 + 1), p k ^ ν' k =
              Audit.A2648.Qpref p ν t.1 * p t ^ ν' t := by
            change Audit.A2648.Qpref p ν' (t.1 + 1) = Audit.A2648.Qpref p ν t.1 * p t ^ ν' t
            rw [Qpref_succ_eq, hQpref_t]
          have h2' : ∏ k ∈ Finset.univ.filter (fun k : Fin J => t.1 < (k : ℕ)), p k ^ ν' k =
              ∏ k ∈ Finset.univ.filter (fun k : Fin J => t.1 < (k : ℕ)), p k ^ ν k := by
            apply Finset.prod_congr rfl
            intro k hk
            rw [Finset.mem_filter] at hk
            rw [hν_eq k (by intro heq; subst heq; omega)]
          rw [h1', h2']
        rw [hsplit] at h1
        have hcop_tail : IsCoprime (∏ k ∈ Finset.univ.filter (fun k : Fin J => t.1 < (k : ℕ)), p k ^ ν k) (d i) := by
          apply IsCoprime.prod_left
          intro k hk
          rw [Finset.mem_filter] at hk
          apply IsCoprime.pow_left
          rw [(hp_irred k).coprime_iff_not_dvd]
          intro hdvd_pk
          exact hnot k hk.2 (dvd_trans hdvd_pk hdvd_pref)
        exact hcop_tail.symm.dvd_of_dvd_mul_right h1
      · intro hdvd
        have hdiv : Audit.A2648.Qpref p ν' (t.1 + 1) ∣ Audit.A2648.Qpref p ν (t.1 + 1) := by
          rw [Qpref_succ_eq, Qpref_succ_eq, hQpref_t]
          exact mul_dvd_mul_left _ (pow_dvd_pow _ hν_le)
        exact dvd_trans hdvd hdiv
    have hF_bij : Audit.A2648.Fibre p ν t.1 f =
        Finset.univ.filter (fun g => (φ g).1 ∈ Audit.A2648.Fibre p ν' t.1 f') := by
      ext g
      simp only [Audit.A2648.Fibre, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hQpref_t]
      have hQp_monic := Qpref_monic hp_monic ν t.1
      have hQp_dvd : Audit.A2648.Qpref p ν t.1 ∣ Q' := by
        rw [← hQpref_t]; dsimp only [Q']; exact Qpref_dvd_Qpoly p ν' t.1
      rw [modByMonic_eq_iff_dvd hQp_monic, modByMonic_eq_iff_dvd hQp_monic]
      have hg_mod : Q' ∣ (φ g).1.1 - g.1 := dvd_modByMonic_sub_self g.1 Q'
      have hf_mod : Q' ∣ f'.1 - f.1 := dvd_modByMonic_sub_self f.1 Q'
      have h1 : Audit.A2648.Qpref p ν t.1 ∣ (φ g).1.1 - g.1 := dvd_trans hQp_dvd hg_mod
      have h2 : Audit.A2648.Qpref p ν t.1 ∣ f'.1 - f.1 := dvd_trans hQp_dvd hf_mod
      constructor
      · intro hdvd
        have : (φ g).1.1 - f'.1 = (g.1 - f.1) + ((φ g).1.1 - g.1) - (f'.1 - f.1) := by ring
        rw [this]; exact dvd_sub (dvd_add hdvd h1) h2
      · intro hdvd
        have : g.1 - f.1 = ((φ g).1.1 - f'.1) - ((φ g).1.1 - g.1) + (f'.1 - f.1) := by ring
        rw [this]; exact dvd_add (dvd_sub hdvd h1) h2
    have hB_bij : Audit.A2648.Bj p ν a d t.1 =
        Finset.univ.filter (fun g => (φ g).1 ∈ Audit.A2648.Bj p ν' a d t.1) := by
      ext g
      unfold Audit.A2648.Bj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply exists_congr
      intro i
      rw [hd_dvd_Qpref i, hQpref_t]
      apply and_congr_right; intro _
      apply and_congr_right; intro _
      rw [modByMonic_eq_iff_dvd (hd_monic i), modByMonic_eq_iff_dvd (hd_monic i)]
      have hg_mod : Q' ∣ (φ g).1.1 - g.1 := dvd_modByMonic_sub_self g.1 Q'
      have h1 : d i ∣ (φ g).1.1 - g.1 := dvd_trans (hd_dvd' i) hg_mod
      constructor
      · intro hdvd
        have : (φ g).1.1 - a i = (g.1 - a i) + ((φ g).1.1 - g.1) := by ring
        rw [this]; exact dvd_add hdvd h1
      · intro hdvd
        have : g.1 - a i = ((φ g).1.1 - a i) - ((φ g).1.1 - g.1) := by ring
        rw [this]; exact dvd_sub hdvd h1
    have hcard_F : (Audit.A2648.Fibre p ν t.1 f).card =
        (Audit.A2648.Fibre p ν' t.1 f').card * Fintype.card ↥(Polynomial.degreeLT K M.natDegree) := by
      rw [hF_bij, ← Finset.card_univ (α := ↥(Polynomial.degreeLT K M.natDegree)), ← Finset.card_product]
      refine Finset.card_bij (fun g _ => φ g) ?_ (fun _ _ _ _ h => φ.injective h) ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        simp [Finset.mem_product, hg]
      · intro uv huv
        simp only [Finset.mem_product, Finset.mem_coe, Finset.mem_univ, and_true] at huv
        refine ⟨φ.symm uv, ?_, φ.apply_symm_apply uv⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ.apply_symm_apply]
        exact huv
    have hcard_FB : (Audit.A2648.Fibre p ν t.1 f ∩ Audit.A2648.Bj p ν a d t.1).card =
        (Audit.A2648.Fibre p ν' t.1 f' ∩ Audit.A2648.Bj p ν' a d t.1).card *
          Fintype.card ↥(Polynomial.degreeLT K M.natDegree) := by
      rw [hF_bij, hB_bij, ← Finset.card_univ (α := ↥(Polynomial.degreeLT K M.natDegree)),
        ← Finset.card_product]
      refine Finset.card_bij (fun g _ => φ g) ?_ (fun _ _ _ _ h => φ.injective h) ?_
      · intro g hg
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        simp [Finset.mem_product, hg]
      · intro uv huv
        simp only [Finset.mem_product, Finset.mem_inter, Finset.mem_coe, Finset.mem_univ, and_true] at huv
        refine ⟨φ.symm uv, ?_, φ.apply_symm_apply uv⟩
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, φ.apply_symm_apply]
        exact huv
    have hM_card_pos : 0 < Fintype.card ↥(Polynomial.degreeLT K M.natDegree) := by
      rw [Fintype.card_pos_iff]
      exact ⟨⟨0, by rw [Polynomial.mem_degreeLT, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _⟩⟩
    unfold Audit.A2648.alpha
    rw [hcard_FB, hcard_F, Nat.cast_mul, Nat.cast_mul]
    exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hM_card_pos.ne')

open Classical in
lemma solution_zero : Audit.A2648.claim_4.{0} ↔ Audit.A2648s4.claim_1 := by
  constructor
  · intro h4
    intro F _ _ _ n a d J p ν Q hd_monic_deg _ hQ_monic hd_dvd_Q _ hp hp_inj hp_sorted hQ_eq fbar j
    have hQ_eq' : Q = Audit.A2648.Qpoly p ν := hQ_eq
    subst hQ_eq'
    let f0 : Polynomial F := fbar.out %ₘ Audit.A2648.Qpoly p ν
    have hf0 : f0 ∈ Polynomial.degreeLT F (Audit.A2648.Qpoly p ν).natDegree := by
      rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hQ_monic.ne_zero]
      exact Polynomial.degree_modByMonic_lt fbar.out hQ_monic
    have hmk : Ideal.Quotient.mk (Ideal.span {Audit.A2648.Qpoly p ν}) f0 = fbar := by
      have hdvd : Audit.A2648.Qpoly p ν ∣ f0 - fbar.out := dvd_modByMonic_sub_self fbar.out _
      have heq : Ideal.Quotient.mk (Ideal.span {Audit.A2648.Qpoly p ν}) f0 =
          Ideal.Quotient.mk (Ideal.span {Audit.A2648.Qpoly p ν}) fbar.out := by
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact hdvd
      rw [heq]
      exact Quotient.out_eq fbar
    have h4_inst := h4 F J n p ν a d
      (fun k => (hp k).1) (fun k => (hp k).2.1) hp_inj (fun k => (hp k).2.2)
      (fun i₁ i₂ hi => hp_sorted i₁ i₂ hi)
      (fun i => (hd_monic_deg i).1)
      hd_dvd_Q
      j ⟨f0, hf0⟩
    rw [alpha_eq_alpha_j p ν a d (fun k => (hp k).1) (fun i => (hd_monic_deg i).1)
      hd_dvd_Q j ⟨f0, hf0⟩, hmk] at h4_inst
    rw [rhs_eq_rhs_s4 p ν a d (fun k => (hp k).1) j ⟨f0, hf0⟩, hmk] at h4_inst
    exact h4_inst
  · intro h1
    intro K _ _ _ J n p ν a d hp_monic hp_irred hp_inj hν_pos hp_sorted hd_monic hd_dvd t f
    by_cases hSt : (Finset.univ.filter (fun i : Fin n => p t ∣ d i)).Nonempty
    · let R_set := (Finset.Icc 1 (ν t)).filter (fun r => ∃ i : Fin n, p t ^ r ∣ d i)
      have hR_ne : R_set.Nonempty := by
        rcases hSt with ⟨i, hi⟩
        rw [Finset.mem_filter] at hi
        refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, hν_pos t⟩, ⟨i, by simpa using hi.2⟩⟩⟩
      let ν_t' := R_set.max' hR_ne
      have hν_t'_mem := Finset.max'_mem R_set hR_ne
      dsimp only [R_set] at hν_t'_mem
      rw [Finset.mem_filter, Finset.mem_Icc] at hν_t'_mem
      have hν_t'_ge : 1 ≤ ν_t' := hν_t'_mem.1.1
      have hν_t'_le : ν_t' ≤ ν t := hν_t'_mem.1.2
      obtain ⟨i₀, hi₀⟩ := hν_t'_mem.2
      have hno_gt : ∀ i : Fin n, ∀ r : ℕ, ν_t' < r → ¬ (p t ^ r ∣ d i) := by
        intro i r hr hdvd_r
        by_cases hr_le : r ≤ ν t
        · have hr_mem : r ∈ R_set :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hr_le⟩, ⟨i, hdvd_r⟩⟩
          have := Finset.le_max' R_set r hr_mem
          omega
        · have hdvd_Q : p t ^ r ∣ Audit.A2648.Qpoly p ν := dvd_trans hdvd_r (hd_dvd i)
          rw [Qpoly_split_factor p ν t] at hdvd_Q
          have hcop : IsCoprime (p t ^ r) (∏ k ∈ Finset.univ.erase t, p k ^ ν k) := by
            apply IsCoprime.pow_left
            apply IsCoprime.prod_right
            intro k hk
            rw [Finset.mem_erase] at hk
            exact IsCoprime.pow_right (isCoprime_of_monic_irred_ne (hp_monic t) (hp_irred t)
              (hp_monic k) (hp_irred k) (fun h => hk.1 (hp_inj h).symm))
          have hdvd_pow : p t ^ r ∣ p t ^ ν t := hcop.dvd_of_dvd_mul_left hdvd_Q
          have hdeg_le : (p t ^ r).natDegree ≤ (p t ^ ν t).natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd_pow ((hp_monic t).pow _).ne_zero
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg_le
          have hpt_pos : 0 < (p t).natDegree := (hp_irred t).natDegree_pos
          nlinarith
      let ν' : Fin J → ℕ := fun k => if k = t then ν_t' else ν k
      have hν'_eq : ∀ k, k ≠ t → ν' k = ν k := fun k hk => if_neg hk
      have hν'_t : ν' t = ν_t' := if_pos rfl
      have hν'_pos : ∀ k, 0 < ν' k := fun k => by
        by_cases hk : k = t
        · subst hk; rw [hν'_t]; omega
        · rw [hν'_eq k hk]; exact hν_pos k
      let Q' := Audit.A2648.Qpoly p ν'
      have hQ'_monic : Q'.Monic := Qpoly_monic hp_monic ν'
      have hd_dvd' : ∀ i : Fin n, d i ∣ Q' := by
        intro i
        let s := (Finset.Icc 0 ν_t').filter (fun r => p t ^ r ∣ d i)
        have hs_ne : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 0, by omega⟩, by simp⟩⟩
        let r₀ := s.max' hs_ne
        have hr₀_mem := Finset.max'_mem s hs_ne
        dsimp only [s] at hr₀_mem
        rw [Finset.mem_filter, Finset.mem_Icc] at hr₀_mem
        obtain ⟨d₀, hd₀⟩ := hr₀_mem.2
        have hnot_pt : ¬ (p t ∣ d₀) := by
          intro hdvd_pt
          have hdvd_succ : p t ^ (r₀ + 1) ∣ d i := by
            rw [hd₀, pow_succ]
            rcases hdvd_pt with ⟨c, hc⟩
            exact ⟨c, by rw [hc]; ring⟩
          by_cases hlt : r₀ < ν_t'
          · have : r₀ + 1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdvd_succ⟩
            have := Finset.le_max' s (r₀ + 1) this
            omega
          · have : ν_t' < r₀ + 1 := by omega
            exact hno_gt i (r₀ + 1) this hdvd_succ
        have hd_dvd_Q := hd_dvd i
        rw [Qpoly_split_factor p ν t, hd₀] at hd_dvd_Q
        have hcop_d₀ : IsCoprime (p t ^ ν t) d₀ := by
          apply IsCoprime.pow_left
          rw [(hp_irred t).coprime_iff_not_dvd]
          exact hnot_pt
        have hd₀_dvd_prod : d₀ ∣ ∏ k ∈ Finset.univ.erase t, p k ^ ν k := by
          have : d₀ ∣ (∏ k ∈ Finset.univ.erase t, p k ^ ν k) * p t ^ ν t :=
            dvd_trans (dvd_mul_left d₀ (p t ^ r₀)) hd_dvd_Q
          exact hcop_d₀.symm.dvd_of_dvd_mul_right this
        have hpow_dvd : p t ^ r₀ ∣ p t ^ ν' t := by
          rw [hν'_t]; exact pow_dvd_pow _ hr₀_mem.1.2
        rw [hd₀]
        have hQ'_split : Q' = (∏ k ∈ Finset.univ.erase t, p k ^ ν k) * p t ^ ν' t := by
          dsimp only [Q']
          rw [Qpoly_split_factor p ν' t]
          congr 1
          apply Finset.prod_congr rfl
          intro k hk
          rw [Finset.mem_erase] at hk
          rw [hν'_eq k hk.1]
        rw [hQ'_split, mul_comm (p t ^ r₀) d₀]
        exact mul_dvd_mul hd₀_dvd_prod hpow_dvd
      let L₀ : List (Polynomial K × Polynomial K) :=
        (List.ofFn (fun i : Fin n => (a i, d i))).filter (fun x => decide (0 < x.2.natDegree))
      let L₁ : List (Polynomial K × Polynomial K) :=
        ((List.finRange J).filter (fun k => decide (k ≠ t))).map (fun k => (0, p k ^ ν k))
      let L : List (Polynomial K × Polynomial K) :=
        (L₀ ++ L₁).mergeSort (fun x y => decide (x.2.natDegree ≤ y.2.natDegree))
      let n' := L.length
      let a' : Fin n' → Polynomial K := fun i => (L[i]).1
      let d' : Fin n' → Polynomial K := fun i => (L[i]).2
      have hL_mem : ∀ x ∈ L, x.2.Monic ∧ 0 < x.2.natDegree ∧ x.2 ∣ Q' := by
        intro x hx
        rw [List.mem_mergeSort] at hx
        rcases List.mem_append.mp hx with hx0 | hx1
        · rw [List.mem_filter] at hx0
          rcases List.mem_ofFn.mp hx0.1 with ⟨i, rfl⟩
          exact ⟨hd_monic i, of_decide_eq_true hx0.2, hd_dvd' i⟩
        · rw [List.mem_map] at hx1
          rcases hx1 with ⟨k, hk, rfl⟩
          rw [List.mem_filter] at hk
          refine ⟨(hp_monic k).pow _, ?_, ?_⟩
          · rw [Polynomial.natDegree_pow]
            exact Nat.mul_pos (hν_pos k) (hp_irred k).natDegree_pos
          · rw [← hν'_eq k (of_decide_eq_true hk.2)]
            unfold Q' Audit.A2648.Qpoly
            exact Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
      have hd'_monic_deg : ∀ i : Fin n', (d' i).Monic ∧ 0 < (d' i).natDegree := fun i =>
        ⟨(hL_mem (L[i]) (List.getElem_mem _)).1, (hL_mem (L[i]) (List.getElem_mem _)).2.1⟩
      have hd'_dvd : ∀ i : Fin n', d' i ∣ Q' := fun i =>
        (hL_mem (L[i]) (List.getElem_mem _)).2.2
      have hd'_sorted : ∀ i₁ i₂ : Fin n', i₁ ≤ i₂ → (d' i₁).natDegree ≤ (d' i₂).natDegree := by
        have hpair : L.Pairwise (fun x y : Polynomial K × Polynomial K =>
            decide (x.2.natDegree ≤ y.2.natDegree) = true) :=
          List.pairwise_mergeSort (le := fun x y : Polynomial K × Polynomial K =>
              decide (x.2.natDegree ≤ y.2.natDegree))
            (fun _ _ _ hxy hyz => decide_eq_true (le_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz)))
            (fun x y => Bool.or_eq_true _ _ |>.mpr ((Nat.le_total x.2.natDegree y.2.natDegree).imp decide_eq_true decide_eq_true)) _
        rw [List.pairwise_iff_getElem] at hpair
        intro i₁ i₂ hi
        rcases lt_or_eq_of_le hi with hlt | rfl
        · exact of_decide_eq_true (hpair i₁.1 i₂.1 i₁.2 i₂.2 hlt)
        · exact le_refl _
      have hQ'_lcm : ∀ m : Polynomial K, (∀ i : Fin n', d' i ∣ m) → Q' ∣ m := by
        intro m hm
        unfold Q' Audit.A2648.Qpoly
        apply finset_prod_dvd_of_pairwise_coprime
        · intro k₁ _ k₂ _ hne
          exact IsCoprime.pow_left (IsCoprime.pow_right (isCoprime_of_monic_irred_ne
            (hp_monic k₁) (hp_irred k₁) (hp_monic k₂) (hp_irred k₂) (fun h => hne (hp_inj h))))
        · intro k _
          by_cases hk : k = t
          · rw [hk, hν'_t]
            have hi₀_pos : 0 < (d i₀).natDegree := by
              have hle : (p t ^ ν_t').natDegree ≤ (d i₀).natDegree :=
                Polynomial.natDegree_le_of_dvd hi₀ (hd_monic i₀).ne_zero
              rw [Polynomial.natDegree_pow] at hle
              have := (hp_irred t).natDegree_pos
              nlinarith
            have hmem0 : (a i₀, d i₀) ∈ L₀ := List.mem_filter.mpr
              ⟨List.mem_ofFn.mpr ⟨i₀, rfl⟩, decide_eq_true hi₀_pos⟩
            have hmemL : (a i₀, d i₀) ∈ L :=
              (List.mem_mergeSort).mpr (List.mem_append_left _ hmem0)
            rcases List.mem_iff_getElem.mp hmemL with ⟨idx, hidx, hget⟩
            have hd_eq : d' ⟨idx, hidx⟩ = d i₀ := congrArg Prod.snd hget
            exact dvd_trans hi₀ (hd_eq ▸ hm ⟨idx, hidx⟩)
          · rw [hν'_eq k hk]
            have hmem1 : (0, p k ^ ν k) ∈ L₁ := List.mem_map.mpr
              ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hk⟩, rfl⟩
            have hmemL : (0, p k ^ ν k) ∈ L :=
              (List.mem_mergeSort).mpr (List.mem_append_right _ hmem1)
            rcases List.mem_iff_getElem.mp hmemL with ⟨idx, hidx, hget⟩
            have hd_eq : d' ⟨idx, hidx⟩ = p k ^ ν k := congrArg Prod.snd hget
            exact hd_eq ▸ hm ⟨idx, hidx⟩
      let f' : Audit.A2648.ΩOf p ν' := ⟨f.1 %ₘ Q', by
        rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hQ'_monic.ne_zero]
        exact Polynomial.degree_modByMonic_lt f.1 hQ'_monic⟩
      have h1_inst := h1 K n' a' d' J p ν' Q' hd'_monic_deg hd'_sorted hQ'_monic hd'_dvd hQ'_lcm
        (fun k => ⟨hp_monic k, hp_irred k, hν'_pos k⟩) hp_inj hp_sorted rfl
        (Ideal.Quotient.mk (Ideal.span {Q'}) f'.1) t
      rw [← alpha_eq_alpha_j p ν' a' d' hp_monic (fun i => (hd'_monic_deg i).1)
        hd'_dvd t f'] at h1_inst
      rw [← rhs_eq_rhs_s4 p ν' a' d' hp_monic t f'] at h1_inst
      have hBj_eq : Audit.A2648.Bj p ν' a' d' t.1 = Audit.A2648.Bj p ν' a d t.1 := by
        ext g
        simp only [Audit.A2648.Bj, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨idx, hdvd1, hndvd, hmod⟩
          have hmem := (List.mem_mergeSort).mp (List.getElem_mem idx.2)
          rcases List.mem_append.mp hmem with hx0 | hx1
          · rw [List.mem_filter] at hx0
            rcases List.mem_ofFn.mp hx0.1 with ⟨i, hi⟩
            have ha_eq : a' idx = a i := (congrArg Prod.fst hi).symm
            have hd_eq : d' idx = d i := (congrArg Prod.snd hi).symm
            rw [hd_eq] at hdvd1 hndvd
            rw [ha_eq, hd_eq] at hmod
            exact ⟨i, hdvd1, hndvd, hmod⟩
          · rw [List.mem_map] at hx1
            rcases hx1 with ⟨k, hk, heq⟩
            rw [List.mem_filter] at hk
            have hne : k ≠ t := of_decide_eq_true hk.2
            have hd_eq : d' idx = p k ^ ν k := congrArg Prod.snd heq.symm
            rw [hd_eq] at hdvd1 hndvd
            exfalso
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · apply hndvd
              rw [← hν'_eq k hne]
              unfold Audit.A2648.Qpref
              exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
            · have hle : t.1 + 1 ≤ k.1 := hgt
              have hpk : p k ∣ Audit.A2648.Qpref p ν' (t.1 + 1) :=
                dvd_trans (dvd_pow_self _ (hν_pos k).ne') hdvd1
              exact not_dvd_Qpref_of_gt p ν' hp_monic hp_irred hp_inj hle hpk
        · rintro ⟨i, hdvd1, hndvd, hmod⟩
          have hi_pos : 0 < (d i).natDegree := by
            by_contra h0
            have hdeg0 : (d i).natDegree = 0 := by omega
            have hd1 : d i = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hd_monic i) hdeg0
            apply hndvd
            rw [hd1]; exact one_dvd _
          have hmem0 : (a i, d i) ∈ L₀ := List.mem_filter.mpr
            ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, decide_eq_true hi_pos⟩
          have hmemL : (a i, d i) ∈ L :=
            (List.mem_mergeSort).mpr (List.mem_append_left _ hmem0)
          rcases List.mem_iff_getElem.mp hmemL with ⟨idx, hidx, hget⟩
          refine ⟨⟨idx, hidx⟩, ?_, ?_, ?_⟩
          · simpa [d', congrArg Prod.snd hget] using hdvd1
          · simpa [d', congrArg Prod.snd hget] using hndvd
          · simpa [a', d', congrArg Prod.fst hget, congrArg Prod.snd hget] using hmod
      have halpha_eq : Audit.A2648.alpha p ν a d t.1 f = Audit.A2648.alpha p ν' a' d' t.1 f' := by
        rw [alpha_scale_of_dvd p ν ν' a d hp_monic hp_irred hp_inj t hν'_eq (by rw [hν'_t]; exact hν_t'_le)
          hd_monic hd_dvd' f]
        unfold Audit.A2648.alpha
        rw [hBj_eq]
      have hrhs_eq :
          (∑ r ∈ Finset.Icc 1 (ν' t), ∑ g ∈ Audit.A2648.monicDivisors (Audit.A2648.Qpref p ν' t.1),
            ∑ i ∈ Finset.univ.filter (fun i => d' i = g * (p t) ^ r),
              (if f'.1 %ₘ g = (a' i) %ₘ g then (1 : ℝ) else 0)
                / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ r)) =
          (∑ r ∈ Finset.Icc 1 (ν t), ∑ g ∈ Audit.A2648.monicDivisors (Audit.A2648.Qpref p ν t.1),
            ∑ i ∈ Finset.univ.filter (fun i => d i = g * (p t) ^ r),
              (if f.1 %ₘ g = (a i) %ₘ g then (1 : ℝ) else 0)
                / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ r)) := by
        have hQpref_t : Audit.A2648.Qpref p ν' t.1 = Audit.A2648.Qpref p ν t.1 :=
          Qpref_congr_lt p ν ν' t.1 (fun k hk => hν'_eq k (Fin.ne_of_lt hk))
        rw [hQpref_t, hν'_t]
        have hsub_r : Finset.Icc 1 (ν t) = Finset.Icc 1 ν_t' ∪ Finset.Icc (ν_t' + 1) (ν t) := by
          ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj_r : Disjoint (Finset.Icc 1 ν_t') (Finset.Icc (ν_t' + 1) (ν t)) := by
          rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hsub_r, Finset.sum_union hdisj_r]
        have hzero_r : ∑ r ∈ Finset.Icc (ν_t' + 1) (ν t),
            ∑ g ∈ Audit.A2648.monicDivisors (Audit.A2648.Qpref p ν t.1),
              ∑ i ∈ Finset.univ.filter (fun i => d i = g * (p t) ^ r),
                (if f.1 %ₘ g = (a i) %ₘ g then (1 : ℝ) else 0)
                  / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ r) = 0 := by
          apply Finset.sum_eq_zero
          intro r hr
          rw [Finset.mem_Icc] at hr
          apply Finset.sum_eq_zero
          intro g _
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_filter] at hi
          exfalso
          exact hno_gt i r hr.1 ⟨g, by rw [hi.2, mul_comm]⟩
        rw [hzero_r, add_zero]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_Icc] at hr
        apply Finset.sum_congr rfl
        intro g hg
        have hg_dvd : g ∣ Audit.A2648.Qpref p ν t.1 := by
          unfold Audit.A2648.monicDivisors at hg
          rw [Finset.mem_image] at hg
          rcases hg with ⟨⟨g', _, hg'_dvd, _⟩, _, rfl⟩
          exact hg'_dvd
        have hQp_dvd_Q' : Audit.A2648.Qpref p ν t.1 ∣ Q' := by
          rw [← hQpref_t]; dsimp only [Q']; exact Qpref_dvd_Qpoly p ν' t.1
        have hf_mod : f'.1 %ₘ g = f.1 %ₘ g := by
          have hg_monic : g.Monic := by
            unfold Audit.A2648.monicDivisors at hg
            rw [Finset.mem_image] at hg
            rcases hg with ⟨⟨g', hg'_monic, _, _⟩, _, rfl⟩
            exact hg'_monic
          rw [modByMonic_eq_iff_dvd hg_monic]
          have : Q' ∣ f'.1 - f.1 := dvd_modByMonic_sub_self f.1 Q'
          exact dvd_trans (dvd_trans hg_dvd hQp_dvd_Q') this
        have hperm : L.Perm (L₀ ++ L₁) := List.mergeSort_perm _ _
        have hsum_eq : (∑ i : Fin n', if d' i = g * (p t) ^ r then
            (if f'.1 %ₘ g = (a' i) %ₘ g then (1 : ℝ) else 0)
              / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ r) else 0) =
            (∑ i : Fin n, if d i = g * (p t) ^ r then
            (if f.1 %ₘ g = (a i) %ₘ g then (1 : ℝ) else 0)
              / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ r) else 0) := by
          let F_fun : Polynomial K × Polynomial K → ℝ := fun x =>
            if x.2 = g * (p t) ^ r then
              (if f.1 %ₘ g = x.1 %ₘ g then (1 : ℝ) else 0)
                / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ r)
            else 0
          have hL_sum : (∑ i : Fin n', F_fun (L[i])) = (L.map F_fun).sum := by
            have h1 : (List.ofFn (fun i : Fin n' => L[i])).map F_fun = List.ofFn (fun i : Fin n' => F_fun L[i]) := by
              rw [List.map_ofFn]; rfl
            have h2 : List.ofFn (fun i : Fin n' => L[i]) = L := by
              apply List.ext_getElem (by simp [n'])
              intro i _ _
              simp
            rw [← List.sum_ofFn, ← h1, h2]
          have hLHS : (∑ i : Fin n', if d' i = g * (p t) ^ r then
              (if f'.1 %ₘ g = (a' i) %ₘ g then (1 : ℝ) else 0)
                / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ r) else 0) =
              (L.map F_fun).sum := by
            rw [← hL_sum]
            apply Finset.sum_congr rfl
            intro i _
            simp only [F_fun, hf_mod, a', d']
          rw [hLHS, (hperm.map F_fun).sum_eq, List.map_append, List.sum_append]
          have hL1_zero : (L₁.map F_fun).sum = 0 := by
            apply List.sum_eq_zero
            intro v hv
            rw [List.mem_map] at hv
            rcases hv with ⟨x, hx, rfl⟩
            rw [List.mem_map] at hx
            rcases hx with ⟨k, hk, rfl⟩
            rw [List.mem_filter] at hk
            have hne : k ≠ t := of_decide_eq_true hk.2
            simp only [F_fun]
            rw [if_neg]
            intro heq
            have hpt_dvd : p t ∣ p k ^ ν k :=
              dvd_trans (dvd_pow_self _ (by omega : r ≠ 0)) ⟨g, by rw [heq, mul_comm]⟩
            have hpt_k : p t ∣ p k := (hp_irred t).prime.dvd_of_dvd_pow hpt_dvd
            have hcop := isCoprime_of_monic_irred_ne (hp_monic t) (hp_irred t)
              (hp_monic k) (hp_irred k) (fun h => hne (hp_inj h).symm)
            exact (hp_irred t).not_isUnit (hcop.isUnit_of_dvd' (dvd_refl _) hpt_k)
          rw [hL1_zero, add_zero]
          have hL0_sum : (L₀.map F_fun).sum =
              (∑ i : Fin n, if d i = g * (p t) ^ r then
                (if f.1 %ₘ g = (a i) %ₘ g then (1 : ℝ) else 0)
                  / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ r) else 0) := by
            have hlist : ∀ (xs : List (Polynomial K × Polynomial K)),
                ((xs.filter (fun x => decide (0 < x.2.natDegree))).map F_fun).sum =
                (xs.map (fun x => if 0 < x.2.natDegree then F_fun x else 0)).sum := by
              intro xs
              induction xs with
              | nil => simp
              | cons x xs ih =>
                by_cases hpos : 0 < x.2.natDegree
                · simp [List.filter_cons_of_pos, decide_eq_true hpos, hpos, ih]
                · simp [List.filter_cons_of_neg, decide_eq_false hpos, hpos, ih]
            rw [hlist, List.map_ofFn, List.sum_ofFn]
            apply Finset.sum_congr rfl
            intro i _
            by_cases hpos : 0 < (d i).natDegree
            · simp [hpos, F_fun]
            · have hdeg0 : (d i).natDegree = 0 := by omega
              have hne : d i ≠ g * (p t) ^ r := by
                intro heq
                have hle : (p t ^ r).natDegree ≤ (d i).natDegree := by
                  rw [heq]; exact Polynomial.natDegree_le_of_dvd (dvd_mul_left _ _) (by
                    rw [← heq]; exact (hd_monic i).ne_zero)
                rw [Polynomial.natDegree_pow] at hle
                have := (hp_irred t).natDegree_pos
                nlinarith
              simp [hpos, hne]
          exact hL0_sum
        rw [Finset.sum_filter, Finset.sum_filter]
        exact hsum_eq
      rw [halpha_eq, ← hrhs_eq]
      exact h1_inst
    · have hBj_empty : Audit.A2648.Bj p ν a d t.1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro g hg
        simp only [Audit.A2648.Bj, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rcases hg with ⟨i, hdvd1, hndvd, _⟩
        have hnot_dvd : ¬ (p t ∣ d i) := by
          intro h
          exact hSt ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
        rw [Qpref_succ_eq] at hdvd1
        have hcop : IsCoprime (p t ^ ν t) (d i) := by
          apply IsCoprime.pow_left
          rw [(hp_irred t).coprime_iff_not_dvd]
          exact hnot_dvd
        exact hndvd (hcop.symm.dvd_of_dvd_mul_right hdvd1)
      have halpha0 : Audit.A2648.alpha p ν a d t.1 f = 0 := by
        unfold Audit.A2648.alpha
        rw [hBj_empty, Finset.inter_empty, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [halpha0]
      apply Finset.sum_nonneg
      intro r _
      apply Finset.sum_nonneg
      intro g _
      apply Finset.sum_nonneg
      intro i _
      apply div_nonneg
      · split_ifs <;> norm_num
      · apply pow_nonneg
        apply pow_nonneg
        exact Nat.cast_nonneg _


lemma claim_4_via_ringEquiv {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] (eR : F ≃+* K) (hcard : Fintype.card F = Fintype.card K)
    {J n : ℕ} (p : Fin J → Polynomial K) (ν : Fin J → ℕ) (a d : Fin n → Polynomial K)
    (hp_monic : ∀ i, (p i).Monic) (hp_irred : ∀ i, Irreducible (p i)) (hp_inj : Function.Injective p)
    (hν_pos : ∀ i, 0 < ν i) (hp_sorted : ∀ i j : Fin J, (i : ℕ) ≤ (j : ℕ) → (p i).natDegree ≤ (p j).natDegree)
    (hd_monic : ∀ i, (d i).Monic) (hd_dvd : ∀ i, d i ∣ Audit.A2648.Qpoly p ν)
    (t : Fin J) (f : Audit.A2648.ΩOf p ν)
    (hF : ∀ (pF : Fin J → Polynomial F) (νF : Fin J → ℕ) (aF dF : Fin n → Polynomial F),
      (∀ i, (pF i).Monic) → (∀ i, Irreducible (pF i)) → Function.Injective pF →
      (∀ i, 0 < νF i) →
      (∀ i j : Fin J, (i : ℕ) ≤ (j : ℕ) → (pF i).natDegree ≤ (pF j).natDegree) →
      (∀ i, (dF i).Monic) → (∀ i, dF i ∣ Audit.A2648.Qpoly pF νF) →
      ∀ (tF : Fin J) (fF : Audit.A2648.ΩOf pF νF),
        Audit.A2648.alpha pF νF aF dF tF.1 fF
          ≤ ∑ r ∈ Finset.Icc 1 (νF tF), ∑ g ∈ Audit.A2648.monicDivisors (Audit.A2648.Qpref pF νF tF.1),
            ∑ i ∈ Finset.univ.filter (fun i => dF i = g * (pF tF) ^ r),
              (if fF.1 %ₘ g = (aF i) %ₘ g then (1 : ℝ) else 0)
                / (((Fintype.card F : ℝ) ^ ((pF tF).natDegree)) ^ r)) :
    Audit.A2648.alpha p ν a d t.1 f
      ≤ ∑ r ∈ Finset.Icc 1 (ν t), ∑ g ∈ Audit.A2648.monicDivisors (Audit.A2648.Qpref p ν t.1),
        ∑ i ∈ Finset.univ.filter (fun i => d i = g * (p t) ^ r),
          (if f.1 %ₘ g = (a i) %ₘ g then (1 : ℝ) else 0)
            / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ r) := by
  let eP : Polynomial F ≃+* Polynomial K :=
    { toFun := Polynomial.map (eR : F →+* K)
      invFun := Polynomial.map (eR.symm : K →+* F)
      left_inv := fun g => by rw [Polynomial.map_map]; simp
      right_inv := fun g => by rw [Polynomial.map_map]; simp
      map_mul' := fun x y => Polynomial.map_mul _
      map_add' := fun x y => Polynomial.map_add _ }
  have heP_def : ∀ g : Polynomial F, eP g = g.map (eR : F →+* K) := fun _ => rfl
  have hePsym_def : ∀ g : Polynomial K, eP.symm g = g.map (eR.symm : K →+* F) := fun _ => rfl
  have hdeg_sym : ∀ g : Polynomial K, (eP.symm g).natDegree = g.natDegree := fun g => by
    rw [hePsym_def]; exact Polynomial.natDegree_map_eq_of_injective eR.symm.injective g
  have hdeg : ∀ g : Polynomial F, (eP g).natDegree = g.natDegree := fun g => by
    rw [heP_def]; exact Polynomial.natDegree_map_eq_of_injective eR.injective g
  have hdeg'_sym : ∀ g : Polynomial K, (eP.symm g).degree = g.degree := fun g => by
    rw [hePsym_def]; exact Polynomial.degree_map_eq_of_injective eR.symm.injective g
  have hmon_sym : ∀ {g : Polynomial K}, g.Monic → (eP.symm g).Monic := fun hg => by
    rw [hePsym_def]; exact hg.map _
  have hmon : ∀ {g : Polynomial F}, g.Monic → (eP g).Monic := fun hg => by
    rw [heP_def]; exact hg.map _
  have hmod_sym : ∀ (x g : Polynomial K), g.Monic → eP.symm (x %ₘ g) = eP.symm x %ₘ eP.symm g := by
    intro x g hg
    rw [hePsym_def, hePsym_def, hePsym_def]
    exact Polynomial.map_modByMonic (eR.symm : K →+* F) hg
  let pF : Fin J → Polynomial F := fun i => eP.symm (p i)
  let aF : Fin n → Polynomial F := fun i => eP.symm (a i)
  let dF : Fin n → Polynomial F := fun i => eP.symm (d i)
  have hQp_eq : Audit.A2648.Qpoly pF ν = eP.symm (Audit.A2648.Qpoly p ν) := by
    unfold Audit.A2648.Qpoly
    simp only [pF, map_prod, map_pow]
  have hQpref_eq : ∀ k, Audit.A2648.Qpref pF ν k = eP.symm (Audit.A2648.Qpref p ν k) := by
    intro k
    unfold Audit.A2648.Qpref
    simp only [pF, map_prod, map_pow]
  have hQdeg : (Audit.A2648.Qpoly pF ν).natDegree = (Audit.A2648.Qpoly p ν).natDegree := by
    rw [hQp_eq, hdeg_sym]
  let φ : Audit.A2648.ΩOf pF ν ≃ Audit.A2648.ΩOf p ν :=
    { toFun := fun g => ⟨eP g.1, by
        rw [Polynomial.mem_degreeLT, ← hQdeg]
        have := g.2
        rw [Polynomial.mem_degreeLT] at this
        rw [heP_def, Polynomial.degree_map_eq_of_injective eR.injective]
        exact this⟩
      invFun := fun g => ⟨eP.symm g.1, by
        rw [Polynomial.mem_degreeLT, hQdeg, hdeg'_sym g.1]
        exact Polynomial.mem_degreeLT.mp g.2⟩
      left_inv := fun g => by ext1; simp
      right_inv := fun g => by ext1; simp }
  let fF : Audit.A2648.ΩOf pF ν := φ.symm f
  have h0_inst := hF pF ν aF dF
    (fun i => hmon_sym (hp_monic i))
    (fun i => (MulEquiv.irreducible_iff eP.symm.toMulEquiv).mpr (hp_irred i))
    (eP.symm.injective.comp hp_inj)
    hν_pos
    (fun i j hij => by dsimp only [pF]; rw [hdeg_sym, hdeg_sym]; exact hp_sorted i j hij)
    (fun i => hmon_sym (hd_monic i))
    (fun i => by rw [hQp_eq]; exact map_dvd eP.symm (hd_dvd i))
    t fF
  have halpha_eq : Audit.A2648.alpha p ν a d t.1 f = Audit.A2648.alpha pF ν aF dF t.1 fF := by
    unfold Audit.A2648.alpha
    have hF_card : (Audit.A2648.Fibre pF ν t.1 fF).card = (Audit.A2648.Fibre p ν t.1 f).card := by
      refine Finset.card_bij (fun g _ => φ g) ?_ (fun _ _ _ _ h => φ.injective h) ?_
      · intro g hg
        simp only [Audit.A2648.Fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        have hg' := congrArg eP hg
        dsimp only [φ, fF, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hg' ⊢
        rw [hQpref_eq] at hg'
        have hQp_mon := Qpref_monic hp_monic ν t.1
        have h1 : eP (g.1 %ₘ eP.symm (Audit.A2648.Qpref p ν t.1)) =
            eP g.1 %ₘ Audit.A2648.Qpref p ν t.1 := by
          have := hmod_sym (eP g.1) (Audit.A2648.Qpref p ν t.1) hQp_mon
          simpa using congrArg eP this.symm
        have h2 : eP (eP.symm f.1 %ₘ eP.symm (Audit.A2648.Qpref p ν t.1)) =
            f.1 %ₘ Audit.A2648.Qpref p ν t.1 := by
          have := hmod_sym f.1 (Audit.A2648.Qpref p ν t.1) hQp_mon
          simpa using congrArg eP this.symm
        simpa [h1, h2] using hg'
      · intro g hg
        refine ⟨φ.symm g, ?_, φ.apply_symm_apply g⟩
        simp only [Audit.A2648.Fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        dsimp only [φ, fF, Equiv.coe_fn_symm_mk]
        rw [hQpref_eq, ← hmod_sym _ _ (Qpref_monic hp_monic ν t.1),
          ← hmod_sym _ _ (Qpref_monic hp_monic ν t.1), hg]
    have hFB_card : (Audit.A2648.Fibre pF ν t.1 fF ∩ Audit.A2648.Bj pF ν aF dF t.1).card =
        (Audit.A2648.Fibre p ν t.1 f ∩ Audit.A2648.Bj p ν a d t.1).card := by
      refine Finset.card_bij (fun g _ => φ g) ?_ (fun _ _ _ _ h => φ.injective h) ?_
      · intro g hg
        simp only [Finset.mem_inter, Audit.A2648.Fibre, Audit.A2648.Bj, Finset.mem_filter,
          Finset.mem_univ, true_and] at hg ⊢
        refine ⟨?_, ?_⟩
        · have hg' := congrArg eP hg.1
          dsimp only [φ, fF, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hg' ⊢
          rw [hQpref_eq] at hg'
          have hQp_mon := Qpref_monic hp_monic ν t.1
          have h1 : eP (g.1 %ₘ eP.symm (Audit.A2648.Qpref p ν t.1)) =
              eP g.1 %ₘ Audit.A2648.Qpref p ν t.1 := by
            have := hmod_sym (eP g.1) (Audit.A2648.Qpref p ν t.1) hQp_mon
            simpa using congrArg eP this.symm
          have h2 : eP (eP.symm f.1 %ₘ eP.symm (Audit.A2648.Qpref p ν t.1)) =
              f.1 %ₘ Audit.A2648.Qpref p ν t.1 := by
            have := hmod_sym f.1 (Audit.A2648.Qpref p ν t.1) hQp_mon
            simpa using congrArg eP this.symm
          simpa [h1, h2] using hg'
        · rcases hg.2 with ⟨i, h1, h2, h3⟩
          refine ⟨i, ?_, ?_, ?_⟩
          · rw [hQpref_eq] at h1; exact (map_dvd_iff eP.symm).mp h1
          · rw [hQpref_eq] at h2; exact fun h => h2 (map_dvd eP.symm h)
          · have h3' := congrArg eP h3
            have hm1 : eP (g.1 %ₘ dF i) = eP g.1 %ₘ d i := by
              have := hmod_sym (eP g.1) (d i) (hd_monic i)
              simpa [dF] using congrArg eP this.symm
            have hm2 : eP (aF i %ₘ dF i) = a i %ₘ d i := by
              have := hmod_sym (a i) (d i) (hd_monic i)
              simpa [aF, dF] using congrArg eP this.symm
            simpa [φ, hm1, hm2] using h3'
      · intro g hg
        refine ⟨φ.symm g, ?_, φ.apply_symm_apply g⟩
        simp only [Finset.mem_inter, Audit.A2648.Fibre, Audit.A2648.Bj, Finset.mem_filter,
          Finset.mem_univ, true_and] at hg ⊢
        refine ⟨?_, ?_⟩
        · dsimp only [φ, fF, Equiv.coe_fn_symm_mk]
          rw [hQpref_eq, ← hmod_sym _ _ (Qpref_monic hp_monic ν t.1),
            ← hmod_sym _ _ (Qpref_monic hp_monic ν t.1), hg.1]
        · rcases hg.2 with ⟨i, h1, h2, h3⟩
          refine ⟨i, ?_, ?_, ?_⟩
          · rw [hQpref_eq]; exact map_dvd eP.symm h1
          · rw [hQpref_eq]; exact fun h => h2 ((map_dvd_iff eP.symm).mp h)
          · dsimp only [φ, Equiv.coe_fn_symm_mk, aF, dF]
            rw [← hmod_sym _ _ (hd_monic i), ← hmod_sym _ _ (hd_monic i), h3]
    rw [hF_card, hFB_card]
  have hrhs_eq :
      (∑ r ∈ Finset.Icc 1 (ν t), ∑ g ∈ Audit.A2648.monicDivisors (Audit.A2648.Qpref pF ν t.1),
        ∑ i ∈ Finset.univ.filter (fun i => dF i = g * (pF t) ^ r),
          (if fF.1 %ₘ g = (aF i) %ₘ g then (1 : ℝ) else 0)
            / (((Fintype.card F : ℝ) ^ ((pF t).natDegree)) ^ r)) =
      (∑ r ∈ Finset.Icc 1 (ν t), ∑ g ∈ Audit.A2648.monicDivisors (Audit.A2648.Qpref p ν t.1),
        ∑ i ∈ Finset.univ.filter (fun i => d i = g * (p t) ^ r),
          (if f.1 %ₘ g = (a i) %ₘ g then (1 : ℝ) else 0)
            / (((Fintype.card K : ℝ) ^ ((p t).natDegree)) ^ r)) := by
    apply Finset.sum_congr rfl
    intro r _
    have hpt_deg : (pF t).natDegree = (p t).natDegree := hdeg_sym (p t)
    rw [hcard, hpt_deg]
    refine Finset.sum_bij (fun g _ => eP g) ?_ (fun _ _ _ _ h => eP.injective h) ?_ ?_
    · intro g hg
      unfold Audit.A2648.monicDivisors at hg ⊢
      rw [Finset.mem_image] at hg ⊢
      rcases hg with ⟨⟨g', hg'_mon, hg'_dvd, hg'_deg⟩, _, rfl⟩
      rw [hQpref_eq] at hg'_dvd hg'_deg
      refine ⟨⟨eP g', hmon hg'_mon, ?_, ?_⟩, Finset.mem_univ _, rfl⟩
      · exact (map_dvd_iff eP.symm).mp (by simpa using hg'_dvd)
      · rw [hdeg, ← hdeg_sym (Audit.A2648.Qpref p ν t.1)]; exact hg'_deg
    · intro g hg
      unfold Audit.A2648.monicDivisors at hg ⊢
      rw [Finset.mem_image] at hg
      rcases hg with ⟨⟨g', hg'_mon, hg'_dvd, hg'_deg⟩, _, rfl⟩
      refine ⟨eP.symm g', Finset.mem_image.mpr ⟨⟨eP.symm g', hmon_sym hg'_mon, ?_, ?_⟩, Finset.mem_univ _, rfl⟩, by simp⟩
      · rw [hQpref_eq]; exact map_dvd eP.symm hg'_dvd
      · rw [hQpref_eq, hdeg_sym, hdeg_sym]; exact hg'_deg
    · intro g hg
      have hg_mon : g.Monic := by
        unfold Audit.A2648.monicDivisors at hg
        rw [Finset.mem_image] at hg
        rcases hg with ⟨⟨g', hg'_mon, _, _⟩, _, rfl⟩
        exact hg'_mon
      have hfilt : Finset.univ.filter (fun i => dF i = g * (pF t) ^ r) =
          Finset.univ.filter (fun i => d i = eP g * (p t) ^ r) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, dF, pF]
        constructor
        · intro h
          have := congrArg eP h
          simpa [map_mul, map_pow] using this
        · intro h
          have := congrArg eP.symm h
          simpa [map_mul, map_pow] using this
      rw [hfilt]
      apply Finset.sum_congr rfl
      intro i _
      have hm_eq : fF.1 %ₘ g = (aF i) %ₘ g ↔ f.1 %ₘ eP g = (a i) %ₘ eP g := by
        have hm1 : eP (fF.1 %ₘ g) = f.1 %ₘ eP g := by
          have := hmod_sym f.1 (eP g) (hmon hg_mon)
          simpa [fF, φ] using congrArg eP this.symm
        have hm2 : eP (aF i %ₘ g) = a i %ₘ eP g := by
          have := hmod_sym (a i) (eP g) (hmon hg_mon)
          simpa [aF] using congrArg eP this.symm
        constructor
        · intro h; rw [← hm1, ← hm2, h]
        · intro h; exact eP.injective (by rw [hm1, hm2, h])
      simp only [hm_eq]
  rw [halpha_eq, ← hrhs_eq]
  exact h0_inst

lemma claim_4_lift (h0 : Audit.A2648.claim_4.{0}) : Audit.A2648.claim_4 := by
  intro K _ _ _ J n p ν a d hp_monic hp_irred hp_inj hν_pos hp_sorted hd_monic hd_dvd t f
  let F : Type := {x : ℕ // x < Fintype.card K}
  let eFin : F ≃ Fin (Fintype.card K) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eK : F ≃ K := eFin.trans (Fintype.equivFin K).symm
  letI : Field F := eK.field
  letI : Fintype F := Fintype.ofEquiv K eK.symm
  letI : DecidableEq F := eK.decidableEq
  let eR : F ≃+* K := eK.ringEquiv
  exact claim_4_via_ringEquiv eR (Fintype.card_congr eK) p ν a d hp_monic hp_irred hp_inj
    hν_pos hp_sorted hd_monic hd_dvd t f (h0 F J n)

lemma claim_4_down (h : Audit.A2648.claim_4) : Audit.A2648.claim_4.{0} := by
  intro K _ _ _ J n p ν a d hp_monic hp_irred hp_inj hν_pos hp_sorted hd_monic hd_dvd t f
  let U := {x : ULift K // True}
  let eU : U ≃ K :=
    { toFun := fun x => x.1.down
      invFun := fun x => ⟨⟨x⟩, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Field U := eU.field
  letI : Fintype U := Fintype.ofEquiv K eU.symm
  letI : DecidableEq U := eU.decidableEq
  let eR : U ≃+* K := eU.ringEquiv
  exact claim_4_via_ringEquiv eR (Fintype.card_congr eU) p ν a d hp_monic hp_irred hp_inj
    hν_pos hp_sorted hd_monic hd_dvd t f (h U J n)

theorem solution : Audit.A2648.claim_4 ↔ Audit.A2648s4.claim_1 :=
  ⟨fun h => solution_zero.mp (claim_4_down h), fun h => claim_4_lift (solution_zero.mpr h)⟩

end Sub.S2648s4

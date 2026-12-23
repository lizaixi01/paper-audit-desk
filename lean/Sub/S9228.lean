import Mathlib
import Audit.A3804

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9228

open Audit.A3804

open scoped BigOperators

variable {R K : Type} [Field R] [Fintype R] [Field K]

theorem w490_card_ge : 2 ≤ Fintype.card R := Fintype.one_lt_card

theorem w490_pow_inj : Function.Injective (fun i : ℕ => Fintype.card R ^ i) := by
  intro i j h
  have hq : 1 < Fintype.card R := Fintype.one_lt_card
  exact pow_right_injective₀ (by omega) (by omega) h

theorem w490_coeff_support {p : Polynomial K} (hp : ntLinearized R K p) {n : ℕ}
    (hn : p.coeff n ≠ 0) : ∃ i, n = Fintype.card R ^ i := by
  by_contra h
  push_neg at h
  apply hn
  rcases hp with ⟨k, c, rfl⟩
  simp only [ntPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg (fun he => h (j : ℕ) he.symm)]

theorem w490_of_coeff_support {p : Polynomial K}
    (h : ∀ n, p.coeff n ≠ 0 → ∃ i, n = Fintype.card R ^ i) : ntLinearized R K p := by
  refine ⟨p.natDegree + 1, fun i => p.coeff (Fintype.card R ^ (i : ℕ)), ?_⟩
  ext n
  have hcoeff : (ntPolynomial R K (fun i : Fin (p.natDegree + 1) =>
      p.coeff (Fintype.card R ^ (i : ℕ)))).coeff n
      = ∑ j : Fin (p.natDegree + 1),
        (Polynomial.monomial (Fintype.card R ^ (j : ℕ))
          (p.coeff (Fintype.card R ^ (j : ℕ)))).coeff n := by
    simp only [ntPolynomial, Polynomial.finsetSum_coeff]
  rw [hcoeff]
  by_cases hn : ∃ i, n = Fintype.card R ^ i
  · rcases hn with ⟨i, rfl⟩
    by_cases hi : i < p.natDegree + 1
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [Polynomial.coeff_monomial]
      · intro j _ hj
        have hji : (j : ℕ) ≠ i := fun he => hj (Fin.ext he)
        have hne : Fintype.card R ^ (j : ℕ) ≠ Fintype.card R ^ i :=
          fun he => hji (w490_pow_inj (R := R) he)
        simp [Polynomial.coeff_monomial, hne]
      · simp [hi]
    · have hlt : p.natDegree < Fintype.card R ^ i := by
        have h1 : p.natDegree < 2 ^ (p.natDegree + 1) := by
          have := Nat.lt_two_pow_self (n := p.natDegree + 1)
          omega
        have h2 : 2 ^ (p.natDegree + 1) ≤ Fintype.card R ^ (p.natDegree + 1) :=
          Nat.pow_le_pow_left w490_card_ge _
        have h3 : Fintype.card R ^ (p.natDegree + 1) ≤ Fintype.card R ^ i :=
          Nat.pow_le_pow_right Fintype.card_pos (by omega)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hji : (j : ℕ) ≠ i := by
        have := j.2; omega
      have hne : Fintype.card R ^ (j : ℕ) ≠ Fintype.card R ^ i :=
        fun he => hji (w490_pow_inj (R := R) he)
      simp [Polynomial.coeff_monomial, hne]
  · push_neg at hn
    have hp0 : p.coeff n = 0 := by
      by_contra hc
      rcases h n hc with ⟨i, hi⟩
      exact hn i hi
    rw [hp0]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hne : Fintype.card R ^ (j : ℕ) ≠ n := fun he => hn (j : ℕ) he.symm
    simp [Polynomial.coeff_monomial, hne]

theorem w490_zero : ntLinearized R K (0 : Polynomial K) :=
  ⟨0, fun _ => 0, by simp [ntPolynomial]⟩

theorem w490_add {p q : Polynomial K} (hp : ntLinearized R K p)
    (hq : ntLinearized R K q) : ntLinearized R K (p + q) := by
  apply w490_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_add] at hn
  by_cases h1 : p.coeff n = 0
  · exact w490_coeff_support hq (by simpa [h1] using hn)
  · exact w490_coeff_support hp h1

theorem w490_sub {p q : Polynomial K} (hp : ntLinearized R K p)
    (hq : ntLinearized R K q) : ntLinearized R K (p - q) := by
  apply w490_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_sub] at hn
  by_cases h1 : p.coeff n = 0
  · exact w490_coeff_support hq (by simpa [h1] using hn)
  · exact w490_coeff_support hp h1

theorem w490_monomial (n : ℕ) (c : K) :
    ntLinearized R K (Polynomial.monomial (Fintype.card R ^ n) c) := by
  apply w490_of_coeff_support
  intro m hm
  rw [Polynomial.coeff_monomial] at hm
  by_cases he : Fintype.card R ^ n = m
  · exact ⟨n, he.symm⟩
  · simp [he] at hm

theorem w490_C_mul {c : K} {p : Polynomial K} (hp : ntLinearized R K p) :
    ntLinearized R K (Polynomial.C c * p) := by
  apply w490_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_C_mul] at hn
  exact w490_coeff_support hp (fun h0 => hn (by rw [h0, mul_zero]))

theorem w490_natDegree_pow {p : Polynomial K} (hp : ntLinearized R K p) (h0 : p ≠ 0) :
    ∃ t, p.natDegree = Fintype.card R ^ t :=
  w490_coeff_support hp (by
    have := Polynomial.leadingCoeff_ne_zero.mpr h0
    rwa [Polynomial.leadingCoeff] at this)

theorem w490_coeff_zero {p : Polynomial K} (hp : ntLinearized R K p) : p.coeff 0 = 0 := by
  by_contra hc
  rcases w490_coeff_support hp hc with ⟨i, hi⟩
  have hq : 0 < Fintype.card R := Fintype.card_pos
  have : 0 < Fintype.card R ^ i := pow_pos hq i
  omega

theorem w490_of_sum_monomial {k : ℕ} {e : Fin k → ℕ} {d : Fin k → K}
    (he : ∀ j, ∃ i, e j = Fintype.card R ^ i) :
    ntLinearized R K (∑ j, Polynomial.monomial (e j) (d j)) := by
  apply w490_of_coeff_support
  intro m hm
  by_contra hcon
  push_neg at hcon
  apply hm
  have hcoeff : (∑ j, Polynomial.monomial (e j) (d j)).coeff m
      = ∑ j, (Polynomial.monomial (e j) (d j)).coeff m := by
    simp only [Polynomial.finsetSum_coeff]
  rw [hcoeff]
  apply Finset.sum_eq_zero
  intro j _
  rcases he j with ⟨i, hi⟩
  rw [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg]
  intro heq
  exact hcon i (by rw [← hi, heq])

theorem w490_char_pow [Algebra R K] : ∃ p s : ℕ, Nat.Prime p ∧ CharP K p ∧ Fintype.card R = p ^ s := by
  obtain ⟨s, hp, hcard⟩ := FiniteField.card R (ringChar R)
  refine ⟨ringChar R, (s : ℕ), hp, ?_, hcard⟩
  refine ⟨fun x => ?_⟩
  have hinj : Function.Injective (algebraMap R K) := (algebraMap R K).injective
  have hcast : (x : K) = algebraMap R K (x : R) :=
    (map_natCast (algebraMap R K) x).symm
  rw [hcast, ← map_zero (algebraMap R K)]
  constructor
  · intro h
    exact (CharP.cast_eq_zero_iff R (ringChar R) x).mp (hinj h)
  · intro h
    rw [(CharP.cast_eq_zero_iff R (ringChar R) x).mpr h, map_zero]

theorem w490_pow_linearized [Algebra R K] {b : Polynomial K} (hb : ntLinearized R K b) (n : ℕ) :
    ntLinearized R K (b ^ (Fintype.card R ^ n)) := by
  rcases hb with ⟨k, d, rfl⟩
  obtain ⟨p, s, hp, hchar, hcard⟩ := w490_char_pow (R := R) (K := K)
  haveI : CharP K p := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  have hexp : Fintype.card R ^ n = p ^ (s * n) := by rw [hcard, pow_mul]
  have hsum : (ntPolynomial R K d) ^ (Fintype.card R ^ n)
      = ∑ j : Fin k, Polynomial.monomial (Fintype.card R ^ ((j : ℕ) + n))
          ((d j) ^ (Fintype.card R ^ n)) := by
    rw [hexp]
    simp only [ntPolynomial]
    rw [sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.monomial_pow, ← hexp, ← pow_add]
  rw [hsum]
  exact w490_of_sum_monomial (fun j => ⟨(j : ℕ) + n, rfl⟩)

theorem w490_monomial_comp_linearized [Algebra R K] {b : Polynomial K} (hb : ntLinearized R K b)
    (n : ℕ) (c : K) :
    ntLinearized R K ((Polynomial.monomial (Fintype.card R ^ n) c).comp b) := by
  rw [Polynomial.monomial_comp]
  exact w490_C_mul (w490_pow_linearized hb n)

theorem w490_comp_monomial_linearized {b : Polynomial K} (hb : ntLinearized R K b)
    (n : ℕ) (c : K) :
    ntLinearized R K (b.comp (Polynomial.monomial (Fintype.card R ^ n) c)) := by
  rcases hb with ⟨k, d, rfl⟩
  have hsum : (ntPolynomial R K d).comp (Polynomial.monomial (Fintype.card R ^ n) c)
      = ∑ j : Fin k, Polynomial.monomial (Fintype.card R ^ (n + (j : ℕ)))
          (d j * c ^ (Fintype.card R ^ (j : ℕ))) := by
    simp only [ntPolynomial, Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.monomial_comp, Polynomial.monomial_pow, Polynomial.C_mul_monomial,
      ← pow_add]
  rw [hsum]
  exact w490_of_sum_monomial (fun j => ⟨n + (j : ℕ), rfl⟩)

theorem w490_comp_add_of_linearized [Algebra R K] {b : Polynomial K}
    (hb : ntLinearized R K b) (x y : Polynomial K) :
    b.comp (x + y) = b.comp x + b.comp y := by
  rcases hb with ⟨k, d, rfl⟩
  obtain ⟨p, s, hp, hchar, hcard⟩ := w490_char_pow (R := R) (K := K)
  haveI : CharP K p := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [ntPolynomial, Polynomial.sum_comp, Polynomial.monomial_comp,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hexp : Fintype.card R ^ (j : ℕ) = p ^ (s * (j : ℕ)) := by rw [hcard, pow_mul]
  rw [hexp, add_pow_char_pow, mul_add]

theorem w490_comp_sub_of_linearized [Algebra R K] {b : Polynomial K}
    (hb : ntLinearized R K b) (x y : Polynomial K) :
    b.comp (x - y) = b.comp x - b.comp y := by
  have h := w490_comp_add_of_linearized hb (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem w490_monic_prod_X_sub_C {ι : Type} (s : Finset ι) (f : ι → K) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).Monic ∧
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).natDegree = s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨Polynomial.Monic.mul (Polynomial.monic_X_sub_C (f a)) ih.1, ?_⟩
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C (f a)).ne_zero ih.1.ne_zero,
      Polynomial.natDegree_X_sub_C, ih.2]
    omega

theorem w490_prod_comp {ι : Type} (s : Finset ι) (f : ι → Polynomial K)
    (g : Polynomial K) :
    (∏ i ∈ s, f i).comp g = ∏ i ∈ s, (f i).comp g := by
  classical
  induction s using Finset.induction with
  | empty => simp [Polynomial.one_comp]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_comp, ih]

theorem w490_pow_card_iter (c : R) (j : ℕ) :
    c ^ (Fintype.card R ^ j) = c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, FiniteField.pow_card, ih]

theorem w490_algebraMap_pow_card_iter [Algebra R K] (c : R) (j : ℕ) :
    (algebraMap R K c) ^ (Fintype.card R ^ j) = algebraMap R K c := by
  rw [← map_pow, w490_pow_card_iter]

theorem w490_eval_algebraMap_mul [Algebra R K] {p : Polynomial K}
    (hp : ntLinearized R K p) (c : R) (x : K) :
    p.eval (algebraMap R K c * x) = algebraMap R K c * p.eval x := by
  rcases hp with ⟨k, coeff, rfl⟩
  rw [ntPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_monomial, Polynomial.eval_monomial, mul_pow,
    w490_algebraMap_pow_card_iter]
  ring

theorem w490_prod_algebraMap [Algebra R K] :
    ∏ c : R, (Polynomial.X - Polynomial.C (algebraMap R K c)) =
      Polynomial.X ^ Fintype.card R - Polynomial.X := by
  classical
  have hq2 : 2 ≤ Fintype.card R := Fintype.one_lt_card
  obtain ⟨hSmonic, hSdeg⟩ := w490_monic_prod_X_sub_C (Finset.univ)
    (fun c : R => algebraMap R K c)
  rw [Finset.card_univ] at hSdeg
  by_contra hne
  set D : Polynomial K := (∏ c : R, (Polynomial.X - Polynomial.C (algebraMap R K c))) - (Polynomial.X ^ Fintype.card R - Polynomial.X) with hD
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  have hdegD : D.degree < (Fintype.card R : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [hD, Polynomial.coeff_sub]
    have hSm : (∏ c : R, (Polynomial.X - Polynomial.C (algebraMap R K c))).coeff m = if m = Fintype.card R then 1 else 0 := by
      by_cases hmq : m = Fintype.card R
      · subst hmq
        rw [if_pos rfl, ← hSdeg]
        exact hSmonic.leadingCoeff
      · rw [if_neg hmq]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hSdeg]; omega)
    rw [hSm]
    by_cases hmq : m = Fintype.card R
    · subst m
      simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        show Fintype.card R ≠ 1 by omega, show (1 : ℕ) ≠ Fintype.card R by omega]
    · have hm1 : m ≠ 1 := by omega
      simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        hmq, hm1, Ne.symm hmq, Ne.symm hm1]
  have hnatD : D.natDegree < Fintype.card R := by
    rw [Polynomial.degree_eq_natDegree hD0] at hdegD
    exact_mod_cast hdegD
  have hroots : Finset.univ.image (algebraMap R K) ⊆ D.roots.toFinset := by
    intro y hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD0, Polynomial.IsRoot, hD,
      Polynomial.eval_sub]
    have hevalS : (∏ c' : R, (Polynomial.X - Polynomial.C (algebraMap R K c'))).eval
        (algebraMap R K c) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp)
    rw [hevalS, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      show (algebraMap R K c) ^ Fintype.card R = algebraMap R K c from by
        simpa using w490_algebraMap_pow_card_iter (R := R) (K := K) c 1,
      sub_self, sub_zero]
  have hcard : Fintype.card R ≤ D.natDegree := by
    have h1 := Finset.card_le_card hroots
    rw [Finset.card_image_of_injective _ (algebraMap R K).injective,
      Finset.card_univ] at h1
    exact h1.trans ((Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots' D))
  omega

theorem w490_prod_shift [Algebra R K] (Y : Polynomial K) {d : K} (hd : d ≠ 0) :
    ∏ c : R, (Y - Polynomial.C (algebraMap R K c * d)) =
      Y ^ Fintype.card R - Polynomial.C (d ^ (Fintype.card R - 1)) * Y := by
  classical
  have hq1 : 1 ≤ Fintype.card R := Fintype.card_pos
  have hfactor : ∀ c : R, Y - Polynomial.C (algebraMap R K c * d) =
      Polynomial.C d * (Polynomial.C d⁻¹ * Y - Polynomial.C (algebraMap R K c)) := by
    intro c
    rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hd,
      Polynomial.C_1, one_mul, ← Polynomial.C_mul, mul_comm d (algebraMap R K c)]
  rw [Finset.prod_congr rfl (fun c _ => hfactor c), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Polynomial.C_pow]
  have hinner : ∏ c : R, (Polynomial.C d⁻¹ * Y - Polynomial.C (algebraMap R K c)) =
      (Polynomial.C d⁻¹ * Y) ^ Fintype.card R - Polynomial.C d⁻¹ * Y := by
    calc ∏ c : R, (Polynomial.C d⁻¹ * Y - Polynomial.C (algebraMap R K c))
        = ∏ c : R, ((Polynomial.X - Polynomial.C (algebraMap R K c)).comp
            (Polynomial.C d⁻¹ * Y)) := by
          apply Finset.prod_congr rfl
          intro c _
          rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      _ = (∏ c : R, (Polynomial.X - Polynomial.C (algebraMap R K c))).comp
            (Polynomial.C d⁻¹ * Y) :=
          (w490_prod_comp (Finset.univ)
            (fun c : R => Polynomial.X - Polynomial.C (algebraMap R K c))
            (Polynomial.C d⁻¹ * Y)).symm
      _ = Polynomial.comp (Polynomial.X ^ Fintype.card R - Polynomial.X)
            (Polynomial.C d⁻¹ * Y) := by rw [w490_prod_algebraMap]
      _ = (Polynomial.C d⁻¹ * Y) ^ Fintype.card R - Polynomial.C d⁻¹ * Y := by
          rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [hinner, mul_sub]
  have e1 : Polynomial.C (d ^ Fintype.card R) * (Polynomial.C d⁻¹ * Y) ^ Fintype.card R = Y ^ Fintype.card R := by
    rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      ← mul_pow, mul_inv_cancel₀ hd, one_pow, Polynomial.C_1, one_mul]
  have e2 : Polynomial.C (d ^ Fintype.card R) * (Polynomial.C d⁻¹ * Y) =
      Polynomial.C (d ^ (Fintype.card R - 1)) * Y := by
    have hdq : d ^ Fintype.card R * d⁻¹ = d ^ (Fintype.card R - 1) := by
      conv_lhs => rw [show Fintype.card R = (Fintype.card R - 1) + 1 by omega, pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]
    rw [← mul_assoc, ← Polynomial.C_mul, hdq]
  rw [e1, e2]

theorem w490_exists_submodule [Algebra R K] (V : Submodule R K)
    [Module.Finite R V] (k : ℕ) (h : k ≤ Module.finrank R V) :
    ∃ W : Submodule R K, W ≤ V ∧ Module.finrank R W = k := by
  classical
  let b := Module.finBasis R V
  let f : Fin k → V := fun i => b (Fin.castLE h i)
  have f_ind : LinearIndependent R f :=
    b.linearIndependent.comp (Fin.castLE h) (Fin.castLE_injective h)
  have ind : LinearIndependent R (V.subtype ∘ f) :=
    f_ind.map' V.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨Submodule.span R (Set.range (V.subtype ∘ f)), Submodule.span_le.2 ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (f i).property
  · simpa using finrank_span_eq_card ind

theorem w490_subspace_poly [Algebra R K] :
    ∀ d : ℕ, ∀ (V : Submodule R K) [Module.Finite R V] [Fintype V],
      Module.finrank R V = d →
      (∏ x : V, (Polynomial.X - Polynomial.C (x.val : K))).Monic ∧
        ntLinearized R K (∏ x : V, (Polynomial.X - Polynomial.C (x.val : K))) := by
  intro d
  induction d with
  | zero =>
    intro V _ _ hV
    classical
    have hcard : Fintype.card V = 1 := by
      have h := Module.card_eq_pow_finrank (K := R) (V := V)
      simp only [hV, pow_zero, Nat.card_eq_fintype_card] at h
      exact h
    obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp hcard
    haveI : Unique V := ⟨⟨u⟩, hu⟩
    have hP : (∏ x : V, (Polynomial.X - Polynomial.C (x.val : K))) =
        Polynomial.X := by
      rw [Fintype.prod_unique]
      have hdef : ((@default V Unique.instInhabited : V) : K) = 0 := by
        have h := (hu (@default V Unique.instInhabited)).trans (hu 0).symm
        rw [h]
        rfl
      simp only [hdef, Polynomial.C_0, sub_zero]
    rw [hP]
    refine ⟨Polynomial.monic_X, ?_⟩
    have h := w490_monomial (R := R) (K := K) 0 (1 : K)
    simpa [Polynomial.monomial_one_one_eq_X] using h
  | succ d ih =>
    intro V _ _ hV
    classical
    obtain ⟨W, hWV, hWdim⟩ := w490_exists_submodule V d (by rw [hV]; omega)
    haveI : Module.Finite R W := Module.Finite.of_injective
      (Submodule.inclusion hWV)
      (Submodule.inclusion_injective hWV)
    haveI : Finite W := Nat.finite_of_card_ne_zero (by
      rw [Module.natCard_eq_pow_finrank (K := R), Nat.card_eq_fintype_card]
      exact pow_ne_zero _ Fintype.card_pos.ne')
    letI : Fintype W := Fintype.ofFinite W
    obtain ⟨hWmonic, hWlin⟩ := ih W hWdim
    set PW : Polynomial K := ∏ w : W, (Polynomial.X - Polynomial.C (w.val : K))
      with hPW
    have hWne : W ≠ V := by
      intro h
      rw [h, hV] at hWdim
      omega
    obtain ⟨v, hvV, hvW⟩ : ∃ v ∈ V, v ∉ W := by
      by_contra h
      push_neg at h
      exact hWne (le_antisymm hWV h)
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hvW W.zero_mem
    have hinf : W ⊓ Submodule.span R {v} = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf] at hx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx.2
      by_cases hc0 : c = 0
      · rw [← hc, hc0, zero_smul]
        exact Submodule.zero_mem _
      · exfalso
        apply hvW
        have h3 := W.smul_mem c⁻¹ hx.1
        rwa [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at h3
    have hfin : Module.finrank R ↥(W ⊔ Submodule.span R {v}) = d + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (K := R) (V := K) W
        (Submodule.span R {v})
      rw [hinf] at h
      simpa [hWdim, finrank_span_singleton hv0] using h
    have hVeq : W ⊔ Submodule.span R {v} = V :=
      Submodule.eq_of_le_of_finrank_eq
        (sup_le hWV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvV)))
        (by rw [hfin, hV])
    have hd : PW.eval v ≠ 0 := by
      intro h
      rw [hPW, Polynomial.eval_prod] at h
      obtain ⟨w, _, hw⟩ := Finset.prod_eq_zero_iff.mp h
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hw
      exact hvW ((sub_eq_zero.mp hw) ▸ w.property)
    let e : R × W ≃ V := Equiv.ofBijective
      (fun p => ⟨p.2.val + p.1 • v,
        V.add_mem (hWV p.2.property) (V.smul_mem p.1 hvV)⟩)
      ⟨by
        intro p₁ p₂ h
        have hval : p₁.2.val + p₁.1 • v = p₂.2.val + p₂.1 • v :=
          congrArg Subtype.val h
        have hc : p₁.1 = p₂.1 := by
          by_contra hc
          have hmem : (p₁.1 - p₂.1) • v ∈ W := by
            have heq : (p₁.1 - p₂.1) • v = p₂.2.val - p₁.2.val := by
              rw [sub_smul]
              linear_combination hval
            rw [heq]
            exact W.sub_mem p₂.2.property p₁.2.property
          have hne : p₁.1 - p₂.1 ≠ 0 := sub_ne_zero.mpr hc
          have hvW' : v ∈ W := by
            have h3 := W.smul_mem (p₁.1 - p₂.1)⁻¹ hmem
            rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3
          exact hvW hvW'
        refine Prod.ext hc (Subtype.ext ?_)
        rw [hc] at hval
        exact add_right_cancel hval,
       by
        intro x
        have hx : x.val ∈ W ⊔ Submodule.span R {v} := hVeq.symm ▸ x.property
        obtain ⟨w, hw, y, hy, hxy⟩ := Submodule.mem_sup.mp hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact ⟨(c, ⟨w, hw⟩), Subtype.ext hxy⟩⟩
    have hprod : (∏ x : V, (Polynomial.X - Polynomial.C (x.val : K))) =
        ∏ c : R, (PW - Polynomial.C (algebraMap R K c * PW.eval v)) := by
      calc (∏ x : V, (Polynomial.X - Polynomial.C (x.val : K)))
          = ∏ p : R × W, (Polynomial.X - Polynomial.C (p.2.val + p.1 • v)) :=
            (Equiv.prod_comp e
              (fun x : V => Polynomial.X - Polynomial.C (x.val : K))).symm
        _ = ∏ c : R, ∏ w : W,
              (Polynomial.X - Polynomial.C (w.val + c • v)) :=
            Fintype.prod_prod_type _
        _ = ∏ c : R, ∏ w : W,
              ((Polynomial.X - Polynomial.C (algebraMap R K c * v)) -
                Polynomial.C w.val) := by
            apply Finset.prod_congr rfl
            intro c _
            apply Finset.prod_congr rfl
            intro w _
            rw [Algebra.smul_def, map_add]
            abel
        _ = ∏ c : R, PW.comp (Polynomial.X - Polynomial.C (algebraMap R K c * v)) := by
            apply Finset.prod_congr rfl
            intro c _
            rw [hPW, w490_prod_comp]
            apply Finset.prod_congr rfl
            intro w _
            rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
        _ = ∏ c : R, (PW - Polynomial.C (algebraMap R K c * PW.eval v)) := by
            apply Finset.prod_congr rfl
            intro c _
            rw [w490_comp_sub_of_linearized hWlin, Polynomial.comp_X,
              Polynomial.comp_C, w490_eval_algebraMap_mul hWlin]
    refine ⟨(w490_monic_prod_X_sub_C (Finset.univ) (fun x : V => x.val)).1, ?_⟩
    rw [hprod, w490_prod_shift PW hd]
    refine w490_sub ?_ (w490_C_mul hWlin)
    have h := w490_pow_linearized (R := R) (K := K) hWlin 1
    rwa [pow_one] at h


theorem w490_claim38 : claim_38 := by
  intro R K _ _ _ _ V _
  haveI : Finite V := Nat.finite_of_card_ne_zero (by
    rw [Module.natCard_eq_pow_finrank (K := R), Nat.card_eq_fintype_card]
    exact pow_ne_zero _ Fintype.card_pos.ne')
  letI : Fintype V := Fintype.ofFinite V
  exact w490_subspace_poly (R := R) (K := K) (Module.finrank R V) V rfl

theorem prove_claim_38 : claim_38 := w490_claim38

end Sub.S9228

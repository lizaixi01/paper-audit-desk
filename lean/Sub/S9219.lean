import Mathlib
import Audit.A3804

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9219

open Audit.A3804

open scoped BigOperators

variable {R F : Type} [Field R] [Fintype R] [Field F]

theorem w486_card_ge : 2 ≤ Fintype.card R := Fintype.one_lt_card

theorem w486_pow_inj : Function.Injective (fun i : ℕ => Fintype.card R ^ i) := by
  intro i j h
  have hq : 1 < Fintype.card R := Fintype.one_lt_card
  exact pow_right_injective₀ (by omega) (by omega) h

theorem w486_coeff_support {p : Polynomial F} (hp : ntLinearized R F p) {n : ℕ}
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

theorem w486_of_coeff_support {p : Polynomial F}
    (h : ∀ n, p.coeff n ≠ 0 → ∃ i, n = Fintype.card R ^ i) : ntLinearized R F p := by
  refine ⟨p.natDegree + 1, fun i => p.coeff (Fintype.card R ^ (i : ℕ)), ?_⟩
  ext n
  have hcoeff : (ntPolynomial R F (fun i : Fin (p.natDegree + 1) =>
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
          fun he => hji (w486_pow_inj (R := R) he)
        simp [Polynomial.coeff_monomial, hne]
      · simp [hi]
    · have hlt : p.natDegree < Fintype.card R ^ i := by
        have h1 : p.natDegree < 2 ^ (p.natDegree + 1) := by
          have := Nat.lt_two_pow_self (n := p.natDegree + 1)
          omega
        have h2 : 2 ^ (p.natDegree + 1) ≤ Fintype.card R ^ (p.natDegree + 1) :=
          Nat.pow_le_pow_left w486_card_ge _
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
        fun he => hji (w486_pow_inj (R := R) he)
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

theorem w486_zero : ntLinearized R F (0 : Polynomial F) :=
  ⟨0, fun _ => 0, by simp [ntPolynomial]⟩

theorem w486_add {p q : Polynomial F} (hp : ntLinearized R F p)
    (hq : ntLinearized R F q) : ntLinearized R F (p + q) := by
  apply w486_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_add] at hn
  by_cases h1 : p.coeff n = 0
  · exact w486_coeff_support hq (by simpa [h1] using hn)
  · exact w486_coeff_support hp h1

theorem w486_sub {p q : Polynomial F} (hp : ntLinearized R F p)
    (hq : ntLinearized R F q) : ntLinearized R F (p - q) := by
  apply w486_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_sub] at hn
  by_cases h1 : p.coeff n = 0
  · exact w486_coeff_support hq (by simpa [h1] using hn)
  · exact w486_coeff_support hp h1

theorem w486_monomial (n : ℕ) (c : F) :
    ntLinearized R F (Polynomial.monomial (Fintype.card R ^ n) c) := by
  apply w486_of_coeff_support
  intro m hm
  rw [Polynomial.coeff_monomial] at hm
  by_cases he : Fintype.card R ^ n = m
  · exact ⟨n, he.symm⟩
  · simp [he] at hm

theorem w486_C_mul {c : F} {p : Polynomial F} (hp : ntLinearized R F p) :
    ntLinearized R F (Polynomial.C c * p) := by
  apply w486_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_C_mul] at hn
  exact w486_coeff_support hp (fun h0 => hn (by rw [h0, mul_zero]))

theorem w486_natDegree_pow {p : Polynomial F} (hp : ntLinearized R F p) (h0 : p ≠ 0) :
    ∃ t, p.natDegree = Fintype.card R ^ t :=
  w486_coeff_support hp (by
    have := Polynomial.leadingCoeff_ne_zero.mpr h0
    rwa [Polynomial.leadingCoeff] at this)

theorem w486_coeff_zero {p : Polynomial F} (hp : ntLinearized R F p) : p.coeff 0 = 0 := by
  by_contra hc
  rcases w486_coeff_support hp hc with ⟨i, hi⟩
  have hq : 0 < Fintype.card R := Fintype.card_pos
  have : 0 < Fintype.card R ^ i := pow_pos hq i
  omega

theorem w486_of_sum_monomial {k : ℕ} {e : Fin k → ℕ} {d : Fin k → F}
    (he : ∀ j, ∃ i, e j = Fintype.card R ^ i) :
    ntLinearized R F (∑ j, Polynomial.monomial (e j) (d j)) := by
  apply w486_of_coeff_support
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

theorem w486_char_pow [Algebra R F] : ∃ p s : ℕ, Nat.Prime p ∧ CharP F p ∧ Fintype.card R = p ^ s := by
  obtain ⟨s, hp, hcard⟩ := FiniteField.card R (ringChar R)
  refine ⟨ringChar R, (s : ℕ), hp, ?_, hcard⟩
  refine ⟨fun x => ?_⟩
  have hinj : Function.Injective (algebraMap R F) := (algebraMap R F).injective
  have hcast : (x : F) = algebraMap R F (x : R) :=
    (map_natCast (algebraMap R F) x).symm
  rw [hcast, ← map_zero (algebraMap R F)]
  constructor
  · intro h
    exact (CharP.cast_eq_zero_iff R (ringChar R) x).mp (hinj h)
  · intro h
    rw [(CharP.cast_eq_zero_iff R (ringChar R) x).mpr h, map_zero]

theorem w486_pow_linearized [Algebra R F] {b : Polynomial F} (hb : ntLinearized R F b) (n : ℕ) :
    ntLinearized R F (b ^ (Fintype.card R ^ n)) := by
  rcases hb with ⟨k, d, rfl⟩
  obtain ⟨p, s, hp, hchar, hcard⟩ := w486_char_pow (R := R) (F := F)
  haveI : CharP F p := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  have hexp : Fintype.card R ^ n = p ^ (s * n) := by rw [hcard, pow_mul]
  have hsum : (ntPolynomial R F d) ^ (Fintype.card R ^ n)
      = ∑ j : Fin k, Polynomial.monomial (Fintype.card R ^ ((j : ℕ) + n))
          ((d j) ^ (Fintype.card R ^ n)) := by
    rw [hexp]
    simp only [ntPolynomial]
    rw [sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.monomial_pow, ← hexp, ← pow_add]
  rw [hsum]
  exact w486_of_sum_monomial (fun j => ⟨(j : ℕ) + n, rfl⟩)

theorem w486_monomial_comp_linearized [Algebra R F] {b : Polynomial F} (hb : ntLinearized R F b)
    (n : ℕ) (c : F) :
    ntLinearized R F ((Polynomial.monomial (Fintype.card R ^ n) c).comp b) := by
  rw [Polynomial.monomial_comp]
  exact w486_C_mul (w486_pow_linearized hb n)

theorem w486_comp_monomial_linearized {b : Polynomial F} (hb : ntLinearized R F b)
    (n : ℕ) (c : F) :
    ntLinearized R F (b.comp (Polynomial.monomial (Fintype.card R ^ n) c)) := by
  rcases hb with ⟨k, d, rfl⟩
  have hsum : (ntPolynomial R F d).comp (Polynomial.monomial (Fintype.card R ^ n) c)
      = ∑ j : Fin k, Polynomial.monomial (Fintype.card R ^ (n + (j : ℕ)))
          (d j * c ^ (Fintype.card R ^ (j : ℕ))) := by
    simp only [ntPolynomial, Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.monomial_comp, Polynomial.monomial_pow, Polynomial.C_mul_monomial,
      ← pow_add]
  rw [hsum]
  exact w486_of_sum_monomial (fun j => ⟨n + (j : ℕ), rfl⟩)

theorem w486_comp_add_of_linearized [Algebra R F] {b : Polynomial F}
    (hb : ntLinearized R F b) (x y : Polynomial F) :
    b.comp (x + y) = b.comp x + b.comp y := by
  rcases hb with ⟨k, d, rfl⟩
  obtain ⟨p, s, hp, hchar, hcard⟩ := w486_char_pow (R := R) (F := F)
  haveI : CharP F p := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [ntPolynomial, Polynomial.sum_comp, Polynomial.monomial_comp,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hexp : Fintype.card R ^ (j : ℕ) = p ^ (s * (j : ℕ)) := by rw [hcard, pow_mul]
  rw [hexp, add_pow_char_pow, mul_add]

theorem w486_comp_sub_of_linearized [Algebra R F] {b : Polynomial F}
    (hb : ntLinearized R F b) (x y : Polynomial F) :
    b.comp (x - y) = b.comp x - b.comp y := by
  have h := w486_comp_add_of_linearized hb (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem w486_exists_aux [Fintype F] [Algebra R F] (side : Bool) {b : Polynomial F}
    (hb : ntLinearized R F b)
    (hb0 : b ≠ 0) :
    ∀ d : ℕ, ∀ a : Polynomial F, a.natDegree ≤ d → ntLinearized R F a →
      ∃ q r : Polynomial F, ntLinearized R F q ∧ ntLinearized R F r ∧
        a = (if side then b.comp q else q.comp b) + r ∧ r.degree < b.degree := by
  intro d
  induction' d using Nat.strong_induction_on with d ih
  intro a had ha
  classical
  by_cases hdeg : a.degree < b.degree
  · refine ⟨0, a, w486_zero, ha, ?_, hdeg⟩
    have heval0 : b.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]; exact w486_coeff_zero hb
    cases side <;> simp [Polynomial.comp_zero, heval0]
  · have hbdeg : b.degree ≤ a.degree := le_of_not_gt hdeg
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, Polynomial.degree_zero] at hbdeg
      have : b.degree ≠ ⊥ := Polynomial.degree_ne_bot.mpr hb0
      exact this (le_antisymm hbdeg bot_le)
    obtain ⟨N, haN⟩ := w486_natDegree_pow ha ha0
    obtain ⟨m, hbM⟩ := w486_natDegree_pow hb hb0
    have hnm : m ≤ N := by
      have hle : b.natDegree ≤ a.natDegree := by
        rw [Polynomial.degree_eq_natDegree hb0, Polynomial.degree_eq_natDegree ha0] at hbdeg
        exact_mod_cast hbdeg
      rw [haN, hbM] at hle
      exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hle
    set n := N - m with hn
    have hN : N = n + m := by omega
    -- choose leading coefficient c
    obtain ⟨c, hc0, hclead⟩ : ∃ c : F, c ≠ 0 ∧
        (if side then b.leadingCoeff * c ^ (Fintype.card R ^ m)
          else c * b.leadingCoeff ^ (Fintype.card R ^ n)) = a.leadingCoeff := by
      cases side
      · refine ⟨a.leadingCoeff / b.leadingCoeff ^ (Fintype.card R ^ n), ?_, ?_⟩
        · exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha0)
            (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hb0))
        · simp only [Bool.false_eq_true, if_false]
          exact div_mul_cancel₀ _ (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hb0))
      · have hsurj : Function.Surjective
            (fun x : F => x ^ (Fintype.card R ^ m)) := by
          have hinj : Function.Injective
              (⇑((FiniteField.frobeniusAlgHom R F) ^ m)) :=
            ((FiniteField.frobeniusAlgHom R F) ^ m).toRingHom.injective
          have h := Finite.injective_iff_surjective.mp hinj
          intro y
          obtain ⟨x, hx⟩ := h y
          refine ⟨x, ?_⟩
          have happly : ((FiniteField.frobeniusAlgHom R F) ^ m) x
              = x ^ (Fintype.card R ^ m) := by
            simp_rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
          rw [happly] at hx
          exact hx
        obtain ⟨c, hc⟩ := hsurj (a.leadingCoeff / b.leadingCoeff)
        dsimp only at hc
        refine ⟨c, ?_, ?_⟩
        · intro hc0
          rw [hc0] at hc
          simp only [zero_pow (show Fintype.card R ^ m ≠ 0 from
            (pow_pos Fintype.card_pos m).ne')] at hc
          exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha0)
            (Polynomial.leadingCoeff_ne_zero.mpr hb0) hc.symm
        · simp only [if_true]
          rw [hc]
          exact mul_div_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hb0)
    set T : Polynomial F := Polynomial.monomial (Fintype.card R ^ n) c with hT
    obtain ⟨term, hterm⟩ : ∃ term : Polynomial F,
        term = if side then b.comp T else T.comp b := ⟨_, rfl⟩
    have hTdeg : T.natDegree = Fintype.card R ^ n := by
      rw [hT, Polynomial.natDegree_monomial, if_neg hc0]
    have hTlead : T.leadingCoeff = c := by
      rw [hT, Polynomial.leadingCoeff_monomial]
    have hterm_lin : ntLinearized R F term := by
      rw [hterm]
      cases side
      · simp only [Bool.false_eq_true, if_false]
        exact w486_monomial_comp_linearized hb n c
      · simp only [if_true]
        exact w486_comp_monomial_linearized hb n c
    have hterm_deg : term.natDegree = a.natDegree := by
      rw [hterm, haN, hN, pow_add]
      cases side
      · simp only [Bool.false_eq_true, if_false]
        rw [Polynomial.natDegree_comp, hTdeg, hbM]
      · simp only [if_true]
        rw [Polynomial.natDegree_comp, hTdeg, hbM]
        exact mul_comm _ _
    have hterm_lead : term.leadingCoeff = a.leadingCoeff := by
      rw [hterm]
      cases side
      · simp only [Bool.false_eq_true, if_false] at hclead ⊢
        rw [Polynomial.leadingCoeff_comp (by rw [hbM]; exact (pow_pos Fintype.card_pos m).ne'),
          hTdeg, hTlead]
        exact hclead
      · simp only [if_true] at hclead ⊢
        rw [Polynomial.leadingCoeff_comp (by rw [hTdeg]; exact (pow_pos Fintype.card_pos n).ne'),
          hbM, hTlead]
        exact hclead
    have hterm0 : term ≠ 0 := by
      intro h0
      rw [h0] at hterm_lead
      simp at hterm_lead
      exact Polynomial.leadingCoeff_ne_zero.mpr ha0 hterm_lead.symm
    obtain ⟨a', ha'⟩ : ∃ a' : Polynomial F, a' = a - term := ⟨_, rfl⟩
    have ha'_lin : ntLinearized R F a' := ha' ▸ w486_sub ha hterm_lin
    have hdeg' : a'.degree < a.degree := by
      rw [ha']
      apply Polynomial.degree_sub_lt _ ha0 hterm_lead.symm
      rw [Polynomial.degree_eq_natDegree ha0, Polynomial.degree_eq_natDegree hterm0,
        hterm_deg]
    have hnat' : a'.natDegree < a.natDegree := by
      by_cases h0 : a' = 0
      · rw [h0, Polynomial.natDegree_zero, haN]
        exact pow_pos Fintype.card_pos N
      · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree ha0] at hdeg'
        exact_mod_cast hdeg'
    obtain ⟨q', r', hq', hr', heq', hrd⟩ :=
      ih a'.natDegree (lt_of_lt_of_le hnat' had) a' le_rfl ha'_lin
    refine ⟨T + q', r', w486_add (w486_monomial n c) hq', hr', ?_, hrd⟩
    have haeq : a = term + a' := by rw [ha']; simp
    rw [haeq, heq']
    cases side
    · simp only [Bool.false_eq_true, if_false] at hterm ⊢
      rw [Polynomial.add_comp, ← hterm]
      abel
    · simp only [if_true] at hterm ⊢
      rw [w486_comp_add_of_linearized hb T q', ← hterm]
      abel

theorem w486_unique [Algebra R F] (side : Bool) {a b q1 r1 q2 r2 : Polynomial F}
    (hb : ntLinearized R F b) (hb0 : b ≠ 0)
    (hq1 : ntLinearized R F q1) (hq2 : ntLinearized R F q2)
    (h1 : a = (if side then b.comp q1 else q1.comp b) + r1)
    (h2 : a = (if side then b.comp q2 else q2.comp b) + r2)
    (hd1 : r1.degree < b.degree) (hd2 : r2.degree < b.degree) :
    q1 = q2 ∧ r1 = r2 := by
  have hqeq : q1 = q2 := by
    by_contra hne
    have hd_lin : ntLinearized R F (q1 - q2) := w486_sub hq1 hq2
    have hd0 : q1 - q2 ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨t, ht⟩ := w486_natDegree_pow hd_lin hd0
    obtain ⟨m, hm⟩ := w486_natDegree_pow hb hb0
    obtain ⟨compd, hcompd⟩ : ∃ compd : Polynomial F,
        compd = if side then b.comp (q1 - q2) else (q1 - q2).comp b := ⟨_, rfl⟩
    have hcomp_eq : compd = r2 - r1 := by
      cases side
      · simp only [Bool.false_eq_true, if_false] at h1 h2 hcompd
        rw [hcompd, Polynomial.sub_comp]
        have e1 : q1.comp b = a - r1 := eq_sub_of_add_eq h1.symm
        have e2 : q2.comp b = a - r2 := eq_sub_of_add_eq h2.symm
        rw [e1, e2]; abel
      · simp only [if_true] at h1 h2 hcompd
        rw [hcompd, w486_comp_sub_of_linearized hb q1 q2]
        have e1 : b.comp q1 = a - r1 := eq_sub_of_add_eq h1.symm
        have e2 : b.comp q2 = a - r2 := eq_sub_of_add_eq h2.symm
        rw [e1, e2]; abel
    have hnat_ge : b.natDegree ≤ compd.natDegree := by
      rw [hcompd, hm]
      cases side
      · simp only [Bool.false_eq_true, if_false]
        rw [Polynomial.natDegree_comp, ht, hm]
        calc Fintype.card R ^ m = 1 * Fintype.card R ^ m := (one_mul _).symm
          _ ≤ Fintype.card R ^ t * Fintype.card R ^ m :=
            Nat.mul_le_mul (Nat.one_le_pow t _ (by
              have := w486_card_ge (R := R); omega)) le_rfl
      · simp only [if_true]
        rw [Polynomial.natDegree_comp, ht, hm]
        calc Fintype.card R ^ m = Fintype.card R ^ m * 1 := (mul_one _).symm
          _ ≤ Fintype.card R ^ m * Fintype.card R ^ t :=
            Nat.mul_le_mul le_rfl (Nat.one_le_pow t _ (by
              have := w486_card_ge (R := R); omega))
    have hcomp0 : compd ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero, hm] at hnat_ge
      have : 0 < Fintype.card R ^ m := pow_pos (by
        have := w486_card_ge (R := R); omega) m
      omega
    have hdeg_lt : compd.degree < b.degree := by
      rw [hcomp_eq]
      exact (Polynomial.degree_sub_le r2 r1).trans_lt (max_lt hd2 hd1)
    rw [Polynomial.degree_eq_natDegree hcomp0, Polynomial.degree_eq_natDegree hb0] at hdeg_lt
    have : compd.natDegree < b.natDegree := by exact_mod_cast hdeg_lt
    omega
  refine ⟨hqeq, ?_⟩
  rw [hqeq] at h1
  exact add_left_cancel (h1.symm.trans h2)

theorem w486_claim26 : claim_26 := by
  intro R F _ _ _ _ _ a b ha hb hb0
  constructor
  · obtain ⟨q, r, hq, hr, heq, hd⟩ :=
      w486_exists_aux (R := R) (F := F) false hb hb0 a.natDegree a le_rfl ha
    refine ⟨⟨q, r⟩, ⟨hq, hr, by simpa using heq, hd⟩, ?_⟩
    rintro ⟨q2, r2⟩ ⟨hq2, hr2, heq2, hd2⟩
    obtain ⟨e1, e2⟩ := w486_unique (R := R) (F := F) false hb hb0 hq hq2
      (by simpa using heq) (by simpa using heq2) hd hd2
    exact Prod.ext e1.symm e2.symm
  · obtain ⟨q, r, hq, hr, heq, hd⟩ :=
      w486_exists_aux (R := R) (F := F) true hb hb0 a.natDegree a le_rfl ha
    refine ⟨⟨q, r⟩, ⟨hq, hr, by simpa using heq, hd⟩, ?_⟩
    rintro ⟨q2, r2⟩ ⟨hq2, hr2, heq2, hd2⟩
    obtain ⟨e1, e2⟩ := w486_unique (R := R) (F := F) true hb hb0 hq hq2
      (by simpa using heq) (by simpa using heq2) hd hd2
    exact Prod.ext e1.symm e2.symm

theorem prove_claim_26 : claim_26 := w486_claim26

end Sub.S9219

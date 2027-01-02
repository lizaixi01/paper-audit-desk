import Mathlib
import Audit.A3801

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11520

open Audit.A3801
open scoped BigOperators

-- 隐含条件：两侧除法都要求除式 b 非零，线性化多项式在零处的取值为零。
-- 退化情形：若 a 的次数小于 b 的次数，包括 a 为零时，两侧均可取商为零、余式为 a。
variable {R F : Type} [Field R] [Fintype R] [Field F]

theorem s9219_w486_card_ge : 2 ≤ Fintype.card R := Fintype.one_lt_card

theorem s9219_w486_pow_inj : Function.Injective (fun i : ℕ => Fintype.card R ^ i) := by
  intro i j h
  have hq : 1 < Fintype.card R := Fintype.one_lt_card
  exact pow_right_injective₀ (by omega) (by omega) h

theorem s9219_w486_coeff_support {p : Polynomial F} (hp : ntLinearized R F p) {n : ℕ}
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

theorem s9219_w486_of_coeff_support {p : Polynomial F}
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
          fun he => hji (s9219_w486_pow_inj (R := R) he)
        simp [Polynomial.coeff_monomial, hne]
      · simp [hi]
    · have hlt : p.natDegree < Fintype.card R ^ i := by
        have h1 : p.natDegree < 2 ^ (p.natDegree + 1) := by
          have := Nat.lt_two_pow_self (n := p.natDegree + 1)
          omega
        have h2 : 2 ^ (p.natDegree + 1) ≤ Fintype.card R ^ (p.natDegree + 1) :=
          Nat.pow_le_pow_left s9219_w486_card_ge _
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
        fun he => hji (s9219_w486_pow_inj (R := R) he)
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

theorem s9219_w486_zero : ntLinearized R F (0 : Polynomial F) :=
  ⟨0, fun _ => 0, by simp [ntPolynomial]⟩

theorem s9219_w486_add {p q : Polynomial F} (hp : ntLinearized R F p)
    (hq : ntLinearized R F q) : ntLinearized R F (p + q) := by
  apply s9219_w486_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_add] at hn
  by_cases h1 : p.coeff n = 0
  · exact s9219_w486_coeff_support hq (by simpa [h1] using hn)
  · exact s9219_w486_coeff_support hp h1

theorem s9219_w486_sub {p q : Polynomial F} (hp : ntLinearized R F p)
    (hq : ntLinearized R F q) : ntLinearized R F (p - q) := by
  apply s9219_w486_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_sub] at hn
  by_cases h1 : p.coeff n = 0
  · exact s9219_w486_coeff_support hq (by simpa [h1] using hn)
  · exact s9219_w486_coeff_support hp h1

theorem s9219_w486_monomial (n : ℕ) (c : F) :
    ntLinearized R F (Polynomial.monomial (Fintype.card R ^ n) c) := by
  apply s9219_w486_of_coeff_support
  intro m hm
  rw [Polynomial.coeff_monomial] at hm
  by_cases he : Fintype.card R ^ n = m
  · exact ⟨n, he.symm⟩
  · simp [he] at hm

theorem s9219_w486_C_mul {c : F} {p : Polynomial F} (hp : ntLinearized R F p) :
    ntLinearized R F (Polynomial.C c * p) := by
  apply s9219_w486_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_C_mul] at hn
  exact s9219_w486_coeff_support hp (fun h0 => hn (by rw [h0, mul_zero]))

theorem s9219_w486_natDegree_pow {p : Polynomial F} (hp : ntLinearized R F p) (h0 : p ≠ 0) :
    ∃ t, p.natDegree = Fintype.card R ^ t :=
  s9219_w486_coeff_support hp (by
    have := Polynomial.leadingCoeff_ne_zero.mpr h0
    rwa [Polynomial.leadingCoeff] at this)

theorem s9219_w486_coeff_zero {p : Polynomial F} (hp : ntLinearized R F p) : p.coeff 0 = 0 := by
  by_contra hc
  rcases s9219_w486_coeff_support hp hc with ⟨i, hi⟩
  have hq : 0 < Fintype.card R := Fintype.card_pos
  have : 0 < Fintype.card R ^ i := pow_pos hq i
  omega

theorem s9219_w486_of_sum_monomial {k : ℕ} {e : Fin k → ℕ} {d : Fin k → F}
    (he : ∀ j, ∃ i, e j = Fintype.card R ^ i) :
    ntLinearized R F (∑ j, Polynomial.monomial (e j) (d j)) := by
  apply s9219_w486_of_coeff_support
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

theorem s9219_w486_char_pow [Algebra R F] : ∃ p s : ℕ, Nat.Prime p ∧ CharP F p ∧ Fintype.card R = p ^ s := by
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

theorem s9219_w486_pow_linearized [Algebra R F] {b : Polynomial F} (hb : ntLinearized R F b) (n : ℕ) :
    ntLinearized R F (b ^ (Fintype.card R ^ n)) := by
  rcases hb with ⟨k, d, rfl⟩
  obtain ⟨p, s, hp, hchar, hcard⟩ := s9219_w486_char_pow (R := R) (F := F)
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
  exact s9219_w486_of_sum_monomial (fun j => ⟨(j : ℕ) + n, rfl⟩)

theorem s9219_w486_monomial_comp_linearized [Algebra R F] {b : Polynomial F} (hb : ntLinearized R F b)
    (n : ℕ) (c : F) :
    ntLinearized R F ((Polynomial.monomial (Fintype.card R ^ n) c).comp b) := by
  rw [Polynomial.monomial_comp]
  exact s9219_w486_C_mul (s9219_w486_pow_linearized hb n)

theorem s9219_w486_comp_monomial_linearized {b : Polynomial F} (hb : ntLinearized R F b)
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
  exact s9219_w486_of_sum_monomial (fun j => ⟨n + (j : ℕ), rfl⟩)

theorem s9219_w486_comp_add_of_linearized [Algebra R F] {b : Polynomial F}
    (hb : ntLinearized R F b) (x y : Polynomial F) :
    b.comp (x + y) = b.comp x + b.comp y := by
  rcases hb with ⟨k, d, rfl⟩
  obtain ⟨p, s, hp, hchar, hcard⟩ := s9219_w486_char_pow (R := R) (F := F)
  haveI : CharP F p := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [ntPolynomial, Polynomial.sum_comp, Polynomial.monomial_comp,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hexp : Fintype.card R ^ (j : ℕ) = p ^ (s * (j : ℕ)) := by rw [hcard, pow_mul]
  rw [hexp, add_pow_char_pow, mul_add]

theorem s9219_w486_comp_sub_of_linearized [Algebra R F] {b : Polynomial F}
    (hb : ntLinearized R F b) (x y : Polynomial F) :
    b.comp (x - y) = b.comp x - b.comp y := by
  have h := s9219_w486_comp_add_of_linearized hb (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem s9219_w486_exists_aux [Fintype F] [Algebra R F] (side : Bool) {b : Polynomial F}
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
  · refine ⟨0, a, s9219_w486_zero, ha, ?_, hdeg⟩
    have heval0 : b.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]; exact s9219_w486_coeff_zero hb
    cases side <;> simp [Polynomial.comp_zero, heval0]
  · have hbdeg : b.degree ≤ a.degree := le_of_not_gt hdeg
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, Polynomial.degree_zero] at hbdeg
      have : b.degree ≠ ⊥ := Polynomial.degree_ne_bot.mpr hb0
      exact this (le_antisymm hbdeg bot_le)
    obtain ⟨N, haN⟩ := s9219_w486_natDegree_pow ha ha0
    obtain ⟨m, hbM⟩ := s9219_w486_natDegree_pow hb hb0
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
        exact s9219_w486_monomial_comp_linearized hb n c
      · simp only [if_true]
        exact s9219_w486_comp_monomial_linearized hb n c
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
    have ha'_lin : ntLinearized R F a' := ha' ▸ s9219_w486_sub ha hterm_lin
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
    refine ⟨T + q', r', s9219_w486_add (s9219_w486_monomial n c) hq', hr', ?_, hrd⟩
    have haeq : a = term + a' := by rw [ha']; simp
    rw [haeq, heq']
    cases side
    · simp only [Bool.false_eq_true, if_false] at hterm ⊢
      rw [Polynomial.add_comp, ← hterm]
      abel
    · simp only [if_true] at hterm ⊢
      rw [s9219_w486_comp_add_of_linearized hb T q', ← hterm]
      abel

theorem s9219_w486_unique [Algebra R F] (side : Bool) {a b q1 r1 q2 r2 : Polynomial F}
    (hb : ntLinearized R F b) (hb0 : b ≠ 0)
    (hq1 : ntLinearized R F q1) (hq2 : ntLinearized R F q2)
    (h1 : a = (if side then b.comp q1 else q1.comp b) + r1)
    (h2 : a = (if side then b.comp q2 else q2.comp b) + r2)
    (hd1 : r1.degree < b.degree) (hd2 : r2.degree < b.degree) :
    q1 = q2 ∧ r1 = r2 := by
  have hqeq : q1 = q2 := by
    by_contra hne
    have hd_lin : ntLinearized R F (q1 - q2) := s9219_w486_sub hq1 hq2
    have hd0 : q1 - q2 ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨t, ht⟩ := s9219_w486_natDegree_pow hd_lin hd0
    obtain ⟨m, hm⟩ := s9219_w486_natDegree_pow hb hb0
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
        rw [hcompd, s9219_w486_comp_sub_of_linearized hb q1 q2]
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
              have := s9219_w486_card_ge (R := R); omega)) le_rfl
      · simp only [if_true]
        rw [Polynomial.natDegree_comp, ht, hm]
        calc Fintype.card R ^ m = Fintype.card R ^ m * 1 := (mul_one _).symm
          _ ≤ Fintype.card R ^ m * Fintype.card R ^ t :=
            Nat.mul_le_mul le_rfl (Nat.one_le_pow t _ (by
              have := s9219_w486_card_ge (R := R); omega))
    have hcomp0 : compd ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero, hm] at hnat_ge
      have : 0 < Fintype.card R ^ m := pow_pos (by
        have := s9219_w486_card_ge (R := R); omega) m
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

theorem s9219_w486_claim26 : claim_26 := by
  intro R F _ _ _ _ _ a b ha hb hb0
  constructor
  · obtain ⟨q, r, hq, hr, heq, hd⟩ :=
      s9219_w486_exists_aux (R := R) (F := F) false hb hb0 a.natDegree a le_rfl ha
    refine ⟨⟨q, r⟩, ⟨hq, hr, by simpa using heq, hd⟩, ?_⟩
    rintro ⟨q2, r2⟩ ⟨hq2, hr2, heq2, hd2⟩
    obtain ⟨e1, e2⟩ := s9219_w486_unique (R := R) (F := F) false hb hb0 hq hq2
      (by simpa using heq) (by simpa using heq2) hd hd2
    exact Prod.ext e1.symm e2.symm
  · obtain ⟨q, r, hq, hr, heq, hd⟩ :=
      s9219_w486_exists_aux (R := R) (F := F) true hb hb0 a.natDegree a le_rfl ha
    refine ⟨⟨q, r⟩, ⟨hq, hr, by simpa using heq, hd⟩, ?_⟩
    rintro ⟨q2, r2⟩ ⟨hq2, hr2, heq2, hd2⟩
    obtain ⟨e1, e2⟩ := s9219_w486_unique (R := R) (F := F) true hb hb0 hq hq2
      (by simpa using heq) (by simpa using heq2) hd hd2
    exact Prod.ext e1.symm e2.symm

theorem prove_claim_26 : Audit.A3801.claim_26 := s9219_w486_claim26

-- 隐含条件：基域有限，子空间有限维，因此子空间的元素可作有限乘积，无需扩域有限。
-- 退化情形：零维子空间仅含零向量，乘积等于 X，仍首一且线性化。
variable {K : Type} [Field K]

theorem s9228_w490_card_ge : 2 ≤ Fintype.card R := Fintype.one_lt_card

theorem s9228_w490_pow_inj : Function.Injective (fun i : ℕ => Fintype.card R ^ i) := by
  intro i j h
  have hq : 1 < Fintype.card R := Fintype.one_lt_card
  exact pow_right_injective₀ (by omega) (by omega) h

theorem s9228_w490_coeff_support {p : Polynomial K} (hp : ntLinearized R K p) {n : ℕ}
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

theorem s9228_w490_of_coeff_support {p : Polynomial K}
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
          fun he => hji (s9228_w490_pow_inj (R := R) he)
        simp [Polynomial.coeff_monomial, hne]
      · simp [hi]
    · have hlt : p.natDegree < Fintype.card R ^ i := by
        have h1 : p.natDegree < 2 ^ (p.natDegree + 1) := by
          have := Nat.lt_two_pow_self (n := p.natDegree + 1)
          omega
        have h2 : 2 ^ (p.natDegree + 1) ≤ Fintype.card R ^ (p.natDegree + 1) :=
          Nat.pow_le_pow_left s9228_w490_card_ge _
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
        fun he => hji (s9228_w490_pow_inj (R := R) he)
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

theorem s9228_w490_zero : ntLinearized R K (0 : Polynomial K) :=
  ⟨0, fun _ => 0, by simp [ntPolynomial]⟩

theorem s9228_w490_add {p q : Polynomial K} (hp : ntLinearized R K p)
    (hq : ntLinearized R K q) : ntLinearized R K (p + q) := by
  apply s9228_w490_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_add] at hn
  by_cases h1 : p.coeff n = 0
  · exact s9228_w490_coeff_support hq (by simpa [h1] using hn)
  · exact s9228_w490_coeff_support hp h1

theorem s9228_w490_sub {p q : Polynomial K} (hp : ntLinearized R K p)
    (hq : ntLinearized R K q) : ntLinearized R K (p - q) := by
  apply s9228_w490_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_sub] at hn
  by_cases h1 : p.coeff n = 0
  · exact s9228_w490_coeff_support hq (by simpa [h1] using hn)
  · exact s9228_w490_coeff_support hp h1

theorem s9228_w490_monomial (n : ℕ) (c : K) :
    ntLinearized R K (Polynomial.monomial (Fintype.card R ^ n) c) := by
  apply s9228_w490_of_coeff_support
  intro m hm
  rw [Polynomial.coeff_monomial] at hm
  by_cases he : Fintype.card R ^ n = m
  · exact ⟨n, he.symm⟩
  · simp [he] at hm

theorem s9228_w490_C_mul {c : K} {p : Polynomial K} (hp : ntLinearized R K p) :
    ntLinearized R K (Polynomial.C c * p) := by
  apply s9228_w490_of_coeff_support
  intro n hn
  rw [Polynomial.coeff_C_mul] at hn
  exact s9228_w490_coeff_support hp (fun h0 => hn (by rw [h0, mul_zero]))

theorem s9228_w490_natDegree_pow {p : Polynomial K} (hp : ntLinearized R K p) (h0 : p ≠ 0) :
    ∃ t, p.natDegree = Fintype.card R ^ t :=
  s9228_w490_coeff_support hp (by
    have := Polynomial.leadingCoeff_ne_zero.mpr h0
    rwa [Polynomial.leadingCoeff] at this)

theorem s9228_w490_coeff_zero {p : Polynomial K} (hp : ntLinearized R K p) : p.coeff 0 = 0 := by
  by_contra hc
  rcases s9228_w490_coeff_support hp hc with ⟨i, hi⟩
  have hq : 0 < Fintype.card R := Fintype.card_pos
  have : 0 < Fintype.card R ^ i := pow_pos hq i
  omega

theorem s9228_w490_of_sum_monomial {k : ℕ} {e : Fin k → ℕ} {d : Fin k → K}
    (he : ∀ j, ∃ i, e j = Fintype.card R ^ i) :
    ntLinearized R K (∑ j, Polynomial.monomial (e j) (d j)) := by
  apply s9228_w490_of_coeff_support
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

theorem s9228_w490_char_pow [Algebra R K] : ∃ p s : ℕ, Nat.Prime p ∧ CharP K p ∧ Fintype.card R = p ^ s := by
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

theorem s9228_w490_pow_linearized [Algebra R K] {b : Polynomial K} (hb : ntLinearized R K b) (n : ℕ) :
    ntLinearized R K (b ^ (Fintype.card R ^ n)) := by
  rcases hb with ⟨k, d, rfl⟩
  obtain ⟨p, s, hp, hchar, hcard⟩ := s9228_w490_char_pow (R := R) (K := K)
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
  exact s9228_w490_of_sum_monomial (fun j => ⟨(j : ℕ) + n, rfl⟩)

theorem s9228_w490_monomial_comp_linearized [Algebra R K] {b : Polynomial K} (hb : ntLinearized R K b)
    (n : ℕ) (c : K) :
    ntLinearized R K ((Polynomial.monomial (Fintype.card R ^ n) c).comp b) := by
  rw [Polynomial.monomial_comp]
  exact s9228_w490_C_mul (s9228_w490_pow_linearized hb n)

theorem s9228_w490_comp_monomial_linearized {b : Polynomial K} (hb : ntLinearized R K b)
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
  exact s9228_w490_of_sum_monomial (fun j => ⟨n + (j : ℕ), rfl⟩)

theorem s9228_w490_comp_add_of_linearized [Algebra R K] {b : Polynomial K}
    (hb : ntLinearized R K b) (x y : Polynomial K) :
    b.comp (x + y) = b.comp x + b.comp y := by
  rcases hb with ⟨k, d, rfl⟩
  obtain ⟨p, s, hp, hchar, hcard⟩ := s9228_w490_char_pow (R := R) (K := K)
  haveI : CharP K p := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [ntPolynomial, Polynomial.sum_comp, Polynomial.monomial_comp,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hexp : Fintype.card R ^ (j : ℕ) = p ^ (s * (j : ℕ)) := by rw [hcard, pow_mul]
  rw [hexp, add_pow_char_pow, mul_add]

theorem s9228_w490_comp_sub_of_linearized [Algebra R K] {b : Polynomial K}
    (hb : ntLinearized R K b) (x y : Polynomial K) :
    b.comp (x - y) = b.comp x - b.comp y := by
  have h := s9228_w490_comp_add_of_linearized hb (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem s9228_w490_monic_prod_X_sub_C {ι : Type} (s : Finset ι) (f : ι → K) :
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

theorem s9228_w490_prod_comp {ι : Type} (s : Finset ι) (f : ι → Polynomial K)
    (g : Polynomial K) :
    (∏ i ∈ s, f i).comp g = ∏ i ∈ s, (f i).comp g := by
  classical
  induction s using Finset.induction with
  | empty => simp [Polynomial.one_comp]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_comp, ih]

theorem s9228_w490_pow_card_iter (c : R) (j : ℕ) :
    c ^ (Fintype.card R ^ j) = c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, FiniteField.pow_card, ih]

theorem s9228_w490_algebraMap_pow_card_iter [Algebra R K] (c : R) (j : ℕ) :
    (algebraMap R K c) ^ (Fintype.card R ^ j) = algebraMap R K c := by
  rw [← map_pow, s9228_w490_pow_card_iter]

theorem s9228_w490_eval_algebraMap_mul [Algebra R K] {p : Polynomial K}
    (hp : ntLinearized R K p) (c : R) (x : K) :
    p.eval (algebraMap R K c * x) = algebraMap R K c * p.eval x := by
  rcases hp with ⟨k, coeff, rfl⟩
  rw [ntPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_monomial, Polynomial.eval_monomial, mul_pow,
    s9228_w490_algebraMap_pow_card_iter]
  ring

theorem s9228_w490_prod_algebraMap [Algebra R K] :
    ∏ c : R, (Polynomial.X - Polynomial.C (algebraMap R K c)) =
      Polynomial.X ^ Fintype.card R - Polynomial.X := by
  classical
  have hq2 : 2 ≤ Fintype.card R := Fintype.one_lt_card
  obtain ⟨hSmonic, hSdeg⟩ := s9228_w490_monic_prod_X_sub_C (Finset.univ)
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
        simpa using s9228_w490_algebraMap_pow_card_iter (R := R) (K := K) c 1,
      sub_self, sub_zero]
  have hcard : Fintype.card R ≤ D.natDegree := by
    have h1 := Finset.card_le_card hroots
    rw [Finset.card_image_of_injective _ (algebraMap R K).injective,
      Finset.card_univ] at h1
    exact h1.trans ((Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots' D))
  omega

theorem s9228_w490_prod_shift [Algebra R K] (Y : Polynomial K) {d : K} (hd : d ≠ 0) :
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
          (s9228_w490_prod_comp (Finset.univ)
            (fun c : R => Polynomial.X - Polynomial.C (algebraMap R K c))
            (Polynomial.C d⁻¹ * Y)).symm
      _ = Polynomial.comp (Polynomial.X ^ Fintype.card R - Polynomial.X)
            (Polynomial.C d⁻¹ * Y) := by rw [s9228_w490_prod_algebraMap]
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

theorem s9228_w490_exists_submodule [Algebra R K] (V : Submodule R K)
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

theorem s9228_w490_subspace_poly [Algebra R K] :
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
    have h := s9228_w490_monomial (R := R) (K := K) 0 (1 : K)
    simpa [Polynomial.monomial_one_one_eq_X] using h
  | succ d ih =>
    intro V _ _ hV
    classical
    obtain ⟨W, hWV, hWdim⟩ := s9228_w490_exists_submodule V d (by rw [hV]; omega)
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
            rw [hPW, s9228_w490_prod_comp]
            apply Finset.prod_congr rfl
            intro w _
            rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
        _ = ∏ c : R, (PW - Polynomial.C (algebraMap R K c * PW.eval v)) := by
            apply Finset.prod_congr rfl
            intro c _
            rw [s9228_w490_comp_sub_of_linearized hWlin, Polynomial.comp_X,
              Polynomial.comp_C, s9228_w490_eval_algebraMap_mul hWlin]
    refine ⟨(s9228_w490_monic_prod_X_sub_C (Finset.univ) (fun x : V => x.val)).1, ?_⟩
    rw [hprod, s9228_w490_prod_shift PW hd]
    refine s9228_w490_sub ?_ (s9228_w490_C_mul hWlin)
    have h := s9228_w490_pow_linearized (R := R) (K := K) hWlin 1
    rwa [pow_one] at h


theorem s9228_w490_claim38 : claim_38 := by
  intro R K _ _ _ _ V _
  haveI : Finite V := Nat.finite_of_card_ne_zero (by
    rw [Module.natCard_eq_pow_finrank (K := R), Nat.card_eq_fintype_card]
    exact pow_ne_zero _ Fintype.card_pos.ne')
  letI : Fintype V := Fintype.ofFinite V
  exact s9228_w490_subspace_poly (R := R) (K := K) (Module.finrank R V) V rfl

theorem prove_claim_38 : Audit.A3801.claim_38 := s9228_w490_claim38

end Sub.S11520

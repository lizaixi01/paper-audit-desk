import Mathlib
import Audit.A2992

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9156

open Audit.A2992

open scoped BigOperators Classical

open Polynomial

def w476_word {F : Type} [Field F] {n : ℕ} (p : Polynomial F) : Fin n → F :=
  fun i => p.coeff i.val

lemma w476_coeff_polyWord {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (a : ℕ) :
    (polyWord x).coeff a = if h : a < n then x ⟨a, h⟩ else 0 := by
  unfold polyWord
  rw [finsetSum_coeff]
  by_cases ha : a < n
  · rw [dite_eq_left ha]
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro i _ hi
      have : a ≠ i.val := fun h => hi (Fin.ext h.symm)
      simp [coeff_C_mul, coeff_X_pow, this]
    · simp
  · rw [dite_eq_right ha]
    apply Finset.sum_eq_zero
    intro i _
    have : a ≠ i.val := fun h => ha (h ▸ i.isLt)
    simp [coeff_C_mul, coeff_X_pow, this]

lemma w476_polyWord_word {F : Type} [Field F] {n : ℕ} {p : Polynomial F}
    (hp : p.natDegree < n) : polyWord (w476_word (n := n) p) = p := by
  ext a
  rw [w476_coeff_polyWord]
  by_cases ha : a < n
  · rw [dite_eq_left ha]; rfl
  · rw [dite_eq_right ha]
    exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp (le_of_not_gt ha))).symm

lemma w476_word_polyWord {F : Type} [Field F] {n : ℕ} (x : Fin n → F) :
    w476_word (polyWord x) = x := by
  funext i
  show (polyWord x).coeff i.val = x i
  rw [w476_coeff_polyWord, dite_eq_left i.isLt]

lemma w476_natDegree_polyWord {F : Type} [Field F] {n : ℕ} (hn : 0 < n)
    (x : Fin n → F) : (polyWord x).natDegree < n := by
  have h : (polyWord x).natDegree ≤ n - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [w476_coeff_polyWord, dite_eq_right (by omega)]
  omega

lemma w476_polyWord_eq_zero_iff {F : Type} [Field F] {n : ℕ} {x : Fin n → F} :
    polyWord x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have := congrArg (w476_word (n := n)) h
    rw [w476_word_polyWord] at this
    exact this.trans (by funext i; simp [w476_word])
  · intro h; subst h; simp [polyWord]

lemma w476_polyWord_add {F : Type} [Field F] {n : ℕ} (x y : Fin n → F) :
    polyWord (x + y) = polyWord x + polyWord y := by
  unfold polyWord
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.add_apply, map_add, add_mul]

lemma w476_polyWord_smul {F : Type} [Field F] {n : ℕ} (a : F) (x : Fin n → F) :
    polyWord (a • x) = Polynomial.C a * polyWord x := by
  unfold polyWord
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

lemma w476_revAt_le {n a : ℕ} (h : a ≤ n) : Polynomial.revAt n a = n - a := by
  show (if a ≤ n then n - a else a) = n - a
  rw [ite_eq_left h]

lemma w476_inner {F : Type} [Field F] {n : ℕ} (hn : 0 < n) (x y : Fin n → F) :
    (∑ j, x j * y j) =
      ((polyWord x) * Polynomial.reflect (n - 1) (polyWord y)).coeff (n - 1) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (polyWord x).coeff a * (Polynomial.reflect (n - 1) (polyWord y)).coeff b) (n - 1)]
  have h1 : (n - 1).succ = n := by omega
  rw [h1, ← Fin.sum_univ_eq_sum_range
    (fun j => (polyWord x).coeff j * (Polynomial.reflect (n - 1) (polyWord y)).coeff (n - 1 - j)) n]
  apply Finset.sum_congr rfl
  intro j _
  rw [w476_coeff_polyWord, dite_eq_left j.isLt, coeff_reflect,
    w476_revAt_le (by omega : n - 1 - j.val ≤ n - 1)]
  have e : n - 1 - (n - 1 - j.val) = j.val := by omega
  rw [e, w476_coeff_polyWord, dite_eq_left j.isLt]

def w476_genSub {F : Type} [Field F] {n : ℕ} (p : Polynomial F) : Code F n where
  carrier := {x | p ∣ polyWord x}
  zero_mem' := by simp [polyWord]
  add_mem' := by
    intro x y hx hy
    show p ∣ polyWord (x + y)
    rw [w476_polyWord_add]
    exact dvd_add hx hy
  smul_mem' := by
    intro a x hx
    show p ∣ polyWord (a • x)
    rw [w476_polyWord_smul]
    exact dvd_mul_of_dvd_right hx _

lemma w476_mem_genSub {F : Type} [Field F] {n : ℕ} {p : Polynomial F} {x : Fin n → F} :
    x ∈ w476_genSub p ↔ p ∣ polyWord x := Iff.rfl

lemma w476_finrank_genSub {F : Type} [Field F] {n : ℕ} (hn : 0 < n)
    {p : Polynomial F} (hp : p ≠ 0) (hdeg : p.natDegree ≤ n) :
    Module.finrank F (w476_genSub (n := n) p) = n - p.natDegree := by
  classical
  set m := n - p.natDegree with hm

  let L : (Fin m → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun a => w476_word (p * polyWord a)
      map_add' := by
        intro a b
        funext i
        show (p * polyWord (a + b)).coeff i.val = _
        rw [w476_polyWord_add, mul_add, coeff_add]
        rfl
      map_smul' := by
        intro c a
        funext i
        show (p * polyWord (c • a)).coeff i.val = _
        rw [w476_polyWord_smul]
        have e : p * (Polynomial.C c * polyWord a) =
            Polynomial.C c * (p * polyWord a) := by ring
        rw [e, coeff_C_mul]
        rfl }
  have hdeg_prod : ∀ a : Fin m → F, (p * polyWord a).natDegree < n := by
    intro a
    by_cases ha : polyWord a = 0
    · rw [ha, mul_zero]; simp [hn]
    · have hm0 : 0 < m := by
        by_contra hcon
        push_neg at hcon
        interval_cases m
        · simp [polyWord] at ha
      have h1 := w476_natDegree_polyWord hm0 a
      have h2 : (p * polyWord a).natDegree = p.natDegree + (polyWord a).natDegree :=
        natDegree_mul hp ha
      omega
  have hrange : LinearMap.range L = w476_genSub p := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      show p ∣ polyWord (w476_word (p * polyWord a))
      rw [w476_polyWord_word (hdeg_prod a)]
      exact dvd_mul_right p _
    · intro hx
      obtain ⟨A, hA⟩ := hx
      have hAdeg : A.natDegree < m ∨ A = 0 := by
        by_cases hA0 : A = 0
        · exact Or.inr hA0
        · left
          have h1 : (polyWord x).natDegree < n := w476_natDegree_polyWord hn x
          rw [hA, natDegree_mul hp hA0] at h1
          omega
      refine ⟨w476_word A, ?_⟩
      show w476_word (p * polyWord (w476_word A)) = x
      have hpoly : polyWord (w476_word (n := m) A) = A := by
        rcases hAdeg with h | h
        · exact w476_polyWord_word h
        · subst h; simp [w476_word, polyWord]
      rw [hpoly, ← hA, w476_word_polyWord]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    ext a
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro ha
      have h1 : p * polyWord a = 0 := by
        have h2 := congrArg polyWord ha
        change polyWord (w476_word (p * polyWord a)) = polyWord 0 at h2
        rw [w476_polyWord_word (hdeg_prod a)] at h2
        simpa [polyWord] using h2
      have h3 : polyWord a = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h hp
        · exact h
      exact w476_polyWord_eq_zero_iff.mp h3
    · intro ha; subst ha; funext i; show (p * polyWord (0 : Fin m → F)).coeff i.val = 0; simp [polyWord]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

lemma w476_finrank_dual_add {F : Type} [Field F] {n : ℕ} (C : Code F n) :
    Module.finrank F (dual 1 C) + Module.finrank F C = n := by
  classical
  let Φ := (Pi.basisFun F (Fin n)).toDualEquiv
  let Ψ : (Fin n → F) →ₗ[F] Module.Dual F C :=
    (LinearMap.dualMap C.subtype).comp Φ.toLinearMap
  have hΦ : ∀ x y : Fin n → F, Φ x y = ∑ i, x i * y i := by
    intro x y
    simp [Φ, Module.Basis.toDualEquiv, Module.Basis.toDual]
  have hker : LinearMap.ker Ψ = dual 1 C := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx y hy
      have h1 : Ψ x ⟨y, hy⟩ = 0 := by rw [hx]; rfl
      simp only [Ψ, LinearMap.comp_apply, LinearMap.dualMap_apply,
        Submodule.coe_subtype] at h1
      have h1' : Φ x y = 0 := h1
      rw [hΦ] at h1'
      simpa using h1'
    · intro hx
      ext ⟨y, hy⟩
      simp only [Ψ, LinearMap.comp_apply, LinearMap.dualMap_apply,
        Submodule.coe_subtype, LinearMap.zero_apply]
      change Φ x y = 0
      rw [hΦ]
      simpa using hx y hy
  have hsurj : Function.Surjective Ψ := by
    intro z
    obtain ⟨φ, hφ⟩ :=
      LinearMap.dualMap_surjective_of_injective C.injective_subtype z
    obtain ⟨x, hx⟩ := Φ.surjective φ
    refine ⟨x, ?_⟩
    show Ψ x = z
    simp only [Ψ, LinearMap.comp_apply]
    have hx' : Φ.toLinearMap x = φ := hx
    rw [hx', hφ]
  have hrank := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.mpr hsurj, hker] at hrank
  have htop : Module.finrank F (⊤ : Submodule F (Module.Dual F C)) =
      Module.finrank F (Module.Dual F C) :=
    (LinearEquiv.ofTop _ rfl).finrank_eq
  have hdual : Module.finrank F (Module.Dual F C) = Module.finrank F C :=
    (Module.Basis.toDualEquiv (Module.Basis.ofVectorSpace F C)).finrank_eq.symm
  rw [htop, hdual, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
  omega

lemma w476_reverse_X_pow_sub_one {F : Type} [Field F] {n : ℕ} (hn : 0 < n) :
    (Polynomial.X ^ n - 1 : Polynomial F).reverse = 1 - Polynomial.X ^ n := by
  have hd : (Polynomial.X ^ n - 1 : Polynomial F).natDegree = n := by
    have e : (Polynomial.X ^ n - 1 : Polynomial F) =
        Polynomial.X ^ n - Polynomial.C 1 := by simp
    rw [e]; exact natDegree_X_pow_sub_C 1
  ext a
  rw [coeff_reverse, hd]
  by_cases ha : a ≤ n
  · rw [w476_revAt_le ha]
    simp only [coeff_sub, coeff_X_pow, coeff_one]
    by_cases h0 : a = 0
    · subst h0; simp [hn.ne', Ne.symm hn.ne']
    · by_cases hna : a = n
      · subst hna; simp [hn.ne', Ne.symm hn.ne']
      · have e1 : ¬ (n - a = n) := by omega
        have e2 : ¬ (n - a = 0) := by omega
        simp [e1, e2, h0, hna]
  · have hr : Polynomial.revAt n a = a := by
      show (if a ≤ n then n - a else a) = a
      rw [ite_eq_right ha]
    rw [hr]
    simp only [coeff_sub, coeff_X_pow, coeff_one]
    have e1 : ¬ (n = a) := by omega
    have e2 : ¬ (a = 0) := by omega
    simp [e1, e2, Ne.symm e1, Ne.symm e2]

theorem w476_claim23 : claim_23 := by
  intro q n k d F _ _ halpha hcop C g hlin _hcyc hgen
  obtain ⟨hgmonic, hgdvd, hgmem⟩ := hgen
  have hn : 0 < n := lt_of_lt_of_le hlin.1.1 hlin.1.2.1
  obtain ⟨h, hh⟩ := hgdvd

  have hg0 : g ≠ 0 := hgmonic.ne_zero
  have hXn : (Polynomial.X ^ n - 1 : Polynomial F) ≠ 0 := by
    intro he
    have := congrArg (Polynomial.eval (0 : F)) he
    simp [hn.ne'] at this
  have hh0 : h ≠ 0 := by
    intro he; subst he; simp at hh; exact hXn hh
  have hhmonic : h.Monic := by
    have h1 : (g * h).leadingCoeff = 1 := by
      rw [← hh]
      have e : (Polynomial.X ^ n - 1 : Polynomial F) =
          Polynomial.X ^ n - Polynomial.C 1 := by simp
      rw [e]
      exact (monic_X_pow_sub_C 1 hn.ne').leadingCoeff
    rw [leadingCoeff_mul, hgmonic.leadingCoeff, one_mul] at h1
    exact h1
  have hdegXn : (Polynomial.X ^ n - 1 : Polynomial F).natDegree = n := by
    have e : (Polynomial.X ^ n - 1 : Polynomial F) =
        Polynomial.X ^ n - Polynomial.C 1 := by simp
    rw [e]; exact natDegree_X_pow_sub_C 1
  have hdegsum : g.natDegree + h.natDegree = n := by
    have := congrArg Polynomial.natDegree hh
    rw [hdegXn, hgmonic.natDegree_mul hhmonic] at this
    exact this.symm
  have hcoeff0 : g.coeff 0 * h.coeff 0 = -1 := by
    have he := congrArg (Polynomial.eval (0 : F)) hh
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul] at he
    rw [zero_pow hn.ne', zero_sub] at he
    simpa [coeff_zero_eq_eval_zero] using he.symm
  have hg00 : g.coeff 0 ≠ 0 := by
    intro he; rw [he, zero_mul] at hcoeff0; exact one_ne_zero (neg_eq_zero.mp hcoeff0.symm)
  have hh00 : h.coeff 0 ≠ 0 := by
    intro he; rw [he, mul_zero] at hcoeff0; exact one_ne_zero (neg_eq_zero.mp hcoeff0.symm)

  obtain ⟨v, hvC, hv0, -⟩ := hlin.2.2.1
  have hgdeg_lt : g.natDegree < n := by
    have hdvd : g ∣ polyWord v := (hgmem v).mp hvC
    have hne : polyWord v ≠ 0 :=
      fun h => hv0 (w476_polyWord_eq_zero_iff.mp h)
    exact lt_of_le_of_lt (natDegree_le_of_dvd hdvd hne)
      (w476_natDegree_polyWord hn v)

  set G := g.reverse with hGdef
  set H := h.reverse with hHdef
  have hdegG : G.natDegree = g.natDegree := by
    apply le_antisymm
    · rw [hGdef, reverse_natDegree]; exact Nat.sub_le _ _
    · apply le_natDegree_of_ne_zero
      rw [hGdef, coeff_reverse, w476_revAt_le le_rfl, Nat.sub_self]
      exact hg00
  have hdegH : H.natDegree = h.natDegree := by
    apply le_antisymm
    · rw [hHdef, reverse_natDegree]; exact Nat.sub_le _ _
    · apply le_natDegree_of_ne_zero
      rw [hHdef, coeff_reverse, w476_revAt_le le_rfl, Nat.sub_self]
      exact hh00
  have hG0 : G ≠ 0 := by
    intro he
    have hc : G.coeff g.natDegree = g.coeff 0 := by
      rw [hGdef, coeff_reverse, w476_revAt_le le_rfl, Nat.sub_self]
    rw [he] at hc; simp at hc; exact hg00 hc.symm
  have hH0 : H ≠ 0 := by
    intro he
    have hc : H.coeff h.natDegree = h.coeff 0 := by
      rw [hHdef, coeff_reverse, w476_revAt_le le_rfl, Nat.sub_self]
    rw [he] at hc; simp at hc; exact hh00 hc.symm
  have hGH : G * H = -(g * h) := by
    have h1 : (g * h).reverse = G * H :=
      reverse_mul (by
        rw [hgmonic.leadingCoeff, hhmonic.leadingCoeff, mul_one]
        exact one_ne_zero)
    rw [← hh, w476_reverse_X_pow_sub_one hn] at h1
    rw [← h1, ← hh]
    ring

  have hCeq : C = w476_genSub g := by
    ext x; exact hgmem x
  have hdual_eq : dual 1 C = w476_genSub H := by
    have hle : w476_genSub H ≤ dual 1 C := by
      intro x hx y hy
      obtain ⟨Q, hQ⟩ := hx
      obtain ⟨A, hA⟩ := (hgmem y).mp hy
      simp only [pow_one]
      rw [w476_inner hn x y]
      by_cases hQ0 : Q = 0
      · subst hQ0; simp at hQ
        have hx0 : x = 0 := w476_polyWord_eq_zero_iff.mp hQ
        subst hx0; simp [polyWord]
      by_cases hA0 : A = 0
      · subst hA0; simp at hA
        have hy0 : y = 0 := w476_polyWord_eq_zero_iff.mp hA
        subst hy0; simp [polyWord]
      have hdegQ : H.natDegree + Q.natDegree ≤ n - 1 := by
        have h1 := w476_natDegree_polyWord hn x
        rw [hQ, natDegree_mul hH0 hQ0] at h1
        omega
      have hdegA : g.natDegree + A.natDegree ≤ n - 1 := by
        have h1 := w476_natDegree_polyWord hn y
        rw [hA, natDegree_mul hg0 hA0] at h1
        omega
      have hrefl : Polynomial.reflect (n - 1) (polyWord y) =
          G * Polynomial.reflect (n - 1 - g.natDegree) A := by
        have e : n - 1 = g.natDegree + (n - 1 - g.natDegree) := by omega
        conv_lhs => rw [hA, e, reflect_mul g A le_rfl (by omega)]
        rfl
      set S := Q * Polynomial.reflect (n - 1 - g.natDegree) A with hSdef
      have hprod : polyWord x * Polynomial.reflect (n - 1) (polyWord y) =
          (-(Polynomial.X ^ n - 1)) * S := by
        rw [hQ, hrefl]
        have e1 : H * Q * (G * Polynomial.reflect (n - 1 - g.natDegree) A) =
            (G * H) * S := by ring
        rw [e1, hGH, ← hh]
      rw [hprod]
      have hdegS : S.natDegree < n - 1 := by
        have h1 : S.natDegree ≤ Q.natDegree + (n - 1 - g.natDegree) := by
          refine le_trans natDegree_mul_le (Nat.add_le_add_left ?_ _)
          refine le_trans natDegree_reflect_le ?_
          rw [max_eq_left (by omega)]
        omega
      have e2 : (-(Polynomial.X ^ n - 1 : Polynomial F)) * S =
          S - Polynomial.X ^ n * S := by ring
      rw [e2, coeff_sub, coeff_eq_zero_of_natDegree_lt hdegS,
        coeff_X_pow_mul', ite_eq_right (by omega), sub_zero]
    have hfinH : Module.finrank F (w476_genSub (n := n) H) = n - H.natDegree :=
      w476_finrank_genSub hn hH0 (by omega)
    have hfinC : Module.finrank F C = n - g.natDegree := by
      rw [hCeq]; exact w476_finrank_genSub hn hg0 hgdeg_lt.le
    have hfinD := w476_finrank_dual_add C
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

  have hnF : (n : F) ≠ 0 := by
    intro he
    obtain ⟨m, hprime, hcard⟩ := FiniteField.card F (ringChar F)
    have hpdvd_n : ringChar F ∣ n := (ringChar.spec F n).mp he
    have hm0 : 0 < (m : ℕ) := m.2
    have hpdvd_q : ringChar F ∣ q := by
      rw [← halpha.2, hcard]
      exact dvd_pow_self _ hm0.ne'
    have h1 : ringChar F ∣ Nat.gcd n q := Nat.dvd_gcd hpdvd_n hpdvd_q
    rw [hcop] at h1
    exact hprime.not_dvd_one h1
  have hcop_gh : IsCoprime g h := by
    have hsep : (Polynomial.X ^ n - 1 : Polynomial F).Separable :=
      X_pow_sub_one_separable_iff.mpr hnF
    rw [hh] at hsep
    exact hsep.isCoprime
  constructor
  ·
    intro hlcd
    have hdeg_gcd : (EuclideanDomain.gcd g H).natDegree = 0 := by
      by_contra hcon
      have hdpos : 0 < (EuclideanDomain.gcd g H).natDegree :=
        Nat.pos_of_ne_zero hcon
      obtain ⟨g', hg'⟩ := EuclideanDomain.gcd_dvd_left g H
      obtain ⟨H', hH'⟩ := EuclideanDomain.gcd_dvd_right g H
      have hd0 : EuclideanDomain.gcd g H ≠ 0 := by
        intro he; rw [he, zero_mul] at hg'; exact hg0 hg'
      have hH'0 : H' ≠ 0 := by
        intro he; subst he; simp at hH'; exact hH0 hH'
      set p := g * H' with hpdef
      have hp0 : p ≠ 0 := mul_ne_zero hg0 hH'0
      have hdegp : p.natDegree < n := by
        have e1 : p.natDegree = g.natDegree + H'.natDegree :=
          natDegree_mul hg0 hH'0
        have e2 : H.natDegree =
            (EuclideanDomain.gcd g H).natDegree + H'.natDegree := by
          conv_lhs => rw [hH']
          exact natDegree_mul hd0 hH'0
        omega
      have hxC : w476_word (n := n) p ∈ C := by
        rw [hgmem, w476_polyWord_word hdegp]
        exact dvd_mul_right g H'
      have hxD : w476_word (n := n) p ∈ dual 1 C := by
        rw [hdual_eq, w476_mem_genSub, w476_polyWord_word hdegp, hpdef, hH']
        exact ⟨g', by conv_lhs => rw [hg']; exact mul_right_comm _ _ _⟩
      have hx0 : w476_word (n := n) p = 0 := by
        have hmem : w476_word (n := n) p ∈ C ⊓ dual 1 C := ⟨hxC, hxD⟩
        rw [hlcd] at hmem
        exact hmem
      have hcoeff : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp0
      have hval : w476_word (n := n) p ⟨p.natDegree, hdegp⟩ = 0 := by
        rw [hx0]; rfl
      exact hcoeff hval
    have hcop_gH : IsCoprime g H := by
      rw [← EuclideanDomain.gcd_isUnit_iff]
      have hd0 : EuclideanDomain.gcd g H ≠ 0 := by
        intro he
        obtain ⟨g', hg'⟩ := EuclideanDomain.gcd_dvd_left g H
        rw [he, zero_mul] at hg'; exact hg0 hg'
      have heq : EuclideanDomain.gcd g H =
          Polynomial.C ((EuclideanDomain.gcd g H).coeff 0) :=
        eq_C_of_natDegree_eq_zero hdeg_gcd
      rw [heq]
      apply isUnit_C.mpr
      exact isUnit_iff_ne_zero.mpr (fun hc => hd0 (by rw [heq, hc, map_zero]))
    have hgdvdG : g ∣ G := by
      apply hcop_gH.dvd_of_dvd_mul_right
      rw [hGH]
      exact ⟨-h, by ring⟩
    obtain ⟨u, hu⟩ := hgdvdG
    have hu0 : u ≠ 0 := by
      intro he; subst he; simp at hu; exact hG0 hu
    have hdegu : u.natDegree = 0 := by
      have e : G.natDegree = g.natDegree + u.natDegree := by
        rw [hu]; exact natDegree_mul hg0 hu0
      omega
    have huC : u = Polynomial.C (u.coeff 0) := eq_C_of_natDegree_eq_zero hdegu
    have huval : u.coeff 0 = g.coeff 0 := by
      have hc : G.coeff g.natDegree = g.coeff 0 := by
        rw [hGdef, coeff_reverse, w476_revAt_le le_rfl, Nat.sub_self]
      rw [hu, huC, coeff_mul_C] at hc
      have hlead : g.coeff g.natDegree = 1 := hgmonic.leadingCoeff
      rw [hlead, one_mul] at hc
      exact hc
    refine ⟨by simpa [coeff_zero_eq_eval_zero] using hg00, ?_⟩
    have hGeq : G = Polynomial.C (g.coeff 0) * g := by
      rw [hu, huC, huval]; ring
    rw [← hGdef, hGeq, ← mul_assoc, ← Polynomial.C_mul]
    simp only [coeff_zero_eq_eval_zero]
    have hg00e : g.eval 0 ≠ 0 := by
      simpa [coeff_zero_eq_eval_zero] using hg00
    rw [inv_mul_cancel₀ hg00e, map_one, one_mul]
  ·
    intro hrec
    obtain ⟨hg00', hgeq⟩ := hrec
    have hGeq : G = Polynomial.C (g.coeff 0) * g := by
      have e : Polynomial.C (g.coeff 0) * g = G := by
        nth_rewrite 2 [hgeq]
        rw [← mul_assoc, ← Polynomial.C_mul]
        simp only [coeff_zero_eq_eval_zero]
        rw [mul_inv_cancel₀ hg00', map_one, one_mul]
      exact e.symm
    have hHeq : H = Polynomial.C (h.coeff 0) * h := by
      apply mul_left_cancel₀ (a := Polynomial.C (g.coeff 0))
        (by simp [hg00])
      have e1 : Polynomial.C (g.coeff 0) * H = -h := by
        apply mul_left_cancel₀ (a := g) hg0
        have e2 : g * (Polynomial.C (g.coeff 0) * H) = G * H := by
          rw [hGeq]; ring
        rw [e2, hGH]; ring
      rw [e1]
      have e3 : Polynomial.C (g.coeff 0) * (Polynomial.C (h.coeff 0) * h) =
          Polynomial.C (g.coeff 0 * h.coeff 0) * h := by
        rw [← mul_assoc, ← Polynomial.C_mul]
      rw [e3, hcoeff0]
      simp
    rw [LCD, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxC, hxD⟩ := hx
    have hdvd_g : g ∣ polyWord x := (hgmem x).mp hxC
    have hdvd_H : H ∣ polyWord x := by
      rw [hdual_eq] at hxD; exact hxD
    have hdvd_h : h ∣ polyWord x := by
      refine dvd_trans ?_ hdvd_H
      rw [hHeq]; exact dvd_mul_left h _
    have hdvd_gh : g * h ∣ polyWord x := hcop_gh.mul_dvd hdvd_g hdvd_h
    rw [← hh] at hdvd_gh
    by_contra hx0
    have hne : polyWord x ≠ 0 :=
      fun h => hx0 (w476_polyWord_eq_zero_iff.mp h)
    have hle := natDegree_le_of_dvd hdvd_gh hne
    rw [hdegXn] at hle
    have hlt := w476_natDegree_polyWord hn x
    omega

theorem prove_claim_23 :
  ∀ (q n k d : ℕ) (F : Type) [Field F] [Fintype F], alphabet F q →
    Nat.Coprime n q → ∀ (C : Code F n) (g : Polynomial F),
      linear C k d → cyclic C → generatedBy C g → (LCD C ↔ reciprocal g) :=
  w476_claim23

end Sub.S9156

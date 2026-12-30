import Mathlib
import Audit.A9213

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11084

open Audit.A9213 Finset
open scoped Classical

noncomputable def kzCoeff (n d k : ℕ) : ℕ :=
  if d ∣ k then Nat.multichoose (n/d) (k/d) else 0

def kzDBits {r : ℕ} (s : Finset (Fin r)) : List Bool :=
  List.ofFn fun i => decide (i ∈ s)

theorem kzDBitsCount {r : ℕ} (s : Finset (Fin r)) :
    (kzDBits s).count true = s.card := by
  have h := (List.nodup_finRange r).card_eq_countP (P := fun i => i ∈ s)
  simpa [kzDBits, List.ofFn_eq_map, List.count_eq_countP, List.countP_map,
    Function.comp_def] using h.symm

def kzDAll (n m : ℕ) := {w : List Bool // w.length = n + m ∧ w.count true = n}

def kzDEncode (n m : ℕ) (s : {s : Finset (Fin (n + m)) // s.card = n}) : kzDAll n m :=
  ⟨kzDBits s.val, by simp [kzDBits], (kzDBitsCount _).trans s.property⟩

theorem kzDEncodeBij (n m : ℕ) : Function.Bijective (kzDEncode n m) := by
  constructor
  · intro s t he
    have h : kzDBits s.val = kzDBits t.val := congrArg Subtype.val he
    have e := List.ofFn_injective h
    apply Subtype.ext
    ext i
    simpa using congrFun e i
  · rintro ⟨w, hw, hc⟩
    let s := univ.filter fun i : Fin (n + m) => w[i.val]'(by omega) = true
    have he : kzDBits s = w := by
      apply List.ext_getElem (by simp [kzDBits, hw])
      intro i hi hj
      simp [kzDBits, s]
    have hs := kzDBitsCount s
    rw [he, hc] at hs
    exact ⟨⟨s, hs.symm⟩, Subtype.ext he⟩

def kzDWeight (n m : ℕ) (w : List Bool) : ℤ :=
  (n : ℤ) * w.length - ((n + m : ℕ) : ℤ) * w.count true

theorem kzDWeightAppend (n m : ℕ) (w v : List Bool) :
    kzDWeight n m (w ++ v) = kzDWeight n m w + kzDWeight n m v := by
  simp [kzDWeight, List.count_append]
  ring

theorem kzDWeightTotal {n m : ℕ} {w : List Bool}
    (hl : w.length = n + m) (hc : w.count true = n) : kzDWeight n m w = 0 := by
  simp [kzDWeight, hl, hc, mul_comm]

theorem kzDWeightIff (n m : ℕ) {w : List Bool} {p : ℕ} (hp : p ≤ w.length) :
    0 ≤ kzDWeight n m (w.take p) ↔
      m * (w.take p).count true ≤ n * (p - (w.take p).count true) := by
  have hl : (w.take p).length = p := by simp [hp]
  have hc : (w.take p).count true ≤ p := List.count_le_length.trans_eq hl
  rw [kzDWeight, hl, sub_nonneg, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le,
    Nat.add_mul, Nat.mul_sub, Nat.le_sub_iff_add_le (Nat.mul_le_mul_left n hc), add_comm]

theorem kzDShiftExists {n m : ℕ} {w : List Bool}
    (hl : w.length = n + m) (hc : w.count true = n) :
    ∃ i ≤ w.length, w.rotate i ∈ rationalDyckWords n m := by
  obtain ⟨i, hi, hmin⟩ := (range (w.length + 1)).exists_min_image
    (fun i => kzDWeight n m (w.take i)) (nonempty_range_iff.mpr (by omega))
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have h : ∀ p, kzDWeight n m (w.take i) ≤ kzDWeight n m (w.take p) := by
    intro p
    by_cases hp : p ≤ w.length
    · exact hmin p (mem_range.mpr (by omega))
    · rw [List.take_of_length_le (le_of_not_ge hp)]
      simpa using hmin w.length (mem_range.mpr (by omega))
  refine ⟨i, hi', (List.length_rotate w i).trans hl, ((w.rotate_perm i).count_eq true).trans hc, ?_⟩
  intro p hp
  apply (kzDWeightIff n m hp.le).mp
  rw [List.rotate_eq_drop_append_take hi']
  rcases le_total p (w.drop i).length with hp' | hp'
  · rw [List.take_append_of_le_length hp']
    have he := h (i + p)
    rw [List.take_add, kzDWeightAppend] at he
    omega
  · rw [List.take_append, List.take_of_length_le hp', List.take_take, kzDWeightAppend]
    have he := h (min (p - (w.drop i).length) i)
    have ht := kzDWeightAppend n m (w.take i) (w.drop i)
    rw [List.take_append_drop, kzDWeightTotal hl hc] at ht
    omega

theorem kzDShiftUnique {n m : ℕ} (hc : Nat.Coprime n m) {w : List Bool}
    (hw : w ∈ rationalDyckWords n m) {i : ℕ} (hi : i < w.length)
    (hr : w.rotate i ∈ rationalDyckWords n m) : i = 0 := by
  by_contra hne
  have h₁ := (kzDWeightIff n m hi.le).mpr (hw.2.2 i hi)
  have hd : (w.drop i).length < (w.rotate i).length := by
    rw [List.length_drop, List.length_rotate]
    omega
  have h₂ := (kzDWeightIff n m hd.le).mpr (hr.2.2 _ hd)
  rw [List.rotate_eq_drop_append_take hi.le, List.take_append_of_le_length le_rfl,
    List.take_length] at h₂
  have ht := kzDWeightAppend n m (w.take i) (w.drop i)
  rw [List.take_append_drop, kzDWeightTotal hw.1 hw.2.1] at ht
  have he : kzDWeight n m (w.take i) = 0 := by omega
  rw [kzDWeight, List.length_take, min_eq_left hi.le, sub_eq_zero,
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj] at he
  have hdvd := (Nat.coprime_self_add_right.mpr hc).symm.dvd_of_dvd_mul_left
    (show n + m ∣ n * i from ⟨_, he⟩)
  exact (not_le_of_gt hi) (hw.1.symm ▸ Nat.le_of_dvd (by omega) hdvd)

def kzDRotate (n m : ℕ) (x : rationalDyckWords n m × Fin (n + m)) : kzDAll n m :=
  ⟨x.1.val.rotate x.2.val, (List.length_rotate _ _).trans x.1.property.1,
    ((List.rotate_perm _ _).count_eq true).trans x.1.property.2.1⟩

theorem kzDIndexLe {n m : ℕ} (hc : Nat.Coprime n m)
    {w v : rationalDyckWords n m} {i j : Fin (n + m)}
    (he : w.val.rotate i.val = v.val.rotate j.val) : i ≤ j := by
  by_contra! h
  have hs : w.val.rotate (i.val - j.val) = v.val := by
    apply (List.rotate_eq_rotate (n := j.val)).mp
    rw [List.rotate_rotate, Nat.sub_add_cancel (show j.val ≤ i.val from h.le)]
    exact he
  have hi : i.val - j.val < w.val.length := by rw [w.property.1]; omega
  have hz := kzDShiftUnique hc w.property hi (hs.symm ▸ v.property)
  omega

theorem kzDRotateBij {n m : ℕ} (hp : 0 < n + m) (hc : Nat.Coprime n m) :
    Function.Bijective (kzDRotate n m) := by
  constructor
  · rintro ⟨w, i⟩ ⟨v, j⟩ he
    have h : w.val.rotate i.val = v.val.rotate j.val := congrArg Subtype.val he
    have hij := le_antisymm (kzDIndexLe hc h) (kzDIndexLe hc h.symm)
    subst j
    exact Prod.ext (Subtype.ext (List.rotate_eq_rotate.mp h)) rfl
  · rintro ⟨w, hl, hcount⟩
    obtain ⟨i, hi, hr⟩ := kzDShiftExists hl hcount
    refine ⟨(⟨w.rotate i, hr⟩, ⟨(w.length - i) % (w.rotate i).length,
      by rw [List.length_rotate, hl]; exact Nat.mod_lt _ hp⟩), Subtype.ext ?_⟩
    change (w.rotate i).rotate ((w.length - i) % (w.rotate i).length) = w
    rw [List.rotate_mod, List.rotate_rotate, Nat.add_sub_of_le hi, List.rotate_length]

theorem kzDyck {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hc : Nat.Coprime n m) :
    (rationalDyckWords n m).Finite ∧
    (rationalDyckWords n m).ncard = (n + m).choose n / (n + m) := by
  have hp : 0 < n + m := add_pos hn hm
  have hf : Finite (kzDAll n m) := Finite.of_surjective _ (kzDEncodeBij n m).2
  have hcard := Nat.card_congr (Equiv.ofBijective _ (kzDEncodeBij n m))
  rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin] at hcard
  have hprod := Nat.card_congr (Equiv.ofBijective _ (kzDRotateBij hp hc))
  rw [Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq, ← hcard] at hprod
  refine ⟨?_, by rw [← hprod, Nat.mul_div_cancel _ hp]⟩
  apply Set.finite_coe_iff.mp
  let f : rationalDyckWords n m → kzDAll n m := fun w =>
    ⟨w.val, w.property.1, w.property.2.1⟩
  apply Finite.of_injective f
  intro w v he
  exact Subtype.ext (congrArg (fun y : kzDAll n m => y.val) he)

theorem kzTCount (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ)
    (hc : Nat.Coprime k (Fintype.card G)) {α : Type*} (p : α → Prop)
    [Finite (Subtype p)] (S : α → G) (e : G → Equiv.Perm (Subtype p))
    (hs : ∀ a t, S (e a t).1 = S t.1 + k • a) :
    {x | p x ∧ S x = 0}.Finite ∧
    {x | p x ∧ S x = 0}.ncard * Fintype.card G = Nat.card (Subtype p) := by
  have hk : Function.Bijective (fun a : G => k • a) := by
    apply Nat.Coprime.nsmul_right_bijective
    rw [Nat.card_eq_fintype_card]
    exact hc.symm
  let U : Set α := {x | p x ∧ S x = 0}
  let q : U → Subtype p := fun t => ⟨t.1, t.2.1⟩
  have hq : Function.Injective q := fun _ _ h => Subtype.ext (congrArg (fun x : Subtype p => x.1) h)
  let f : U × G → Subtype p := fun t => e t.2 (q t.1)
  have hf : ∀ (t : U) (a : G), S (f (t, a)).1 = k • a := by
    intro t a
    change S (e a (q t)).1 = k • a
    rw [hs, show S (q t).1 = 0 from t.2.2, zero_add]
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨x, a⟩ ⟨y, b⟩ h
      have hab : a = b := hk.1 ((hf x a).symm.trans ((congrArg (fun t => S t.1) h).trans (hf y b)))
      subst b
      exact Prod.ext (hq ((e a).injective h)) rfl
    · intro t
      obtain ⟨a, ha⟩ := hk.2 (S t.1)
      change k • a = S t.1 at ha
      let x := (e a).symm t
      have hx : S x.1 = 0 := by
        have h := hs a x
        rw [show e a x = t from (e a).apply_symm_apply t, ha] at h
        exact add_right_cancel (h.symm.trans (zero_add _).symm)
      exact ⟨(⟨x.1, x.2, hx⟩, a), (e a).apply_symm_apply t⟩
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective q hq), ?_⟩
  have h := Nat.card_congr (Equiv.ofBijective f hb)
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := G)] at h
  exact h

theorem kzSub (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ)
    (hc : Nat.Coprime k (Fintype.card G)) :
    (zeroSumSubsets G k).Finite ∧
    (zeroSumSubsets G k).ncard * Fintype.card G = (Fintype.card G).choose k := by
  let e : G → Equiv.Perm {s : Finset G // s.card = k} := fun a =>
    (Equiv.addRight a).finsetCongr.subtypeEquiv (fun s => by simp)
  rw [← Fintype.card_finset_len (α := G) k,
    ← Nat.card_eq_fintype_card (α := {s : Finset G // s.card = k})]
  refine kzTCount G k hc (fun s : Finset G => s.card = k) (fun s => ∑ x ∈ s, x) e ?_
  intro a t
  change (∑ x ∈ t.1.map (Equiv.addRight a).toEmbedding, x) = (∑ x ∈ t.1, x) + k • a
  rw [Finset.sum_map]
  change (∑ x ∈ t.1, (x + a)) = _
  rw [Finset.sum_add_distrib, Finset.sum_const, t.2]

theorem kzMulti (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ)
    (hc : Nat.Coprime k (Fintype.card G)) :
    (zeroSumMultisets G k).Finite ∧
    (zeroSumMultisets G k).ncard * Fintype.card G = (Fintype.card G).multichoose k := by
  let _ : Finite {s : Multiset G // s.card = k} := inferInstanceAs (Finite (Sym G k))
  rw [← Sym.card_sym_eq_multichoose G k, ← Nat.card_eq_fintype_card (α := Sym G k)]
  refine kzTCount G k hc (fun s : Multiset G => s.card = k) Multiset.sum
    (fun a => Sym.equivCongr (Equiv.addRight a)) ?_
  intro a t
  change (t.1.map (fun x => x + a)).sum = t.1.sum + k • a
  rw [Multiset.sum_map_add (f := fun x => x) (g := fun _ => a), Multiset.map_id',
    Multiset.map_const', Multiset.sum_replicate, t.2]

open Polynomial in
noncomputable def kzPoly {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) : ℂ[X] :=
  ∏ x : G, (1 - C (χ x) * X)

theorem kzPImagePow {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) :
    χ ^ (univ.image χ).card = 1 := by
  let S := univ.image χ
  have hn : (∏ z ∈ S, z) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun z hz => ?_
    obtain ⟨y, _, rfl⟩ := mem_image.mp hz
    exact (χ.val_isUnit y).ne_zero
  refine AddChar.eq_one_iff.mpr fun x => ?_
  change χ x ^ S.card = 1
  apply (mul_eq_right₀ hn).mp
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_nbij (fun z => χ x * z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨y, _, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x + y, mem_univ _, χ.map_add_eq_mul x y⟩
  · exact fun _ _ _ _ he => mul_left_cancel₀ (χ.val_isUnit x).ne_zero he
  · intro z hz
    obtain ⟨y, _, rfl⟩ := mem_image.mp hz
    refine ⟨χ (y-x), mem_image_of_mem χ (mem_univ _), ?_⟩
    simp only [← χ.map_add_eq_mul, add_comm x, sub_add_cancel]

open Polynomial in
theorem kzPImage {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) :
    univ.image χ = nthRootsFinset (orderOf χ) (1 : ℂ) := by
  have hd : 0 < orderOf χ := orderOf_pos χ
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    apply (mem_nthRootsFinset hd _).mpr
    exact AddChar.eq_one_iff.mp (pow_orderOf_eq_one χ) x
  · rw [(Complex.isPrimitiveRoot_exp _ hd.ne').card_nthRootsFinset]
    exact orderOf_le_of_pow_eq_one (card_pos.mpr ⟨χ 0, mem_image_of_mem χ (mem_univ _)⟩)
      (kzPImagePow χ)

theorem kzPFiber {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) :
    ∀ z ∈ univ.image χ,
      (univ.filter fun x => χ x = z).card = Fintype.card G / orderOf χ := by
  let m := (univ.filter fun x => χ x = 1).card
  have he : ∀ z ∈ univ.image χ, (univ.filter fun x => χ x = z).card = m := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    symm
    refine Finset.card_equiv (Equiv.addRight x) fun y => ?_
    simp [χ.map_add_eq_mul, mul_eq_right₀ (χ.val_isUnit x).ne_zero]
  have hc : Fintype.card G = orderOf χ * m := by
    rw [← card_univ, card_eq_sum_card_image χ, sum_congr rfl he, sum_const, smul_eq_mul,
      kzPImage χ, (Complex.isPrimitiveRoot_exp _ (orderOf_pos χ).ne').card_nthRootsFinset]
  intro z hz
  rw [he z hz, hc, Nat.mul_div_cancel_left _ (orderOf_pos χ)]

open Polynomial in
theorem kzProd {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) :
    kzPoly χ = (1 - X ^ orderOf χ) ^ (Fintype.card G / orderOf χ) := by
  have he : ∀ x ∈ univ, χ x ∈ univ.image χ := fun x hx => mem_image_of_mem χ hx
  have hp : (∏ z ∈ univ.image χ, (1 - C z * X)) = 1 - X ^ orderOf χ := by
    rw [kzPImage χ]
    refine Polynomial.funext fun y => ?_
    have hd := orderOf_pos χ
    have hr := Complex.isPrimitiveRoot_exp _ hd.ne'
    simpa only [eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow, one_pow]
      using (hr.pow_sub_pow_eq_prod_sub_mul 1 y hd).symm
  rw [kzPoly, ← prod_fiberwise_of_maps_to' he (fun z => (1 - C z * X)), ← hp, ← prod_pow]
  refine prod_congr rfl fun z hz => ?_
  rw [prod_const, kzPFiber χ z hz]

open PowerSeries in
noncomputable def kzSeries {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) :
    PowerSeries ℂ :=
  ∏ x : G, rescale (χ x) (PowerSeries.mk 1)

open PowerSeries in
theorem kzExpand {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) :
    kzSeries χ = expand (orderOf χ) (orderOf_pos χ).ne'
      (invOneSubPow ℂ (Fintype.card G / orderOf χ)).val := by
  let f := Polynomial.coeToPowerSeries.ringHom (R := ℂ)
  apply left_inv_eq_right_inv (a := f (kzPoly χ))
  · rw [kzSeries, kzPoly, map_prod, ← prod_mul_distrib]
    apply prod_eq_one
    intro x _
    simp only [f, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    simpa only [map_mul, map_sub, map_one, rescale_X] using
      congrArg (rescale (χ x)) (mk_one_mul_one_sub_eq_one ℂ)
  · rw [kzProd]
    simp only [f, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    simpa only [invOneSubPow_inv_eq_one_sub_pow, map_mul, map_pow, map_sub,
        map_one, expand_X] using
      congrArg (expand (orderOf χ) (orderOf_pos χ).ne')
        (invOneSubPow ℂ (Fintype.card G / orderOf χ)).inv_val

open PowerSeries in
theorem kzSeriesCoeff {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) (k : ℕ) :
    coeff k (kzSeries χ) = (kzCoeff (Fintype.card G) (orderOf χ) k : ℂ) := by
  have hdiv : orderOf χ ∣ Fintype.card G := by
    simpa only [AddChar.card_eq] using (orderOf_dvd_card (x := χ))
  have hm : 0 < Fintype.card G / orderOf χ :=
    Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hdiv) (orderOf_pos χ)
  rw [kzExpand, coeff_expand, kzCoeff]
  split
  · rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℂ _ hm, coeff_mk,
      Nat.choose_symm_add, Nat.multichoose_eq]
    rw [Nat.sub_add_comm hm]
  · simp

theorem kzTerm {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) (f : G →₀ ℕ) :
    (∏ x : G, χ x ^ f x) = χ f.toMultiset.sum := by
  rw [Finsupp.sum_toMultiset, Finsupp.sum_fintype _ _ (fun i => zero_smul ℕ i)]
  induction (univ : Finset G) using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx, sum_insert hx, χ.map_add_eq_mul, χ.map_nsmul_eq_pow, ih]

open PowerSeries in
theorem kzCoeffs {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) (k : ℕ) :
    (kzCoeff (Fintype.card G) (orderOf χ) k : ℂ) =
      ∑ f ∈ finsuppAntidiag (univ : Finset G) k, χ f.toMultiset.sum := by
  rw [← kzSeriesCoeff, kzSeries, coeff_prod]
  simp only [coeff_rescale, coeff_mk, Pi.one_apply, mul_one, kzTerm]

theorem kzCountMultisets (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    ((finsuppAntidiag (univ : Finset G) k).filter fun f => f.toMultiset.sum = 0).card =
      (zeroSumMultisets G k).ncard := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr'
  refine (Multiset.toFinsupp (α := G)).symm.toEquiv.subtypeEquiv ?_
  intro f
  change _ ↔ f.toMultiset.card = k ∧ f.toMultiset.sum = 0
  simp only [mem_coe, mem_filter, mem_finsuppAntidiag', subset_univ, and_true,
    Finsupp.card_toMultiset]
  rfl

theorem kzChar (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    ∑ χ : AddChar G ℂ, kzCoeff (Fintype.card G) (orderOf χ) k =
      Fintype.card G * (zeroSumMultisets G k).ncard := by
  rw [← Nat.cast_inj (R := ℂ), Nat.cast_sum, Nat.cast_mul]
  simp_rw [kzCoeffs]
  rw [sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, kzCountMultisets]

theorem kzOrderDvd (n r : ℕ) [NeZero n] (χ : AddChar (Fin r → ZMod n) ℂ) :
    orderOf χ ∣ n := by
  rw [orderOf_dvd_iff_pow_eq_one]
  ext x
  change χ x ^ n = 1
  rw [← AddChar.map_nsmul_eq_pow]
  have hx : n • x = 0 := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  rw [hx, AddChar.map_zero_eq_one]

theorem kzOCharCount (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (d : ℕ) :
    (univ.filter fun χ : AddChar G ℂ => χ ^ d = 1).card =
    (univ.filter fun x : G => d • x = 0).card := by
  apply Nat.cast_injective (R := ℂ)
  apply mul_right_cancel₀ (show (Fintype.card G : ℂ) ≠ 0 from by exact_mod_cast Fintype.card_ne_zero)
  calc
    _ = ∑ χ : AddChar G ℂ, ∑ x : G, χ (d • x) := by
      rw [← Finset.sum_boole, Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => ?_
      simp only [ite_mul, one_mul, zero_mul, AddChar.map_nsmul_eq_pow]
      exact (AddChar.sum_eq_ite (χ ^ d)).symm
    _ = ∑ x : G, ∑ χ : AddChar G ℂ, χ (d • x) := Finset.sum_comm
    _ = _ := by
      simp_rw [AddChar.sum_apply_eq_ite]
      rw [← Finset.sum_boole, Finset.sum_mul]
      simp only [ite_mul, one_mul, zero_mul]

theorem kzOCount (n r d : ℕ) [NeZero n] (hd : 0 < d) (hn : d ∣ n) :
    (univ.filter fun χ : AddChar (Fin r → ZMod n) ℂ => χ ^ d = 1).card = d ^ r := by
  have h : (univ.filter fun x : ZMod n => d • x = 0).card = d := by
    rw [← sum_card_addOrderOf_eq_card_nsmul_eq_zero hd.ne']
    refine Eq.trans ?_ (Nat.sum_totient d)
    refine Finset.sum_congr rfl fun m hm => ?_
    apply IsAddCyclic.card_addOrderOf_eq_totient
    rw [ZMod.card]
    exact (Nat.mem_divisors.mp hm).1.trans hn
  have hp : (univ.filter fun x : Fin r → ZMod n => d • x = 0) =
      Fintype.piFinset (fun _ : Fin r => univ.filter fun x : ZMod n => d • x = 0) := by
    ext x
    simp only [mem_filter_univ, Fintype.mem_piFinset, funext_iff, Pi.smul_apply, Pi.zero_apply]
  rw [kzOCharCount, hp, Fintype.card_piFinset_const, h]

theorem kzOrders (n m r d : ℕ) [NeZero n] [NeZero m] (hd : 0 < d)
    (hn : d ∣ n) (hm : d ∣ m) :
    (univ.filter fun χ : AddChar (Fin r → ZMod n) ℂ => orderOf χ = d).card =
    (univ.filter fun χ : AddChar (Fin r → ZMod m) ℂ => orderOf χ = d).card := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hsum : (∑ e ∈ d.divisors, (univ.filter fun χ : AddChar (Fin r → ZMod n) ℂ =>
          orderOf χ = e).card) =
        ∑ e ∈ d.divisors, (univ.filter fun χ : AddChar (Fin r → ZMod m) ℂ =>
          orderOf χ = e).card := by
      rw [sum_card_orderOf_eq_card_pow_eq_one hd.ne', sum_card_orderOf_eq_card_pow_eq_one hd.ne',
        kzOCount n r d hd hn, kzOCount m r d hd hm]
    have hp : (∑ e ∈ d.properDivisors, (univ.filter fun χ : AddChar (Fin r → ZMod n) ℂ =>
          orderOf χ = e).card) =
        ∑ e ∈ d.properDivisors, (univ.filter fun χ : AddChar (Fin r → ZMod m) ℂ =>
          orderOf χ = e).card := by
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨hed, hlt⟩ := Nat.mem_properDivisors.mp he
      exact ih e hlt (Nat.pos_of_dvd_of_pos hed hd) (hed.trans hn) (hed.trans hm)
    rw [← Nat.cons_self_properDivisors hd.ne', Finset.sum_cons, Finset.sum_cons, hp] at hsum
    exact Nat.add_right_cancel hsum

theorem kzChoose (a b : ℕ) (ha : 0 < a) :
    a.multichoose b * (a+b) = (a+b).choose b * a := by
  have h := Nat.choose_mul_succ_eq (a+b-1) b
  rw [show a+b-1+1 = a+b by omega, Nat.add_sub_cancel] at h
  rw [Nat.multichoose_eq, h]

theorem kzSwap (a b d : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hda : d ∣ a) (hdb : d ∣ b) :
    kzCoeff a d b * b = kzCoeff b d a * a := by
  have hp := Nat.div_pos (Nat.le_of_dvd ha hda) hd
  have hq := Nat.div_pos (Nat.le_of_dvd hb hdb) hd
  have key : (a/d).multichoose (b/d) * (b/d) = (b/d).multichoose (a/d) * (a/d) := by
    apply Nat.eq_of_mul_eq_mul_right (add_pos hp hq)
    rw [mul_right_comm, kzChoose _ _ hp, mul_right_comm ((b/d).multichoose _),
      add_comm (a/d) (b/d), kzChoose _ _ hq, Nat.choose_symm_add]
    ring
  rw [kzCoeff, kzCoeff, ite_eq_left hdb, ite_eq_left hda]
  have hh := congrArg (fun z => z * d) key
  rw [mul_assoc, mul_assoc, Nat.div_mul_cancel hda, Nat.div_mul_cancel hdb] at hh
  exact hh

theorem kzSum (n r k : ℕ) [NeZero n] :
    n^r * (zeroSumMultisets (Fin r → ZMod n) k).ncard =
    ∑ d ∈ (Nat.gcd n k).divisors,
      (univ.filter fun χ : AddChar (Fin r → ZMod n) ℂ => orderOf χ = d).card *
      kzCoeff (n^r) d k := by
  have he := kzChar (Fin r → ZMod n) k
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at he
  have hmap : ∀ χ : AddChar (Fin r → ZMod n) ℂ, χ ∈ univ → orderOf χ ∈ n.divisors :=
    fun χ _ => Nat.mem_divisors.mpr ⟨kzOrderDvd n r χ, NeZero.ne n⟩
  rw [← he, ← sum_fiberwise_of_maps_to' hmap (fun d => kzCoeff (n^r) d k)]
  simp only [sum_const, smul_eq_mul]
  symm
  apply sum_subset
  · exact fun d hd => Nat.mem_divisors.mpr
      ⟨(Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_left _ _),NeZero.ne n⟩
  · intro d hd h'
    have hnd : ¬ d ∣ k := fun h => h' (Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd (Nat.mem_divisors.mp hd).1 h, (Nat.gcd_pos_of_pos_left k (NeZero.pos n)).ne'⟩)
    simp [kzCoeff,hnd]

theorem kzJoint (n m r : ℕ) [NeZero n] [NeZero m]
    (hc : Nat.gcd n (m^r) = Nat.gcd (n^r) m) :
    (zeroSumMultisets (Fin r → ZMod n) (m^r)).ncard =
    (zeroSumMultisets (Fin r → ZMod m) (n^r)).ncard := by
  have hn := pow_pos (NeZero.pos n) r
  have hm := pow_pos (NeZero.pos m) r
  apply Nat.eq_of_mul_eq_mul_left (mul_pos hn hm)
  rw [mul_right_comm, mul_comm (n^r) (m^r), mul_right_comm (m^r), kzSum, kzSum, hc,
    Nat.gcd_comm m (n^r), sum_mul, sum_mul]
  apply sum_congr rfl
  intro d hd
  have h := (Nat.mem_divisors.mp hd).1
  have hd' := Nat.pos_of_dvd_of_pos h (Nat.gcd_pos_of_pos_left m hn)
  have hda := h.trans (Nat.gcd_dvd_left _ _)
  have hdm := h.trans (Nat.gcd_dvd_right _ _)
  rw [← hc] at h
  have hdb := h.trans (Nat.gcd_dvd_right _ _)
  have hdn := h.trans (Nat.gcd_dvd_left _ _)
  rw [kzOrders n m r d hd' hdn hdm, mul_assoc, mul_assoc, kzSwap _ _ _ hn hm hd' hda hdb]

theorem kzBij {α β : Type*} {s : Set α} {t : Set β} (hs : s.Finite) (ht : t.Finite)
    (he : s.ncard = t.ncard) : ∃ f : s → t, Function.Bijective f := by
  let := hs.fintype
  let := ht.fintype
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at he
  exact ⟨_,(Fintype.equivOfCardEq he).bijective⟩

theorem kzCat (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ)
    (hc : Nat.Coprime k (Fintype.card G)) :
    (zeroSumMultisets G k).Finite ∧ (zeroSumMultisets G k).ncard =
      (Fintype.card G + k).choose k / (Fintype.card G + k) := by
  obtain ⟨hf,he⟩ := kzMulti G k hc
  have hp : 0 < Fintype.card G := Fintype.card_pos
  refine ⟨hf, Eq.symm (Nat.div_eq_of_eq_mul_left (by omega) ?_)⟩
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [mul_right_comm _ (_ + _) (Fintype.card G), he, kzChoose _ _ hp]

-- [REPAIR] L68 and L93: the groups are finite throughout the paper. Their cardinalities occur as lengths and step counts. The rank-zero case of L101 is included as well.
-- [REPAIR] L88-90: true means a horizontal step. The endpoint is on the diagonal by the two counts. The proved equalities before division ensure exact natural quotients.
theorem prove_claim_1 : claim_1 := by
  intro k m n hk hm hn G H _ _ _ _
  refine ⟨?_,?_,?_⟩
  · intro hc
    obtain ⟨hf,ha⟩ := kzCat G (Fintype.card H) hc.symm
    obtain ⟨hf',hb⟩ := kzCat H (Fintype.card G) hc
    obtain ⟨hd,he⟩ := kzDyck Fintype.card_pos Fintype.card_pos hc
    rw [← Nat.choose_symm_add] at ha
    rw [add_comm (Fintype.card H)] at hb
    exact ⟨kzBij hf hf' (ha.trans hb.symm), kzBij hf' hd (hb.trans he.symm),
      kzBij hf hd (ha.trans he.symm), ha.trans hb.symm, hb⟩
  · intro r
    let : NeZero n := ⟨hn.ne'⟩
    let : NeZero m := ⟨hm.ne'⟩
    intro hc
    rw [show Fintype.ofFinite (Fin r → ZMod n) = (inferInstance : Fintype (Fin r → ZMod n))
          from Subsingleton.elim _ _,
        show Fintype.ofFinite (Fin r → ZMod m) = (inferInstance : Fintype (Fin r → ZMod m))
          from Subsingleton.elim _ _]
    simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using kzJoint n m r hc
  · intro hlt hc
    obtain ⟨hf,ha⟩ := kzSub G k hc
    obtain ⟨hf',hb⟩ := kzSub G (Fintype.card G-k) ((Nat.coprime_self_sub_left hlt.le).mpr hc)
    obtain ⟨hd,he⟩ := kzDyck hk (Nat.sub_pos_of_lt hlt) ((Nat.coprime_sub_self_right hlt.le).mpr hc)
    rw [Nat.add_sub_of_le hlt.le] at he
    rw [Nat.choose_symm hlt.le] at hb
    have h := Nat.eq_of_mul_eq_mul_right Fintype.card_pos (ha.trans hb.symm)
    have h' := (Nat.div_eq_of_eq_mul_left Fintype.card_pos hb.symm).symm
    exact ⟨kzBij hf hd (h.trans (h'.trans he.symm)), kzBij hf' hd (h'.trans he.symm),
      kzBij hf hf' h, h, h'⟩

end Sub.S11084

import Mathlib
import Audit.A6032

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7901

open Audit.A6032

open Polynomial Finset UniqueFactorizationMonoid

noncomputable def monicExpansion {K : Type} [Field K] {n : ℕ} (c : Fin n → K) : K[X] :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ i.val

noncomputable def monicPool (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset K[X] := by
  classical
  exact (univ : Finset (Fin n → K)).image monicExpansion

noncomputable def irrPool (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset K[X] := by
  classical
  exact (monicPool K n).filter Irreducible

theorem expansionHigh {K : Type} [Field K] {n m : ℕ} (c : Fin n → K) (hm : n ≤ m) :
    (monicExpansion c).coeff m = if m = n then 1 else 0 := by
  rw [monicExpansion, coeff_add, coeff_X_pow, finsetSum_coeff, sum_eq_zero, add_zero]
  intro i _
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : m ≠ i.val), mul_zero]

theorem inMonicPool {K : Type} [Field K] [Fintype K] {n : ℕ} {f : K[X]} :
    f ∈ monicPool K n ↔ f.Monic ∧ f.natDegree = n := by
  classical
  constructor
  · intro hf
    obtain ⟨c,_,rfl⟩ := mem_image.mp hf
    have hh : (monicExpansion c).natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [expansionHigh c hm.le, ite_eq_right hm.ne']
    have h1 : (monicExpansion c).coeff n = 1 := by
      rw [expansionHigh c le_rfl, ite_eq_left rfl]
    exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hh h1,
      natDegree_eq_of_le_of_coeff_ne_zero hh (h1.trans_ne one_ne_zero)⟩
  · rintro ⟨hm,hd⟩
    refine mem_image.mpr ⟨fun i => f.coeff i.val, mem_univ _, ?_⟩
    have h := f.as_sum_range_C_mul_X_pow
    have hh : f.coeff n = 1 := by rw [← hd]; exact hm
    rw [hd, sum_range_succ, hh, map_one, one_mul, add_comm] at h
    rw [monicExpansion, Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X^i)]
    exact h.symm

theorem inIrrPool {K : Type} [Field K] [Fintype K] {n : ℕ} {f : K[X]} :
    f ∈ irrPool K n ↔ (f.Monic ∧ f.natDegree = n) ∧ Irreducible f := by
  classical
  rw [irrPool, mem_filter, inMonicPool]

-- X^(q^m)-X is squarefree. Its monic irreducible factors are exactly the
-- monic irreducibles whose degrees divide m.
theorem degreeSum (K : Type) [Field K] [Fintype K] (m : ℕ) (hm : 0 < m) :
    (∑ d ∈ m.divisors, d * (irrPool K d).card) = Fintype.card K ^ m := by
  classical
  let P : K[X] := X ^ (Nat.card K ^ m) - X
  have hq : 1 < Nat.card K ^ m := Nat.one_lt_pow hm.ne' Finite.one_lt_card
  have hP : P ≠ 0 := X_pow_sub_X_ne_zero hq
  have hs : P.Separable := by
    rw [separable_def]
    have hd : derivative P = -1 := by
      unfold P
      rw [derivative_sub, derivative_X_pow, Nat.card_eq_fintype_card, Nat.cast_pow,
        Nat.cast_card_eq_zero K, zero_pow hm.ne', map_zero, zero_mul, derivative_X, zero_sub]
    rw [hd]
    exact isCoprime_one_right.neg_right
  let L := normalizedFactors P
  let F := L.toFinset
  have hL : L.Nodup := (squarefree_iff_nodup_normalizedFactors hP).mp hs.squarefree
  have hf (f : K[X]) : f ∈ F ↔ Irreducible f ∧ f.Monic ∧ f.natDegree ∣ m := by
    rw [show F = (normalizedFactors P).toFinset from rfl, Multiset.mem_toFinset,
      Polynomial.mem_normalizedFactors_iff hP]
    exact and_congr_right fun hi => and_congr_right fun _ =>
      hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.symm
  have hd : ∑ f ∈ F, f.natDegree = Nat.card K ^ m := by
    have hprod : Associated L.prod P := prod_normalizedFactors hP
    have hdeg : L.prod.natDegree = P.natDegree := by
      apply le_antisymm
      · exact natDegree_le_of_dvd hprod.dvd hP
      · exact natDegree_le_of_dvd hprod.symm.dvd (hprod.ne_zero_iff.mpr hP)
    have h0 : (0:K[X]) ∉ L := by
      intro h
      exact (Polynomial.mem_normalizedFactors_iff hP |>.mp h).1.ne_zero rfl
    change (F.val.map Polynomial.natDegree).sum = _
    rw [show F.val = L by rw [show F = L.toFinset from rfl, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hL], ← natDegree_multiset_prod _ h0, hdeg]
    exact natDegree_X_pow_sub_X hq
  have hmemb (f : K[X]) (h : f ∈ F) : f.natDegree ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨((hf f).mp h).2.2, hm.ne'⟩
  rw [← Nat.card_eq_fintype_card, ← hd, ← sum_fiberwise_of_maps_to hmemb]
  apply sum_congr rfl
  intro d hd
  have he : F.filter (fun f => f.natDegree = d) = irrPool K d := by
    ext f
    rw [mem_filter, hf, inIrrPool]
    obtain ⟨hdiv,_⟩ := Nat.mem_divisors.mp hd
    constructor
    · rintro ⟨⟨hi,hmo,_⟩,he⟩
      exact ⟨⟨hmo,he⟩,hi⟩
    · rintro ⟨⟨hmo,rfl⟩,hi⟩
      exact ⟨⟨hi,hmo,hdiv⟩,rfl⟩
  rw [he]
  rw [sum_congr rfl (fun f h => ((inIrrPool.mp h).1.2)), sum_const, smul_eq_mul, mul_comm]

theorem prove_claim_1 : Audit.A6032.claim_1 := by
  intro K _ _ n hn
  classical
  let f (d : ℕ) : ℚ := (d:ℚ) * (irrPool K d).card
  let g (d : ℕ) : ℚ := (Fintype.card K:ℚ)^d
  have hs (m : ℕ) (hm : 0 < m) : ∑ d ∈ m.divisors, f d = g m := by
    unfold f g
    exact_mod_cast degreeSum K m hm
  have he := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hs n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a:ℚ)*g b)] at he
  change ((irrPool K n).card:ℚ) = 1 / n * (∑ k ∈ n.divisors,
    (ArithmeticFunction.moebius (n/k):ℚ) * g k)
  rw [he]
  have hne : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold f
  field_simp

open scoped Classical

theorem monicPoolCard (K : Type) [Field K] [Fintype K] (n : ℕ) :
    (monicPool K n).card = Fintype.card K ^ n := by
  classical
  have hc (c : Fin n → K) (i : Fin n) : (monicExpansion c).coeff i.val = c i := by
    rw [monicExpansion, coeff_add, coeff_X_pow, ite_eq_right i.isLt.ne, zero_add, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, Fin.val_inj, mul_ite, mul_one, mul_zero, sum_ite_eq,
      ite_eq_left (mem_univ _)]
  have hi : Function.Injective (monicExpansion (K := K) (n := n)) := by
    intro a b h
    funext i
    rw [← hc a i, ← hc b i, h]
  rw [monicPool, card_image_of_injective _ hi, card_univ, Fintype.card_fun, Fintype.card_fin]

noncomputable def factorCount {K : Type} [Field K] (p s : K[X]) : ℕ := by
  classical
  exact (normalizedFactors p).count s

theorem countTimes {K : Type} [Field K] {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (s : K[X]) : factorCount (p*q) s = factorCount p s + factorCount q s := by
  classical
  unfold factorCount
  rw [normalizedFactors_mul hp.ne_zero hq.ne_zero, Multiset.count_add]

theorem countPow {K : Type} [Field K] (p s : K[X]) (k : ℕ) :
    factorCount (p^k) s = k * factorCount p s := by
  classical
  unfold factorCount
  rw [normalizedFactors_pow, Multiset.count_nsmul]

theorem dvdByCount {K : Type} [Field K] {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (h : ∀ s : K[X], s.Monic → Irreducible s → factorCount p s ≤ factorCount q s) : p ∣ q := by
  classical
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hp.ne_zero hq.ne_zero, Multiset.le_iff_count]
  intro s
  by_cases hs : s ∈ normalizedFactors p
  · obtain ⟨hi,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff hp.ne_zero).mp hs
    exact h s hm hi
  · rw [Multiset.count_eq_zero.mpr hs]
    exact Nat.zero_le _

theorem eqByCount {K : Type} [Field K] {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (h : ∀ s : K[X], s.Monic → Irreducible s → factorCount p s = factorCount q s) : p = q := by
  apply eq_of_monic_of_associated hp hq
  exact associated_of_dvd_dvd
    (dvdByCount hp hq (fun s hm hi => (h s hm hi).le))
    (dvdByCount hq hp (fun s hm hi => (h s hm hi).ge))

theorem prescribedFactors {K : Type} [Field K] (D : Finset K[X]) (a : K[X] → ℕ)
    (hd : ∀ s ∈ D, s.Monic ∧ Irreducible s) :
    ∃ p : K[X], p.Monic ∧ ∀ s, factorCount p s = if s ∈ D then a s else 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨1,monic_one,fun s => by simp [factorCount, normalizedFactors_one]⟩
  | @insert t D ht ih =>
    obtain ⟨p,hp,hc⟩ := ih (fun s hs => hd s (mem_insert_of_mem hs))
    obtain ⟨hm,hi⟩ := hd t (mem_insert_self _ _)
    refine ⟨t^(a t)*p, (hm.pow _).mul hp, ?_⟩
    intro s
    rw [countTimes (hm.pow _) hp, countPow, hc]
    have he : factorCount t s = if s = t then 1 else 0 := by
      rw [factorCount, normalizedFactors_irreducible hi, hm.normalize_eq_self]
      simp [Multiset.count_singleton]
    rw [he]
    by_cases h : s = t
    · subst s
      simp [ht]
    · simp [h]

theorem factorsBelow {K : Type} [Field K] {q : K[X]} (hq : q.Monic) (a : K[X] → ℕ)
    (ha : ∀ s : K[X], a s ≤ factorCount q s) :
    ∃ p : K[X], p.Monic ∧ ∀ s : K[X], factorCount p s = a s := by
  classical
  let D := (normalizedFactors q).toFinset
  have hd (s : K[X]) (hs : s ∈ D) : s.Monic ∧ Irreducible s := by
    obtain ⟨hi,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff hq.ne_zero).mp
      (Multiset.mem_toFinset.mp hs)
    exact ⟨hm,hi⟩
  obtain ⟨p,hp,hc⟩ := prescribedFactors D a hd
  refine ⟨p,hp,?_⟩
  intro s
  rw [hc]
  split
  · rfl
  · next hs =>
    symm
    apply Nat.eq_zero_of_le_zero
    exact (ha s).trans (Multiset.count_eq_zero.mpr (fun h => hs (Multiset.mem_toFinset.mpr h))).le

def lowDeg {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ) :=
  univ.inf' ⟨⟨0,hd⟩,mem_univ _⟩ n

theorem lowLe {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ) (i : Fin d) : lowDeg hd n ≤ n i :=
  inf'_le n (mem_univ i)

theorem leLow {d k : ℕ} {hd : 0 < d} {n : Fin d → ℕ} (h : ∀ i, k ≤ n i) :
    k ≤ lowDeg hd n := le_inf' _ _ (fun i _ => h i)

theorem lowAt {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ) : ∃ i, lowDeg hd n = n i := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' (s := univ) ⟨⟨0,hd⟩,mem_univ _⟩ n
  exact ⟨i,hi⟩

theorem lowSub {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ) (k : ℕ) :
    lowDeg hd (fun i => n i - k) = lowDeg hd n - k := by
  obtain ⟨i,hi⟩ := lowAt hd n
  exact le_antisymm ((lowLe hd (fun i => n i - k) i).trans (by rw [hi]))
    (leLow (fun j => Nat.sub_le_sub_right (lowLe hd n j) k))

theorem sumShift {d k : ℕ} {hd : 0 < d} {n : Fin d → ℕ} (h : k ≤ lowDeg hd n) :
    (∑ i, (n i - k)) + k*d = ∑ i, n i := by
  rw [show k*d = ∑ _ : Fin d, k by simp [mul_comm], ← sum_add_distrib]
  exact sum_congr rfl fun i _ => Nat.sub_add_cancel (h.trans (lowLe hd n i))

noncomputable def tuplePool (K : Type) [Field K] [Fintype K] {d : ℕ} (n : Fin d → ℕ) :=
  Fintype.piFinset (fun i => monicPool K (n i))

theorem tupleMem {K : Type} [Field K] [Fintype K] {d : ℕ} {n : Fin d → ℕ}
    {f : Fin d → K[X]} :
    f ∈ tuplePool K n ↔ ∀ i, (f i).Monic ∧ (f i).natDegree = n i := by
  rw [tuplePool, Fintype.mem_piFinset]
  simp only [inMonicPool]

theorem tupleCard (K : Type) [Field K] [Fintype K] {d : ℕ} (n : Fin d → ℕ) :
    (tuplePool K n).card = Fintype.card K ^ (∑ i, n i) := by
  rw [tuplePool, Fintype.card_piFinset]
  simp_rw [monicPoolCard]
  exact prod_pow_eq_pow_sum _ _ _

noncomputable def commonVal {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    (f : Fin d → K[X]) (s : K[X]) := lowDeg hd (fun i => factorCount (f i) s)

noncomputable def freeTuples (K : Type) [Field K] [Fintype K] {d : ℕ} (hd : 0 < d) (r : ℕ)
    (n : Fin d → ℕ) := (tuplePool K n).filter (fun f =>
      ∀ s : K[X], s.Monic → Irreducible s → commonVal hd f s < r)

noncomputable def congrTuples (K : Type) [Field K] [Fintype K] {d : ℕ} (hd : 0 < d) (r m : ℕ)
    (n : Fin d → ℕ) := (tuplePool K n).filter (fun f =>
      ∀ s : K[X], s.Monic → Irreducible s → commonVal hd f s % m < r)

theorem commonProduct {K : Type} [Field K] {d : ℕ} (hd : 0 < d) {f : Fin d → K[X]}
    {h : K[X]} (hf : ∀ i, (f i).Monic) (hh : h.Monic) (m : ℕ) (s : K[X]) :
    commonVal hd (fun i => h^m*f i) s = m*factorCount h s + commonVal hd f s := by
  unfold commonVal
  simp_rw [countTimes (hh.pow m) (hf _), countPow]
  obtain ⟨i,hi⟩ := lowAt hd (fun i => factorCount (f i) s)
  apply le_antisymm
  · refine (lowLe hd _ i).trans ?_
    rw [hi]
  · apply leLow
    intro j
    exact Nat.add_le_add_left (lowLe hd (fun i => factorCount (f i) s) j) _

theorem splitCommon {K : Type} [Field K] {d m : ℕ} (hd : 0 < d) (f : Fin d → K[X])
    (hf : ∀ i, (f i).Monic) :
    ∃ (h : K[X]) (g : Fin d → K[X]), h.Monic ∧ (∀ i, (g i).Monic) ∧
      f = (fun i => h^m*g i) ∧ ∀ s, commonVal hd g s = commonVal hd f s % m := by
  obtain ⟨h,hh,hv⟩ := factorsBelow (hf ⟨0,hd⟩) (fun s => commonVal hd f s / m)
    (fun s => (Nat.div_le_self _ _).trans (lowLe hd (fun i => factorCount (f i) s) ⟨0,hd⟩))
  have hdiv (i : Fin d) : h^m ∣ f i := by
    apply dvdByCount (hh.pow m) (hf i)
    intro s _ _
    rw [countPow, hv]
    exact (Nat.mul_div_le (commonVal hd f s) m).trans (lowLe hd (fun j => factorCount (f j) s) i)
  choose g hg using hdiv
  have hgm (i : Fin d) : (g i).Monic :=
    (hh.pow m).of_mul_monic_left ((hg i) ▸ hf i)
  have he : f = fun i => h^m*g i := funext hg
  refine ⟨h,g,hh,hgm,he,?_⟩
  intro s
  have hx := commonProduct hd hgm hh m s
  rw [← he,hv] at hx
  exact Nat.add_left_cancel (hx.symm.trans (Nat.div_add_mod (commonVal hd f s) m).symm)

theorem uniqueCommon {K : Type} [Field K] {d m r : ℕ} (hd : 0 < d)
    (hm : 0 < m) (hr : r ≤ m) {f g : Fin d → K[X]} {h k : K[X]}
    (hf : ∀ i, (f i).Monic) (hg : ∀ i, (g i).Monic) (hh : h.Monic) (hk : k.Monic)
    (hf' : ∀ s : K[X], s.Monic → Irreducible s → commonVal hd f s < r)
    (hg' : ∀ s : K[X], s.Monic → Irreducible s → commonVal hd g s < r)
    (he : (fun i => h^m*f i) = (fun i => k^m*g i)) : h = k ∧ f = g := by
  have hhk : h = k := by
    apply eqByCount hh hk
    intro s hmo hir
    have hv := congrArg (fun v => commonVal hd v s / m) he
    rw [commonProduct hd hf hh, commonProduct hd hg hk, Nat.mul_add_div hm, Nat.mul_add_div hm,
      Nat.div_eq_of_lt ((hf' s hmo hir).trans_le hr), Nat.div_eq_of_lt ((hg' s hmo hir).trans_le hr),
      Nat.add_zero, Nat.add_zero] at hv
    exact hv
  subst k
  exact ⟨rfl, funext fun i => mul_left_cancel₀ (hh.pow m).ne_zero (congrFun he i)⟩

theorem tupleDecomp (K : Type) [Field K] [Fintype K] {d r m : ℕ} (hd : 0 < d)
    (hm : 0 < m) (hr : r ≤ m) (n : Fin d → ℕ) :
    (congrTuples K hd r m n).card =
      ∑ k ∈ range (lowDeg hd n / m + 1),
        Fintype.card K ^ k * (freeTuples K hd r (fun i => n i - m*k)).card := by
  let D (k : ℕ) := monicPool K k ×ˢ freeTuples K hd r (fun i => n i - m*k)
  have hcard (k : ℕ) : (D k).card =
      Fintype.card K ^ k * (freeTuples K hd r (fun i => n i - m*k)).card := by
    unfold D
    rw [card_product, monicPoolCard]
  simp_rw [← hcard]
  rw [← card_sigma]
  symm
  apply card_bij (fun z _ i => z.2.1^m * z.2.2 i)
  · rintro ⟨k,h,g⟩ hz
    obtain ⟨hk,hp⟩ := mem_sigma.mp hz
    obtain ⟨hh,hg⟩ := mem_product.mp hp
    obtain ⟨hh,he⟩ := inMonicPool.mp hh
    obtain ⟨hgm,hfree⟩ := mem_filter.mp hg
    have hgd := tupleMem.mp hgm
    have hkle : m*k ≤ lowDeg hd n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hm).mp (Nat.le_of_lt_succ (mem_range.mp hk))
    apply mem_filter.mpr
    constructor
    · apply tupleMem.mpr
      intro i
      refine ⟨(hh.pow _).mul (hgd i).1, ?_⟩
      rw [natDegree_mul (hh.pow m).ne_zero (hgd i).1.ne_zero, natDegree_pow, he, (hgd i).2]
      exact Nat.add_sub_of_le (hkle.trans (lowLe hd n i))
    · intro s hs hi
      rw [commonProduct hd (fun i => (hgd i).1) hh, Nat.mul_add_mod,
        Nat.mod_eq_of_lt ((hfree s hs hi).trans_le hr)]
      exact hfree s hs hi
  · rintro ⟨k,h,f⟩ hz ⟨l,t,g⟩ hw he
    obtain ⟨hh,hf⟩ := mem_product.mp (mem_sigma.mp hz).2
    obtain ⟨ht,hg⟩ := mem_product.mp (mem_sigma.mp hw).2
    obtain ⟨hh,hhk⟩ := inMonicPool.mp hh
    obtain ⟨ht,htl⟩ := inMonicPool.mp ht
    obtain ⟨hfm,hf'⟩ := mem_filter.mp hf
    obtain ⟨hgm,hg'⟩ := mem_filter.mp hg
    obtain ⟨e1,e2⟩ := uniqueCommon hd hm hr (fun i => (tupleMem.mp hfm i).1)
      (fun i => (tupleMem.mp hgm i).1) hh ht hf' hg' he
    have e3 : k = l := hhk.symm.trans ((congrArg Polynomial.natDegree e1).trans htl)
    change h = t at e1
    change f = g at e2
    subst t g l
    rfl
  · intro f hf
    obtain ⟨hfm,hfr⟩ := mem_filter.mp hf
    have hfd := tupleMem.mp hfm
    obtain ⟨h,g,hh,hg,he,hv⟩ := splitCommon (m := m) hd f (fun i => (hfd i).1)
    have hnk (i : Fin d) : n i = m*h.natDegree + (g i).natDegree := by
      rw [← (hfd i).2, he, natDegree_mul (hh.pow m).ne_zero (hg i).ne_zero, natDegree_pow]
    refine ⟨⟨h.natDegree,h,g⟩, mem_sigma.mpr ⟨?_, mem_product.mpr
      ⟨inMonicPool.mpr ⟨hh,rfl⟩, mem_filter.mpr ⟨?_,?_⟩⟩⟩,he.symm⟩
    · apply mem_range.mpr
      apply Nat.lt_succ_of_le
      rw [Nat.le_div_iff_mul_le hm, mul_comm]
      exact leLow (fun i => by rw [hnk]; exact Nat.le_add_right _ _)
    · apply tupleMem.mpr
      exact fun i => ⟨hg i, by rw [hnk i, Nat.add_sub_cancel_left]⟩
    · intro s hs hi
      rw [hv]
      exact hfr s hs hi

theorem splitAll (K : Type) [Field K] [Fintype K] {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (n : Fin d → ℕ) :
    ∑ k ∈ range (lowDeg hd n / m + 1),
      Fintype.card K ^ k * (freeTuples K hd m (fun i => n i - m*k)).card =
      Fintype.card K ^ (∑ i, n i) := by
  rw [← tupleDecomp K hd hm le_rfl n, congrTuples, filter_true_of_mem]
  · exact tupleCard K n
  · exact fun _ _ _ _ _ => Nat.mod_lt _ hm

theorem freeCount (K : Type) [Field K] [Fintype K] {d r : ℕ} (hd : 0 < d)
    (hr : 0 < r) (n : Fin d → ℕ) :
    (freeTuples K hd r n).card = if lowDeg hd n ≥ r then
      Fintype.card K ^ (∑ i, n i) - Fintype.card K ^ ((∑ i, n i)+1-r*d)
      else Fintype.card K ^ (∑ i, n i) := by
  have hs := splitAll K hd hr n
  rw [sum_range_succ', pow_zero, one_mul] at hs
  simp only [mul_zero, Nat.sub_zero] at hs
  split
  · next h =>
    have he := splitAll K hd hr (fun i => n i - r)
    have hl := Nat.add_div_right (lowDeg hd n - r) hr
    rw [Nat.sub_add_cancel h] at hl
    rw [lowSub, ← hl] at he
    have ht := congrArg (fun z => Fintype.card K * z) he
    rw [mul_sum, ← pow_succ'] at ht
    have hc := sumShift h
    rw [show (∑ i, n i) + 1 - r*d = (∑ i, (n i - r)) + 1 by omega, ← ht]
    have hsub (k : ℕ) (i : Fin d) : n i - r*(k+1) = n i - r - r*k := by
      rw [Nat.mul_succ, add_comm, Nat.sub_sub]
    simp_rw [pow_succ' (Fintype.card K), mul_assoc, hsub] at hs
    exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact hs)
  · next h =>
    rw [Nat.div_eq_of_lt (lt_of_not_ge h), sum_range_zero, zero_add] at hs
    exact hs

theorem prove_claim_2 : Audit.A6032.claim_2 := by
  intro K _ _ d r hd n hr
  exact freeCount K hd hr n

noncomputable def freePolys (K : Type) [Field K] [Fintype K] (r n : ℕ) :=
  (monicPool K n).filter (fun p => ∀ s : K[X], s.Monic → Irreducible s → factorCount p s < r)

theorem singleVal {K : Type} [Field K] (f : Fin 1 → K[X]) (s : K[X]) :
    commonVal one_pos f s = factorCount (f 0) s := by
  obtain ⟨i,hi⟩ := lowAt one_pos (fun j => factorCount (f j) s)
  rw [Subsingleton.elim i 0] at hi
  exact hi

theorem singleFree (K : Type) [Field K] [Fintype K] {r : ℕ} (hr : 0 < r) (n : ℕ) :
    (freePolys K r n).card =
      if n ≥ r then Fintype.card K ^ n - Fintype.card K ^ (n+1-r) else Fintype.card K ^ n := by
  have he : (freeTuples K one_pos r (fun _ : Fin 1 => n)).card = (freePolys K r n).card := by
    apply card_bij (fun f _ => f 0)
    · intro f hf
      obtain ⟨h1,h2⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp h1 0, fun s hs hi =>
        (singleVal f s) ▸ h2 s hs hi⟩
    · intro f _ g _ h
      exact funext fun i => by rw [Subsingleton.elim i 0]; exact h
    · intro f hf
      obtain ⟨h1,h2⟩ := mem_filter.mp hf
      refine ⟨fun _ => f, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => h1), ?_⟩,rfl⟩
      intro s hs hi
      rw [singleVal]
      exact h2 s hs hi
  rw [← he, freeCount K one_pos hr]
  have hl : lowDeg one_pos (fun _ : Fin 1 => n) = n := by
    obtain ⟨_,hh⟩ := lowAt one_pos (fun _ : Fin 1 => n)
    exact hh
  simp [hl]

theorem prove_claim_3 : Audit.A6032.claim_3 := by
  intro K _ _ r n hr
  exact singleFree K hr n

def blockSize (q : ℚ) {d : ℕ} (n : Fin d → ℕ) (m k : ℕ) :=
  q ^ k * q ^ (∑ i, (n i - m*k))

theorem blockSum {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (n : Fin d → ℕ)
    (q : ℚ) (hq : q ≠ 0) :
    ∑ k ∈ range (lowDeg hd n / m + 1), blockSize q n m k =
      q^(∑ i, n i) * ∑ k ∈ range (lowDeg hd n / m + 1), q^((k:ℤ)*(1-(m:ℤ)*d)) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have h : m*k ≤ lowDeg hd n := by
    rw [mul_comm, ← Nat.le_div_iff_mul_le hm]
    exact Nat.le_of_lt_succ (mem_range.mp hk)
  have he := congrArg (Nat.cast : ℕ → ℤ) (sumShift h)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at he
  rw [blockSize, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq, ← zpow_add₀ hq]
  congr 1
  linear_combination he

theorem freeBlock (K : Type) [Field K] [Fintype K] {d r : ℕ} (hd : 0 < d)
    (hr : 0 < r) (n : Fin d → ℕ) (m k : ℕ) :
    (Fintype.card K:ℚ)^k * (freeTuples K hd r (fun i => n i - m*k)).card =
      blockSize (Fintype.card K) n m k -
        if r ≤ lowDeg hd n - m*k then
          (Fintype.card K:ℚ) * blockSize (Fintype.card K) (fun i => n i - r) m k else 0 := by
  rw [freeCount K hd hr, lowSub]
  by_cases h : r ≤ lowDeg hd n - m*k
  · rw [ite_eq_left h, ite_eq_left h]
    have hr' : r ≤ lowDeg hd (fun i => n i - m*k) := by rwa [lowSub]
    have hs := sumShift hr'
    have h1 : 1 ≤ r*d := Nat.mul_pos hr hd
    have hq := Fintype.card_pos (α := K)
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq (by omega)), Nat.cast_pow, Nat.cast_pow]
    have he : (∑ i, (n i - m*k)) + 1 - r*d = (∑ i, (n i - r - m*k)) + 1 := by
      have hu (i : Fin d) : n i - r - m*k = n i - m*k - r := by omega
      simp_rw [hu]
      omega
    rw [he, pow_succ, blockSize, blockSize]
    ring
  · rw [ite_eq_right h, ite_eq_right h, sub_zero, Nat.cast_pow]
    rfl

theorem retainedRange {L m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    (range (L/m+1)).filter (fun k => r ≤ L - m*k) =
      if L < r then ∅ else range ((L-r)/m+1) := by
  ext k
  split
  · simp
    omega
  · simp only [mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hm,
      mul_comm k m]
    omega

theorem residueFormula (K : Type) [Field K] [Fintype K] {d m r : ℕ} (hd : 0 < d)
    (hr : 0 < r) (hrm : r < m) (n : Fin d → ℕ) :
    let q := (Fintype.card K:ℚ)
    let N := ∑ i, n i
    let L := lowDeg hd n
    ((congrTuples K hd r m n).card : ℚ) =
      if L < r then q ^ N * ∑ k ∈ range (L/m+1), q ^ ((k:ℤ)*(1-(m:ℤ)*d))
      else q ^ N * ∑ k ∈ range (L/m+1), q ^ ((k:ℤ)*(1-(m:ℤ)*d)) -
        q ^ ((N:ℤ)-(r:ℤ)*d+1) * ∑ k ∈ range ((L-r)/m+1), q ^ ((k:ℤ)*(1-(m:ℤ)*d)) := by
  have hm := hr.trans hrm
  have hq : (Fintype.card K:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  dsimp only
  rw [tupleDecomp K hd hm hrm.le, Nat.cast_sum]
  simp_rw [Nat.cast_mul, Nat.cast_pow, freeBlock K hd hr]
  rw [sum_sub_distrib, blockSum hd hm n _ hq, ← sum_filter, retainedRange hm hr]
  split
  · simp
  · next h =>
    have he := blockSum hd hm (fun i => n i - r) _ hq
    rw [lowSub] at he
    rw [← mul_sum, he, ← mul_assoc]
    have hs := congrArg (Nat.cast : ℕ → ℤ) (sumShift (le_of_not_gt h))
    rw [Nat.cast_add, Nat.cast_mul] at hs
    rw [show ((∑ i, n i:ℕ):ℤ) - (r:ℤ)*d + 1 = 1 + ((∑ i, (n i-r):ℕ):ℤ) by omega,
      zpow_add₀ hq, zpow_one, zpow_natCast]

theorem prove_claim_4 : Audit.A6032.claim_4 := by
  intro K _ _ d r m hd n hr hm
  exact residueFormula K hd hr hm n

def allowedPowers {K : Type} [Field K] (a b : ℕ) (f : K[X]) :=
  ∀ s : K[X], s.Monic → Irreducible s → ∃ i j : ℕ, factorCount f s = a*i+b*j

-- Use the canonical expression of an allowed multiplicity as a*i+b*j
-- with the first exponent smaller than b.
theorem splitAllowed {K : Type} [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {f : K[X]} (hf : f.Monic) (h : allowedPowers a b f) :
    ∃ u v : K[X], u.Monic ∧ v.Monic ∧ f = u^a*v^b ∧
      ∀ s : K[X], s.Monic → Irreducible s → factorCount u s < b := by
  have hs (s : K[X]) : ∃ i j : ℕ, factorCount f s = a*i+b*j ∧ i < b := by
    by_cases he : factorCount f s = 0
    · exact ⟨0,0,by simp [he],hb⟩
    have hm : s ∈ normalizedFactors f := Multiset.count_pos.mp (Nat.pos_of_ne_zero he)
    obtain ⟨hi,hm',_⟩ := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp hm
    obtain ⟨i,j,hij⟩ := h s hm' hi
    refine ⟨i%b, j+a*(i/b), ?_, Nat.mod_lt _ hb⟩
    rw [hij]
    calc
      _ = a*(i%b + b*(i/b)) + b*j := by rw [Nat.mod_add_div]
      _ = _ := by ring
  choose t w hw using hs
  obtain ⟨u,hu,hu'⟩ := factorsBelow hf t (fun s => by
    rw [(hw s).1]
    exact (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_add_right _ _))
  obtain ⟨v,hv,hv'⟩ := factorsBelow hf w (fun s => by
    rw [(hw s).1]
    exact (Nat.le_mul_of_pos_left _ hb).trans (Nat.le_add_left _ _))
  refine ⟨u,v,hu,hv,eqByCount hf ((hu.pow a).mul (hv.pow b)) ?_, ?_⟩
  · intro s _ _
    rw [countTimes (hu.pow a) (hv.pow b), countPow, countPow, hu', hv']
    exact (hw s).1
  · intro s _ _
    rw [hu']
    exact (hw s).2

theorem uniqueAllowed {K : Type} [Field K] {a b : ℕ} (hc : Nat.Coprime a b) (hb : 0 < b)
    {u v f g : K[X]} (hu : u.Monic) (hv : v.Monic) (hf : f.Monic) (hg : g.Monic)
    (hu' : ∀ s : K[X], s.Monic → Irreducible s → factorCount u s < b)
    (hf' : ∀ s : K[X], s.Monic → Irreducible s → factorCount f s < b)
    (he : u^a*v^b = f^a*g^b) : u = f ∧ v = g := by
  have hvv (s : K[X]) :
      a*factorCount u s+b*factorCount v s = a*factorCount f s+b*factorCount g s := by
    have ht := congrArg (fun w => factorCount w s) he
    rw [countTimes (hu.pow _) (hv.pow _), countTimes (hf.pow _) (hg.pow _),
      countPow, countPow, countPow, countPow] at ht
    exact ht
  have h1 : u = f := by
    apply eqByCount hu hf
    intro s hm hi
    apply Nat.ModEq.eq_of_lt_of_lt _ (hu' s hm hi) (hf' s hm hi)
    apply Nat.ModEq.cancel_left_of_coprime hc.symm
    have hmod := congrArg (fun k => k%b) (hvv s)
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod
    exact hmod
  subst f
  exact ⟨rfl,eqByCount hv hg fun s _ _ => Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel (hvv s))⟩

def degreePairs (a b n : ℕ) :=
  (range (n+1) ×ˢ range (n+1)).filter (fun ij => a*ij.1+b*ij.2 = n)

theorem pairMem {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ × ℕ) :
    p ∈ degreePairs a b n ↔ a*p.1+b*p.2 = n := by
  rw [degreePairs, mem_filter, mem_product, mem_range, mem_range]
  have h1 := Nat.le_mul_of_pos_left p.1 ha
  have h2 := Nat.le_mul_of_pos_left p.2 hb
  omega

noncomputable def allowedPool (K : Type) [Field K] [Fintype K] (a b n : ℕ) :=
  (monicPool K n).filter (allowedPowers a b)

theorem countAllowed (K : Type) [Field K] [Fintype K] {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hc : a.Coprime b) (n : ℕ) :
    (allowedPool K a b n).card = ∑ ij ∈ degreePairs a b n,
      (freePolys K b ij.1).card * Fintype.card K ^ ij.2 := by
  let D (ij : ℕ × ℕ) := freePolys K b ij.1 ×ˢ monicPool K ij.2
  have hd (ij : ℕ × ℕ) : (D ij).card = (freePolys K b ij.1).card * Fintype.card K ^ ij.2 := by
    unfold D
    rw [card_product, monicPoolCard]
  simp_rw [← hd]
  rw [← card_sigma]
  symm
  apply card_bij (fun z _ => z.2.1^a * z.2.2^b)
  · rintro ⟨p,u,v⟩ hz
    obtain ⟨hp,ht⟩ := mem_sigma.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp ht
    obtain ⟨hum,hud⟩ := inMonicPool.mp (mem_filter.mp hu).1
    obtain ⟨hvm,hvd⟩ := inMonicPool.mp hv
    refine mem_filter.mpr ⟨inMonicPool.mpr ⟨(hum.pow _).mul (hvm.pow _), ?_⟩, ?_⟩
    · rw [natDegree_mul (hum.pow _).ne_zero (hvm.pow _).ne_zero, natDegree_pow, natDegree_pow,
        hud,hvd]
      exact (pairMem ha hb p).mp hp
    · intro s _ _
      rw [countTimes (hum.pow _) (hvm.pow _), countPow, countPow]
      exact ⟨_,_,rfl⟩
  · rintro ⟨p,u,v⟩ hz ⟨t,f,g⟩ hw he
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_sigma.mp hz).2
    obtain ⟨hf,hg⟩ := mem_product.mp (mem_sigma.mp hw).2
    obtain ⟨hum,hud⟩ := inMonicPool.mp (mem_filter.mp hu).1
    obtain ⟨hvm,hvd⟩ := inMonicPool.mp hv
    obtain ⟨hfm,hfd⟩ := inMonicPool.mp (mem_filter.mp hf).1
    obtain ⟨hgm,hgd⟩ := inMonicPool.mp hg
    obtain ⟨e1,e2⟩ := uniqueAllowed hc hb hum hvm hfm hgm (mem_filter.mp hu).2 (mem_filter.mp hf).2 he
    have e3 : p = t := Prod.ext
      (hud.symm.trans ((congrArg Polynomial.natDegree e1).trans hfd))
      (hvd.symm.trans ((congrArg Polynomial.natDegree e2).trans hgd))
    change u = f at e1
    change v = g at e2
    subst f g t
    rfl
  · intro f hf
    obtain ⟨h1,h2⟩ := mem_filter.mp hf
    obtain ⟨hm,hdg⟩ := inMonicPool.mp h1
    obtain ⟨u,v,hu,hv,he,hfree⟩ := splitAllowed ha hb hm h2
    rw [he, natDegree_mul (hu.pow _).ne_zero (hv.pow _).ne_zero,
      natDegree_pow, natDegree_pow] at hdg
    refine ⟨⟨(u.natDegree,v.natDegree),u,v⟩,mem_sigma.mpr ⟨(pairMem ha hb _).mpr hdg,
      mem_product.mpr ⟨mem_filter.mpr ⟨inMonicPool.mpr ⟨hu,rfl⟩,hfree⟩,
        inMonicPool.mpr ⟨hv,rfl⟩⟩⟩,he.symm⟩

theorem correctionPairs {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (q : ℤ) :
    ∑ p ∈ (degreePairs a b n).filter (fun p => b ≤ p.1), q^(p.1-b+p.2+1) =
      if a*b ≤ n then ∑ p ∈ degreePairs a b (n-a*b), q^(p.1+p.2+1) else 0 := by
  split
  · next hn =>
    symm
    apply sum_bij (fun p _ => (p.1+b,p.2))
    · intro p hp
      rw [pairMem ha hb] at hp
      rw [mem_filter, pairMem ha hb]
      change a*(p.1+b)+b*p.2 = n ∧ b ≤ p.1+b
      rw [mul_add]
      omega
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ he
      simpa using he
    · rintro ⟨i,j⟩ hp
      rw [mem_filter, pairMem ha hb] at hp
      change a*i+b*j=n ∧ b ≤ i at hp
      refine ⟨(i-b,j), (pairMem ha hb _).mpr ?_, ?_⟩
      · change a*(i-b)+b*j=n-a*b
        rw [Nat.mul_sub]
        have hle := Nat.mul_le_mul_left a hp.2
        omega
      · simp [Nat.sub_add_cancel hp.2]
    · intro p _
      simp
  · next hn =>
    apply sum_eq_zero
    intro p hp
    rw [mem_filter, pairMem ha hb] at hp
    exact (hn ((Nat.mul_le_mul_left a hp.2).trans (hp.1 ▸ Nat.le_add_right _ _))).elim

theorem allowedFormula (K : Type) [Field K] [Fintype K] {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hc : a.Coprime b) (n : ℕ) :
    ((allowedPool K a b n).card:ℤ) =
      (∑ p ∈ degreePairs a b n, (Fintype.card K:ℤ)^(p.1+p.2)) -
      if a*b ≤ n then ∑ p ∈ degreePairs a b (n-a*b), (Fintype.card K:ℤ)^(p.1+p.2+1) else 0 := by
  rw [countAllowed K ha hb hc, Nat.cast_sum, ← correctionPairs ha hb, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [Nat.cast_mul, singleFree K hb]
  by_cases h : b ≤ p.1
  · rw [ite_eq_left h, ite_eq_left h,
      Nat.cast_sub (Nat.pow_le_pow_right (Fintype.card_pos (α := K)) (by omega)), Nat.cast_pow,
      Nat.cast_pow, Nat.cast_pow, sub_mul, ← pow_add, ← pow_add,
      show p.1+1-b+p.2 = p.1-b+p.2+1 by omega]
  · rw [ite_eq_right h, ite_eq_right h, sub_zero, Nat.cast_pow, Nat.cast_pow, pow_add]

theorem prove_claim_5 : Audit.A6032.claim_5 := by
  intro K _ _ a b n ha hb hc
  exact allowedFormula K ha hb hc n

theorem twoThree (k : ℕ) : k ≠ 1 ↔ ∃ i j : ℕ, k = 2*i+3*j := by
  constructor
  · intro h
    by_cases he : 2 ∣ k
    · exact ⟨k/2,0,by omega⟩
    · exact ⟨(k-3)/2,1,by omega⟩
  · rintro ⟨i,j,he⟩
    omega

theorem twoThreeSum (n h : ℕ) (q : ℤ) :
    (∑ p ∈ degreePairs 2 3 n, q^(p.1+p.2+h)) =
      ∑ k ∈ Ico ((n+2)/3+h) (n/2+1+h), q^k := by
  apply sum_bij (fun p _ => p.1+p.2+h)
  · intro p hp
    rw [pairMem (by decide) (by decide)] at hp
    rw [mem_Ico]
    omega
  · intro p hp t ht he
    rw [pairMem (by decide) (by decide)] at hp ht
    exact Prod.ext (by omega) (by omega)
  · intro k hk
    rw [mem_Ico] at hk
    refine ⟨(3*(k-h)-n,n-2*(k-h)),?_,?_⟩
    · rw [pairMem (by decide) (by decide)]
      dsimp only
      omega
    · dsimp only
      omega
  · intro _ _
    rfl

theorem powerfulSum (n : ℕ) (hn : 1 < n) (q : ℤ) :
    (∑ p ∈ degreePairs 2 3 n, q^(p.1+p.2)) -
      (if 2*3 ≤ n then ∑ p ∈ degreePairs 2 3 (n-2*3), q^(p.1+p.2+1) else 0) =
      q^(n/2) + q^(n/2-1) - q^((n-1)/3) := by
  have he := twoThreeSum n 0 q
  simp only [Nat.add_zero] at he
  rw [he]
  split
  · next h =>
    rw [twoThreeSum,
      show (n-2*3+2)/3+1 = (n-1)/3 by omega, show (n-2*3)/2+1+1 = n/2-1 by omega,
      show (n+2)/3 = (n-1)/3+1 by omega,
      sum_Ico_eq_sub _ (by omega), sum_Ico_eq_sub _ (by omega),
      sum_range_succ _ (n/2), sum_range_succ _ ((n-1)/3)]
    have hh := sum_range_succ (fun k => q^k) (n/2-1)
    rw [show n/2-1+1 = n/2 by omega] at hh
    rw [hh]
    ring
  · next h =>
    rw [show (n+2)/3 = n/2 by omega, show (n-1)/3 = n/2-1 by omega,
      sum_Ico_eq_sub _ (by omega), sum_range_succ]
    ring

theorem prove_claim_6 : Audit.A6032.claim_6 := by
  intro K _ _ n hn
  have he : (monicPool K n).filter (fun f =>
      ∀ s : K[X], s.Monic → Irreducible s → factorCount f s ≠ 1) = allowedPool K 2 3 n := by
    ext f
    simp only [mem_filter, allowedPool, allowedPowers, twoThree]
  have h := allowedFormula K (a := 2) (b := 3) (by decide) (by decide) (by decide) n
  rw [← he] at h
  exact h.trans (powerfulSum n hn _)

end Sub.S7901

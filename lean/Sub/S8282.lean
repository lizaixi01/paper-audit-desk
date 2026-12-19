import Mathlib
import Audit.A6049

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8282

open Audit.A6049

open Finset Real
open scoped Classical

variable {n k m s : ℕ}

-- The progression predicate on [n], with values
-- represented by one-based integers as in the audit statement.
private def progression (k : ℕ) (R : Finset (Fin n)) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ t : Fin n, t ∈ R ↔ ∃ j < k, t.val+1 = a+d*j

private noncomputable def fam {n : ℕ} (P : Finset (Fin n) → Prop)
    (U : Finset (Fin n)) (k : ℕ) := (U.powersetCard k).filter P

private def clean (k : ℕ) (U : Finset (Fin n)) : Prop :=
  fam (progression k) U k = ∅

private lemma parameter_bound {R : Finset (Fin n)} (hk : 2 ≤ R.card) {a d : ℕ}
    (h : ∀ t ∈ R, ∃ j, t.val+1 = a + d*j) : a < n ∧ d < n := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨v,hv,hne⟩ : ∃ v ∈ R, v ≠ u := by
    by_contra! he
    have : R.card ≤ 1 := card_le_one.mpr fun i hi j hj => (he i hi).trans (he j hj).symm
    omega
  obtain ⟨i,hi⟩ := h u hu
  obtain ⟨j,hj⟩ := h v hv
  have h1 : d*i = 0 ∨ d ≤ d*i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · exact .inr (Nat.le_mul_of_pos_right d hi)
  have h2 : d*j = 0 ∨ d ≤ d*j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exact .inr (Nat.le_mul_of_pos_right d hj)
  omega

private lemma ap_count (n : ℕ) (hk : 2 ≤ k) :
    (fam (progression k) (univ : Finset (Fin n)) k).card ≤ n^2 := by
  let f (p : ℕ × ℕ) := univ.filter (fun t : Fin n => ∃ j < k, t.val+1 = p.1+p.2*j)
  have hs : fam (progression k) (univ : Finset (Fin n)) k ⊆
      (range n ×ˢ range n).image f := by
    intro R hr
    obtain ⟨hm,a,d,_,he⟩ := mem_filter.mp hr
    have hc := (mem_powersetCard.mp hm).2
    obtain ⟨ha,hd⟩ := parameter_bound (R := R) (by omega) (a := a) (d := d)
      (fun t ht => by obtain ⟨j,_,hj⟩ := (he t).mp ht; exact ⟨j,hj⟩)
    refine mem_image.mpr ⟨(a,d),mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hd⟩,?_⟩
    ext t
    rw [he]
    simp [f]
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_product,card_range,sq]))

private lemma supersets (U : Finset (Fin n)) (hu : U.card = k) (hks : k ≤ s) :
    (((univ : Finset (Fin n)).powersetCard s).filter (fun T => U ⊆ T)).card =
      (n-k).choose (s-k) := by
  have he : ((univ : Finset (Fin n)).powersetCard s).filter (fun T => U ⊆ T) =
      (Uᶜ.powersetCard (s-k)).image (fun V => U ∪ V) := by
    ext T
    rw [mem_filter,mem_powersetCard,mem_image]
    constructor
    · rintro ⟨⟨_,ht⟩,hs⟩
      refine ⟨T \ U,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset hs⟩
      · exact fun _ hv => mem_compl.mpr (mem_sdiff.mp hv).2
      · rw [card_sdiff_of_subset hs,ht,hu]
    rintro ⟨V,hv,rfl⟩
    obtain ⟨hs,ht⟩ := mem_powersetCard.mp hv
    have hd : Disjoint U V := disjoint_left.mpr fun _ hi hj => mem_compl.mp (hs hj) hi
    exact ⟨⟨subset_univ _,by rw [card_union_of_disjoint hd,hu,ht]; omega⟩,subset_union_left⟩
  have inj : Set.InjOn (fun V => U ∪ V) ↑(Uᶜ.powersetCard (s-k)) := by
    intro V hv W hw eq
    have h1 := (mem_powersetCard.mp hv).1
    have h2 := (mem_powersetCard.mp hw).1
    ext x
    by_cases hx : x ∈ U
    · exact ⟨fun h => (mem_compl.mp (h1 h) hx).elim,fun h => (mem_compl.mp (h2 h) hx).elim⟩
    have := congrArg (fun Z => x ∈ Z) eq
    simpa [hx] using this
  rw [he,card_image_of_injOn inj,card_powersetCard,card_compl,Fintype.card_fin,hu]

private lemma incidence (P : Finset (Fin n) → Prop) (hks : k ≤ s) :
    (∑ T ∈ univ.powersetCard s, (fam P T k).card) =
      (fam P univ k).card * (n-k).choose (s-k) := by
  have cut (T : Finset (Fin n)) : fam P T k = (fam P univ k).filter (fun U => U ⊆ T) := by
    ext U
    simp only [fam,mem_filter,mem_powersetCard,subset_univ,true_and]
    tauto
  have h (T : Finset (Fin n)) : (fam P T k).card =
      ∑ U ∈ fam P univ k, if U ⊆ T then 1 else 0 := by rw [cut,card_filter]
  rw [sum_congr rfl (fun T _ => h T),sum_comm]
  calc
    _ = ∑ _U ∈ fam P univ k, (n-k).choose (s-k) := by
      apply sum_congr rfl
      intro U hu
      rw [←card_filter]
      exact supersets _ (mem_powersetCard.mp (mem_filter.mp hu).1).2 hks
    _ = _ := by rw [sum_const,smul_eq_mul]

private lemma ratio {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {a b j : ℕ} (h : ∀ i < j, x*(↑(a-i : ℕ):ℝ) ≤ y*(↑(b-i : ℕ):ℝ)) :
    x^j*(a.choose j:ℝ) ≤ y^j*(b.choose j:ℝ) := by
  have step (r : ℕ) (hr : r ≤ j) :
      x^r*(a.descFactorial r:ℝ) ≤ y^r*(b.descFactorial r:ℝ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ,pow_succ,
        Nat.cast_mul,Nat.cast_mul]
      exact le_trans (le_of_eq (by ring : x^r*x*((↑(a-r:ℕ):ℝ)*(a.descFactorial r:ℝ)) =
        x^r*(a.descFactorial r:ℝ)*(x*(↑(a-r : ℕ):ℝ)))) (le_trans
        (mul_le_mul (ih (by omega)) (h r hr) (by positivity) (by positivity))
        (le_of_eq (by ring)))
  have h0 := step j le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul] at h0
  apply le_of_mul_le_mul_left _ (show 0 < (j.factorial:ℝ) by positivity)
  linarith

private lemma extension_ratio (hn : 0 < n) (hs : s ≤ n) (hk : k ≤ s) :
    ((n-k).choose (s-k):ℝ) ≤ ((s:ℝ)/n)^k * n.choose s := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hw : (s.choose k:ℝ) ≤ ((s:ℝ)/n)^k * n.choose k := by
    have q : (s:ℝ)/n ≤ 1 := (div_le_iff₀ hn').mpr (by simpa using (Nat.cast_le.mpr hs : (s:ℝ)≤n))
    have h (i : ℕ) (hi : i < k) :
        1*(↑(s-i:ℕ):ℝ) ≤ ((s:ℝ)/n)*(↑(n-i:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : i ≤ s),Nat.cast_sub (by omega : i ≤ n),mul_sub ((s:ℝ)/n),
        div_mul_cancel₀ _ hn'.ne']
      linarith [mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α := ℝ) i)]
    simpa using ratio zero_le_one (by positivity) h
  have he : (n.choose s : ℝ)*s.choose k = (n.choose k:ℝ)*(n-k).choose (s-k) := by
    exact_mod_cast Nat.choose_mul (n := n) hk
  have hp : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (hk.trans hs)
  apply le_of_mul_le_mul_left _ hp
  rw [←he]
  apply le_trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

private lemma expected_count (hn : 0 < n) (hs : s ≤ n) (hk : 2 ≤ k) :
    (∑ T ∈ (univ : Finset (Fin n)).powersetCard s, ((fam (progression k) T k).card:ℝ)) ≤
      (n:ℝ)^2*((s:ℝ)/n)^k * n.choose s := by
  by_cases hks : k ≤ s
  · rw [←Nat.cast_sum,incidence (progression k) hks,Nat.cast_mul,mul_assoc]
    exact mul_le_mul (by exact_mod_cast ap_count n hk) (extension_ratio hn hs hks)
      (by positivity) (by positivity)
  rw [sum_eq_zero]
  · positivity
  intro T ht
  have hc := (mem_powersetCard.mp ht).2
  have he : fam (progression k) T k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro U hu
    obtain ⟨hU,hc'⟩ := mem_powersetCard.mp (mem_filter.mp hu).1
    have := card_le_card hU
    omega
  simp [he]

private lemma small_sample (hn : 0 < n) (hk : 2 ≤ k) {q : ℝ} (hq : 0 < q)
    (hq' : q < 1/2) (hm : (m:ℝ) ≤ (q^2/2^k)*(n:ℝ)^(1-1/((k:ℝ)-1))) :
    2*m ≤ n ∧ (n:ℝ)^2*((↑(2*m:ℕ):ℝ)/n)^k ≤ q^2*m := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  let c : ℝ := q^2/2^k
  let r : ℝ := 1-1/((k:ℝ)-1)
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
  have hr : r ≤ 1 := sub_le_self _ (div_nonneg (by norm_num) (by linarith))
  have hm' : (m:ℝ) ≤ c * (n:ℝ)^r := hm
  constructor
  · have hn' := rpow_le_rpow_of_exponent_le hn1 hr
    rw [rpow_one] at hn'
    have h := hm'.trans (mul_le_mul hc' hn' (by positivity) (by norm_num))
    exact_mod_cast (show 2*(m:ℝ) ≤ n by linarith)
  have hp : r*((k-1:ℕ):ℝ) = ((k-2:ℕ):ℝ) := by
    unfold r
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub hk,Nat.cast_one,Nat.cast_ofNat,
      sub_mul,div_mul_cancel₀ _ (by linarith : (k:ℝ)-1 ≠ 0)]
    ring
  have hm2 : (m:ℝ)^(k-1) ≤ c*(n:ℝ)^(k-2) := by
    have h := pow_le_pow_left₀ (by positivity) hm' (k-1)
    rw [mul_pow,←rpow_mul_natCast hn0.le,hp,rpow_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one hc.le (by linarith) (by omega : k-1 ≠ 0)) (by positivity))
  rw [Nat.cast_mul,Nat.cast_ofNat,div_pow,mul_pow,←mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^k)).mpr
  have he : (m:ℝ)^k = (m:ℝ)^(k-1)*m := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [he]
  calc
    _ ≤ (n:ℝ)^2*(2^k*(c*(n:ℝ)^(k-2)*m)) := by gcongr
    _ = ((n:ℝ)^2*n^(k-2)) * (2^k*c) * m := by ring
    _ = _ := by
      rw [←pow_add,show 2+(k-2)=k by omega,show (2:ℝ)^k*c=q^2 from
        mul_div_cancel₀ _ (by positivity)]
      ring

-- Delete one element from each progression, allowing the same element
-- to account for more than one progression.
private lemma clean_remainder (hn : 0 < n) (hk : 2 ≤ k) (T : Finset (Fin n)) :
    ∃ D ⊆ T, T.card ≤ D.card + (fam (progression k) T k).card ∧
      ∀ U ⊆ D, clean k U := by
  let H := fam (progression k) T k
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hits (A : Finset (Fin n)) (ha : A ∈ H) : ∃ i, i ∈ A := by
    have hc := (mem_powersetCard.mp (mem_filter.mp ha).1).2
    exact card_pos.mp (by omega)
  choose! f hf using hits
  have hsub : H.image f ⊆ T := by
    intro i hi
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    exact (mem_powersetCard.mp (mem_filter.mp ha).1).1 (hf A ha)
  refine ⟨T \ H.image f,sdiff_subset,?_,?_⟩
  · have he := card_sdiff_add_card_eq_card hsub
    exact he.ge.trans (add_le_add_right card_image_le _)
  intro U hu
  apply eq_empty_iff_forall_notMem.mpr
  intro A ha
  obtain ⟨hm,hp⟩ := mem_filter.mp ha
  have hAT : A ∈ H := mem_filter.mpr ⟨powersetCard_mono (hu.trans sdiff_subset) hm,hp⟩
  have hfu := hu ((mem_powersetCard.mp hm).1 (hf _ hAT))
  exact (mem_sdiff.mp hfu).2 (mem_image_of_mem f hAT)

private lemma many_clean (hn : 0 < n) (hk : 2 ≤ k) {q : ℝ} (hq : 0 < q)
    (hq' : q < 1/2) (T : Finset (Fin n)) (ht : T.card = 2*m)
    (hm : ((fam (progression k) T k).card:ℝ) ≤ q*m) :
    (1-q)^m * ((2*m).choose m:ℝ) ≤ (fam (clean k) T m).card := by
  obtain ⟨D,hd,hc,hf⟩ := clean_remainder hn hk T
  have hm' : (m:ℝ) ≤ D.card := by
    rw [ht] at hc
    have h : 2*(m:ℝ) ≤ (D.card:ℝ)+(fam (progression k) T k).card := by exact_mod_cast hc
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hlow : 2*(m:ℝ) ≤ (D.card:ℝ)+q*m := by
    rw [ht] at hc
    have h : 2*(m:ℝ) ≤ (D.card:ℝ)+(fam (progression k) T k).card := by exact_mod_cast hc
    linarith
  have hrat (i : ℕ) (hi : i < m) :
      (1-q)*(↑(2*m-i:ℕ):ℝ) ≤ 1*(↑(D.card-i:ℕ):ℝ) := by
    have hmi : m ≤ D.card := by exact_mod_cast hm'
    rw [Nat.cast_sub (by omega : i ≤ 2*m),Nat.cast_sub (by omega : i ≤ D.card)]
    push_cast
    nlinarith [show (i:ℝ) < m by exact_mod_cast hi]
  have hs : D.powersetCard m ⊆ fam (clean k) T m := by
    intro U hu
    exact mem_filter.mpr ⟨powersetCard_mono hd hu,hf U (mem_powersetCard.mp hu).1⟩
  have hu := card_le_card hs
  rw [card_powersetCard] at hu
  have hle := ratio (by linarith : 0 ≤ 1-q) zero_le_one hrat
  rw [one_pow,one_mul] at hle
  exact hle.trans (Nat.cast_le.mpr hu)

-- At most a q fraction of the 2m-sets have more than q m progressions.
private lemma average {α : Type} [DecidableEq α] (A : Finset α) (f : α → ℕ)
    {q : ℝ} (hq : 0 < q) (hm : 0 < m)
    (he : (∑ T ∈ A, (f T:ℝ)) ≤ q^2*m*A.card) :
    (1-q)*A.card ≤ ((A.filter (fun T => (f T:ℝ) ≤ q*m)).card:ℝ) := by
  let B := A.filter (fun T => (f T:ℝ) ≤ q*m)
  have hsub : B ⊆ A := filter_subset _ _
  have hbad : q*m*((A \ B).card:ℝ) ≤ q^2*m*A.card := by
    apply le_trans _ he
    calc
      _ = ∑ _ ∈ A \ B, q*m := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ T ∈ A \ B, (f T:ℝ) := by
        apply sum_le_sum
        intro T ht
        obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
        exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨ht,h.le⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
  have hb : ((A \ B).card:ℝ) ≤ q*A.card := by
    apply le_of_mul_le_mul_left _ (show 0 < q*m by positivity)
    exact hbad.trans (le_of_eq (by ring))
  have hcard : ((A \ B).card:ℝ)+(B.card:ℝ) = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  change _ ≤ (B.card:ℝ)
  linarith

private lemma alter_bound (hn : 0 < n) (hk : 2 ≤ k) {q : ℝ} (hq : 0 < q)
    (hq' : q < 1/2) (hm : 0 < m) (hs : 2*m ≤ n)
    (he : (n:ℝ)^2*((↑(2*m:ℕ):ℝ)/n)^k ≤ q^2*m) :
    (1-q)^(m+1) * (n.choose m:ℝ) ≤ (fam (clean k) (univ : Finset (Fin n)) m).card := by
  let A := (univ : Finset (Fin n)).powersetCard (2*m)
  let f (T : Finset (Fin n)) := (fam (progression k) T k).card
  let B := A.filter (fun T => (f T:ℝ) ≤ q*m)
  let cnt (T : Finset (Fin n)) := ((fam (clean k) T m).card:ℝ)
  have ha : A.card = n.choose (2*m) := by simp [A]
  have hsum : (∑ T ∈ A, (f T:ℝ)) ≤ q^2*m*A.card := by
    rw [ha]
    exact (expected_count hn hs hk).trans (mul_le_mul_of_nonneg_right he (by positivity))
  have hb : (1-q)*A.card ≤ (B.card:ℝ) := average A f hq hm hsum
  have hq0 : 0 < 1-q := by linarith
  have hle : ((1-q)*A.card)*((1-q)^m*((2*m).choose m:ℝ)) ≤ ∑ T ∈ A, cnt T := by
    calc
      _ ≤ (B.card:ℝ)*((1-q)^m*((2*m).choose m:ℝ)) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = ∑ _ ∈ B, (1-q)^m*((2*m).choose m:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ T ∈ B, cnt T := by
        refine sum_le_sum fun T ht => ?_
        obtain ⟨hT,hf⟩ := mem_filter.mp ht
        exact many_clean hn hk hq hq' T (mem_powersetCard.mp hT).2 hf
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
  have hpos : 0 < ((n-m).choose (2*m-m):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2*m-m ≤ n-m)
  have hm' : m ≤ 2*m := by omega
  have hrel : (A.card:ℝ)*((2*m).choose m:ℝ) = (n.choose m:ℝ)*(n-m).choose (2*m-m) := by
    rw [ha]
    exact_mod_cast Nat.choose_mul (n := n) hm'
  have hc : (∑ T ∈ A, cnt T) =
      ((fam (clean k) (univ : Finset (Fin n)) m).card:ℝ)*(n-m).choose (2*m-m) := by
    unfold A cnt
    rw [←Nat.cast_sum,incidence (clean k) hm',Nat.cast_mul]
  apply le_of_mul_le_mul_right _ hpos
  rw [←hc, mul_assoc,←hrel,pow_succ]
  exact le_trans (le_of_eq (by ring)) hle

theorem prove_claim_28 : Audit.A6049.claim_28 := by
  intro k hk β hβ hβ'
  let q := β/2
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1/2 := by unfold q; linarith
  refine ⟨q^2/2^k,by positivity,?_⟩
  intro n m hm
  change (1-β)^m * (n.choose m:ℝ) ≤ (fam (clean k) (univ : Finset (Fin n)) m).card
  by_cases hm0 : m = 0
  · subst m
    have hclean : clean k (∅ : Finset (Fin n)) := by
      apply eq_empty_iff_forall_notMem.mpr
      intro U hu
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp hu).1
      have h0 := card_le_card hs
      rw [card_empty,hc] at h0
      omega
    simp [fam]
    exact ⟨∅,mem_filter.mpr ⟨mem_singleton_self _,hclean⟩⟩
  by_cases hmn : n < m
  · rw [Nat.choose_eq_zero_of_lt hmn,Nat.cast_zero,mul_zero]
    positivity
  have hn : 0 < n := by omega
  obtain ⟨hs,he⟩ := small_sample hn hk hq hq' hm
  have hle : (1-β)^m ≤ (1-q)^(m+1) := by
    calc
      _ ≤ ((1-q)^2)^m := pow_le_pow_left₀ (by linarith) (by unfold q; nlinarith) _
      _ = (1-q)^(2*m) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  exact le_trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
    (alter_bound hn hk hq hq' (by omega) hs he)

end Sub.S8282

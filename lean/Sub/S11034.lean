import Mathlib
import Audit.A2924

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11034

open Audit.A2924 Finset
open scoped Classical
theorem jrDCount {n : ℕ} (a b : Fin n) (h : b ≠ a) :
    (((Finset.univ : Finset (Fin n)).erase a).erase b).card = n - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  omega

theorem jrRows (n : ℕ) (hn : 2 < n) :
    (∀ x, ((grDeleted n).filter (fun e => e.1 = x)).card = n - 2) ∧
    (∀ y, ((grDeleted n).filter (fun e => e.2 = y)).card = n - 2) ∧
    (grDeleted n).card = n * (n-2) := by
  let : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hne : (1 : Fin n) ≠ 0 := by
    intro hz
    simp [hz] at h1
  have hm (a b : Fin n) : (a,b) ∈ grDeleted n ↔ a ≠ b ∧ a + 1 ≠ b := by
    simp only [grDeleted, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Fin.val_ne_iff (a := a + 1), Fin.val_add, h1]
  have hrow (x : Fin n) :
      ((grDeleted n).filter (fun e => e.1 = x)).card = n - 2 := by
    have he :
        (grDeleted n).filter (fun e => e.1 = x) =
        ((Finset.univ.erase x).erase (x+1)).image (fun y => (x,y)) := by
      ext ⟨a,b⟩
      simp only [Finset.mem_filter, hm, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, rfl⟩
        exact ⟨b, ⟨hb.symm, ha.symm⟩, rfl, rfl⟩
      · rintro ⟨y, ⟨hb, ha⟩, rfl, rfl⟩
        exact ⟨⟨ha.symm, hb.symm⟩, rfl⟩
    rw [he, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    apply jrDCount
    intro h
    exact hne (add_left_cancel (h.trans (add_zero x).symm))
  refine ⟨hrow, ?_, ?_⟩
  · intro y
    have he :
        (grDeleted n).filter (fun e => e.2 = y) =
        ((Finset.univ.erase y).erase (y-1)).image (fun x => (x,y)) := by
      ext ⟨a,b⟩
      simp only [Finset.mem_filter, hm, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true, Prod.mk.injEq, ne_eq, eq_sub_iff_add_eq]
      constructor
      · rintro ⟨⟨ha, hb⟩, rfl⟩
        exact ⟨a, ⟨hb, ha⟩, rfl, rfl⟩
      · rintro ⟨x, ⟨hb, ha⟩, rfl, rfl⟩
        exact ⟨⟨ha, hb⟩, rfl⟩
    rw [he, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    exact jrDCount y (y-1) (fun h => hne (sub_eq_self.mp h))
  · rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp [hrow]

theorem jrCSuccInj {n : ℕ} (hn : 1 < n) {a b : Fin n}
    (h : (a.val + 1) % n = (b.val + 1) % n) : a = b := by
  let : NeZero n := ⟨by omega⟩
  let t : Fin n := ⟨1, hn⟩
  exact add_right_cancel (show a + t = b + t from Fin.ext h)

theorem jrCShift {n : ℕ} {s t : Finset (Fin n)} (h : Disjoint s t)
    {p : Fin n × Fin n} (hp : p ∈ (s ×ˢ t) \ grDeleted n) :
    (p.1.val + 1) % n = p.2.val := by
  obtain ⟨hmem, hout⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hmem
  by_contra he
  apply hout
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e =>
    Finset.disjoint_left.mp h (e ▸ hs) ht, he⟩

theorem jrCLoss {m n : ℕ} (hn : 1 < n) (x : Fin m → ℕ) (hs : ∑ i, x i ≤ n) (i : Fin m) :
    (stBlkE n x i \ grDeleted n).card ≤ 2 * x i := by
  have hd := stBlkRT_disj n x i
  rw [stBlkE, Finset.union_sdiff_distrib, two_mul, ← stBlkR_card hs i]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · exact fun p hp => (Finset.mem_product.mp (Finset.mem_sdiff.mp hp).1).1
    · intro p hp q hq he
      exact Prod.ext he (Fin.ext (by rw [← jrCShift hd hp, ← jrCShift hd hq, he]))
  · refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · exact fun p hp => (Finset.mem_product.mp (Finset.mem_sdiff.mp hp).1).2
    · intro p hp q hq he
      exact Prod.ext (jrCSuccInj hn (by rw [jrCShift hd.symm hp, jrCShift hd.symm hq, he])) he

theorem jrCap {n m : ℕ} (x : Fin m → ℕ) (hn : 64 ≤ n) (hs : ∑ i, x i ≤ n)
    (i : Fin m) (hp : 0 < x i) (hc : 4 * (x i * stBlkPref x i) ≤ n) :
    n * (2 * x i - 1) ≤ (stBlkE n x i ∩ grDeleted n).card := by
  have hl := jrCLoss (show 1 < n by omega) x hs i
  have hsum := Finset.card_sdiff_add_card_inter (stBlkE n x i) (grDeleted n)
  have hpf : 1 ≤ stBlkPref x i := by rw [stBlkPref_eq]; omega
  have hx := Nat.mul_le_mul_left (x i) hpf
  rw [stBlkE_exact hs i, Nat.mul_sub] at hsum
  rw [Nat.mul_sub, Nat.mul_one, show n * (2 * x i) = 2 * (x i * n) by ring]
  omega

theorem jrPack {I : Type} [Fintype I] {n : ℕ} (hn : 2 < n)
    (hg : (grDeleted n).card = n * (n-2))
    (E : I → Finset (Fin n × Fin n)) (N : I → Finset (Fin n))
    (hE : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hN : ∀ i j, i ≠ j → Disjoint (N i) (N j))
    (hcap : ∀ i, n * (N i).card ≤ (E i ∩ grDeleted n).card)
    (hs : (univ.biUnion N).card ≤ n-2) :
    ∃ (c : Fin n × Fin n → Fin (n-2)) (f : Fin n × Fin n → Fin n),
      (∀ a, ((grDeleted n).filter (fun e => c e = a)).card = n) ∧
      (∀ i x, f x ∈ N i → x ∈ E i) ∧
      ∀ x ∈ grDeleted n, ∀ y ∈ grDeleted n, f x = f y → c x = c y := by
  -- Keep the prescribed colors and enlarge their union to exactly n - 2 colors.
  obtain ⟨T, hT, _, ht⟩ := exists_subsuperset_card_eq (subset_univ _) hs
    (by rw [card_univ, Fintype.card_fin]; omega)
  have inc (i : I) : N i ⊆ T :=
    fun _ hx => hT (mem_biUnion.mpr ⟨i, mem_univ _, hx⟩)
  let X : I → Finset ↥(grDeleted n) := fun i => (E i).subtype (· ∈ grDeleted n)
  let C : I → Finset ↥T := fun i => (N i).subtype (· ∈ T)
  have hx (i j : I) (h : i ≠ j) : Disjoint (X i) (X j) :=
    disjoint_left.mpr fun _ ha hb => disjoint_left.mp (hE i j h)
      (mem_subtype.mp ha) (mem_subtype.mp hb)
  have hc (i j : I) (h : i ≠ j) : Disjoint (C i) (C j) :=
    disjoint_left.mpr fun _ ha hb => disjoint_left.mp (hN i j h)
      (mem_subtype.mp ha) (mem_subtype.mp hb)
  have cap (i : I) : n * (C i).card ≤ (X i).card := by
    unfold C X
    rw [card_subtype, card_subtype, filter_mem_eq_inter, filter_mem_eq_inter,
      inter_eq_left.mpr (inc i)]
    exact hcap i
  have tot : Fintype.card ↥(grDeleted n) = n * Fintype.card ↥T := by
    rw [Fintype.card_coe, Fintype.card_coe, ht, hg]
  obtain ⟨g, hcount, hgN⟩ := stPack n X C hx hc cap tot
  let e := Finset.equivFinOfCardEq ht
  -- An unused color outside T extends f to the excluded pairs without adding constraints.
  obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Finset (Fin n)).card by rw [ht, card_univ, Fintype.card_fin]; omega)
  let f := fun x => if h : x ∈ grDeleted n then (g ⟨x, h⟩).val else b
  let c := fun x => if h : x ∈ grDeleted n then e (g ⟨x, h⟩) else ⟨0, by omega⟩
  refine ⟨c, f, ?_, ?_, ?_⟩
  · intro a
    refine Eq.trans ?_ (hcount (e.symm a))
    symm
    refine card_bij (fun x _ => x.val) ?_ (fun _ _ _ _ he => Subtype.ext he) ?_
    · intro x h
      refine mem_filter.mpr ⟨x.property, ?_⟩
      rw [show c x.val = e (g x) by simp [c, x.property], (mem_filter.mp h).2, e.apply_symm_apply]
    · intro x h
      obtain ⟨hx, ha⟩ := mem_filter.mp h
      refine ⟨⟨x, hx⟩, mem_filter.mpr ⟨mem_univ _, e.eq_symm_apply.mpr ?_⟩, rfl⟩
      simpa [c, hx] using ha
  · intro i x h
    by_cases hmem : x ∈ grDeleted n
    · rw [show f x = (g ⟨x, hmem⟩).val by simp [f, hmem]] at h
      exact mem_subtype.mp (hgN i ⟨x, hmem⟩ (mem_subtype.mpr h))
    · exact (hb (inc i (by simpa [f, hmem] using h))).elim
  · intro x h y k hxy
    simp only [f, c, dite_eq_left h, dite_eq_left k] at hxy ⊢
    exact congrArg e (Subtype.ext hxy)

theorem jrSizes (n : ℕ) (hn : 10^240 ≤ n) :
    ∃ (m b : ℕ) (x : Fin m → ℕ), Real.log n / 21 < (b:ℝ) ∧
    (∑ i, x i) ≤ n ∧ (∑ i, (2*x i - 1)) + b ≤ n-2 ∧
    n * (b+2) ≤ ∑ i, x i ^ 2 ∧
    ∀ i, 0 < x i ∧ 4 * (x i * stBlkPref x i) ≤ n := by
  obtain ⟨hb,hl⟩ := stLargeLog hn
  let m := n/9
  let x := fun i : Fin m => stSize n (i.val+1)
  let b := ⌊Real.log (n:ℝ)/20⌋₊
  have h1 : 0 < stSize n m := (stSize_pos_iff n m (by unfold m; omega)).mpr (by unfold m; omega)
  have h2 : 4 * (∑ i, x i) ≤ n := by
    have hs : ∑ i, x i = ∑ j ∈ range m, stSize n (j+1) :=
      Fin.sum_univ_eq_sum_range (fun j => stSize n (j+1)) _
    rw [hs]
    exact (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ h1)).trans (stSize_mul_sum_le n m)
  have hb' : (b:ℝ) ≤ Real.log n / 20 := Nat.floor_le (by linarith)
  refine ⟨m,b,x,?_,by omega,?_,?_,?_⟩
  · have h : Real.log n / 20 < (b:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  · have hh : 2*b ≤ n := (stBGeom (by omega) hl).2
    have h3 : (∑ i, (2*x i - 1)) + m = 2 * ∑ i, x i := by
      conv_lhs => rhs; rw [← show ∑ _ : Fin m, (1:ℕ) = m by simp]
      rw [Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have hx : 0 < x i := (stSize_pos_iff n _ (by omega)).mpr (by have := i.isLt; unfold m at this; omega)
      omega
    have hm : 2 ≤ m := by unfold m; omega
    omega
  · have ht (i : ℕ) (hi : m ≤ i) : stSize n (i+1) = 0 := by
      by_contra! h
      have := (stSize_pos_iff n (i+1) (by omega)).mp (Nat.pos_of_ne_zero h)
      unfold m at hi
      omega
    have h := stSize_sq_sum_ge n hb
    rw [stSqTruncate (stSize n) (Nat.div_le_self n 9) ht] at h
    have hh : (n:ℝ) * (b+2:ℝ) ≤ (n:ℝ) * Real.log n / 10 := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact_mod_cast hh.trans h
  intro i
  have h : 9*(i.val+1) ≤ n := by have hi := i.isLt; unfold m at hi; omega
  refine ⟨(stSize_pos_iff n _ (by omega)).mpr h,?_⟩
  unfold stBlkPref x
  rw [stPrefixRange (fun j => stSize n (j+1)) i]
  exact stSize_mul_sum_le n _

theorem jrSquare {n m b : ℕ} (x : Fin m → ℕ) (hs : ∑ i, x i ≤ n)
    (hg : (grDeleted n).card = n*(n-2)) (_hn : 2 < n) (h : n*(b+2) ≤ ∑ i, x i^2) :
    n*b ≤ (univ.biUnion (stBlkF n x) ∩ grDeleted n).card := by
  let F := univ.biUnion (stBlkF n x)
  have h1 : F.card = ∑ i, x i^2 := by
    rw [show F = univ.biUnion (stBlkF n x) from rfl, card_biUnion
      (fun i _ j _ hij => stBlkF_disj n x hij)]
    simp only [stBlkF_card hs, sq]
  have h2 := card_union_add_card_inter F (grDeleted n)
  have h3 := card_le_univ (F ∪ grDeleted n)
  simp only [Fintype.card_prod,Fintype.card_fin] at h3
  rw [Nat.mul_add] at h
  rw [h1,hg,Nat.mul_sub] at h2
  change _ ≤ (F ∩ grDeleted n).card
  omega

-- [REPAIR] L77,L211: the extra conjunct 2 < n follows from the cutoff and ensures n-2 is positive. It is proved, not assumed.
-- [REPAIR] L211: the strict real bound for all matchings rules out even reaching the rounded-up threshold, avoiding ambiguity when the displayed size is not an integer.
theorem prove_claim_19 : claim_19 := by
  refine ⟨10^240,?_⟩
  intro n hn
  have hn' : 2 < n := by omega
  obtain ⟨hr,hc,hg⟩ := jrRows n hn'
  refine ⟨hn',hr,hc,?_⟩
  obtain ⟨m,b,x,hb,hs,hy,hsq,hx⟩ := jrSizes n hn
  let y : Fin (m+1) → ℕ := Fin.snoc (fun i => 2*x i - 1) b
  have hsum : ∑ i, y i ≤ n-2 := by
    simpa [y,Fin.sum_univ_castSucc] using hy
  let N := stBlkR n y
  have hN (i j) (h : i ≠ j) : Disjoint (N i) (N j) := stBlkR_disj n y h
  have hcard (i) : (N i).card = y i := stBlkR_card (hsum.trans (Nat.sub_le _ _)) i
  have htot : (univ.biUnion N).card ≤ n-2 := by
    rw [card_biUnion (fun i _ j _ hij => hN i j hij)]
    simpa only [hcard] using (show (∑ i, y i) ≤ n-2 from hsum)
  let E : Fin (m+1) → Finset (Fin n × Fin n) :=
    Fin.snoc (stBlkE n x) (univ.biUnion (stBlkF n x))
  have hE (i j) (h : i ≠ j) : Disjoint (E i) (E j) := by
    revert h
    refine Fin.lastCases ?_ (fun k => ?_) i
    · refine Fin.lastCases (by simp) (fun l _ => ?_) j
      simp only [E, Fin.snoc_castSucc, Fin.snoc_last,disjoint_biUnion_left]
      exact fun t _ => (stBlkEF_disj n x l t).symm
    refine Fin.lastCases ?_ (fun l hkl => ?_) j
    · intro _
      simp only [E, Fin.snoc_last, Fin.snoc_castSucc,disjoint_biUnion_right]
      exact fun t _ => stBlkEF_disj n x k t
    simpa only [E, Fin.snoc_castSucc] using stBlkE_disj n x (show k ≠ l from
      fun he => hkl (congrArg Fin.castSucc he))
  have hroom (i) : n * (N i).card ≤ (E i ∩ grDeleted n).card := by
    rw [hcard]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa [E,y] using jrSquare x hs hg hn' hsq
    simpa [E,y] using jrCap x (by omega) hs k (hx k).1 (hx k).2
  obtain ⟨c,f,hcount,hplace,hf⟩ := jrPack hn' hg E N hE hN hroom htot
  refine ⟨c,hcount,?_⟩
  intro M hM hm
  have htr := (prove_claim_17 n _ c M).mpr hm
  have hinj : Set.InjOn f (M : Set (Fin n × Fin n)) :=
    fun p hp q hq e => htr.2.2 hp hq (hf p (hM hp) q (hM hq) e)
  have hbound := stCount_transversal_bound f M (stBlkR n x) (stBlkE n x)
    (fun i => N i.castSucc) (N (Fin.last m)) htr.1 htr.2.1 hinj
    (fun i _ hi => stBlkE_xor n x i hi)
    (fun i j hij => hN _ _ (fun e => hij (Fin.castSucc_injective _ e)))
    (fun i p hp => by simpa only [E, Fin.snoc_castSucc] using hplace i.castSucc p hp)
    (fun p hp => by simpa only [E, Fin.snoc_last] using! hplace (Fin.last m) p hp)
    (fun i => by rw [hcard,stBlkR_card hs]; simp [y])
  rw [hcard,show y (Fin.last m) = b from Fin.snoc_last _ _] at hbound
  have hmn := stTrans_size (f := f) (T := M) ⟨htr.1,htr.2.1,hinj⟩
  have he : (b:ℝ) ≤ (((2 * (n - M.card)):ℕ):ℝ) := by exact_mod_cast hbound
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hmn] at he
  linarith

end Sub.S11034

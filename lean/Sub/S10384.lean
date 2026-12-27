import Mathlib
import Audit.A8402

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10384

open Finset Colex Audit.A8402
open scoped Classical symmDiff
variable {I J x y z D: Word} {A B H S: Family} {r d i j: ℕ}
def four (A: Family) := plus (plus (plus A A) A) A
def base (A: Family) (j: ℕ) := A ∩ (range j).powerset
def lastPart (A: Family) (j: ℕ) := A.filter (fun x => ∀ i ∈ x, j ≤ (i))

-- Embed supports as indicator functions to apply the Plünnecke–Ruzsa bound in Mathlib.
def signal (x: Word) : ℕ → ZMod 2 := fun k => if k ∈ x then 1 else 0

theorem signalInj : Function.Injective signal := by
  intro x y e
  ext k
  have u := congrFun e k
  by_cases h: k ∈ x <;> by_cases t: k ∈ y <;> simp [signal,h,t] at *

open scoped Pointwise in
theorem signalPlus (A B: Family) :
    (plus A B).image signal=A.image signal+B.image signal := by
  have add (x y: Word) : signal (x ∆ y)=signal x+signal y := by
    ext k
    by_cases h: k ∈ x <;> by_cases t: k ∈ y <;> simp [mem_symmDiff,signal,h,t]
    decide
  ext z
  constructor
  · intro u
    obtain ⟨x,p,rfl⟩ := mem_image.mp u
    obtain ⟨a,l,b,m,rfl⟩ := plusMem.mp p
    exact mem_add.mpr ⟨_,mem_image_of_mem _ l,_,mem_image_of_mem _ m,(add a b).symm⟩
  intro u
  obtain ⟨_,p,_,q,rfl⟩ := mem_add.mp u
  obtain ⟨x,l,rfl⟩ := mem_image.mp p
  obtain ⟨y,m,rfl⟩ := mem_image.mp q
  exact mem_image.mpr ⟨_,plusMem.mpr ⟨_,l,_,m,rfl⟩,add x y⟩

open scoped Pointwise in
theorem fiveBound {K: ℝ} (a: A.Nonempty) (h: doubling A ≤ K) :
    ((plus (four A) A).card:ℝ) ≤ K^5*A.card := by
  let U := A.image signal
  have p := pluennecke_ruzsa_inequality_nsmul_add (a.image signal) U 5
  have q := (NNRat.cast_le (K:=ℝ)).mpr p
  have e : 5 • U=(plus (four A) A).image signal := by
    rw [show 5=(1+1+1+1+1:ℕ) by rfl,succ_nsmul,succ_nsmul,succ_nsmul,succ_nsmul,one_nsmul]
    simp only [four,signalPlus,U]
  rw [e] at q
  unfold U at q
  rw [←signalPlus,card_image_of_injective _ signalInj,card_image_of_injective _ signalInj,
    card_image_of_injective _ signalInj] at q
  push_cast at q
  exact q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold doubling; positivity) h _) (by positivity))

variable {n k: ℕ} {K: ℝ}

theorem baseLast (s: down A) (j: ℕ) :
    A.card ≤ (base A j).card*(lastPart A j).card := by
  rw [←card_product]
  apply card_le_card_of_injOn (fun x => (x ∩ range j,x \ range j))
  · intro x u
    exact mem_product.mpr
      ⟨mem_inter.mpr ⟨s x u _ inter_subset_left,mem_powerset.mpr inter_subset_right⟩,
        mem_filter.mpr ⟨s x u _ sdiff_subset,fun _ p => not_lt.mp (fun z => (mem_sdiff.mp p).2 (mem_range.mpr z))⟩⟩
  intro x _ y _ e
  simp only [Prod.mk.injEq] at e
  ext i
  by_cases t: i ∈ range j
  · simpa [t] using (show i ∈ x ∩ range j ↔ i ∈ y ∩ range j by rw [e.1])
  simpa [t] using (show i ∈ x \ range j ↔ i ∈ y \ range j by rw [e.2])

theorem prodInFive (u: (range j).powerset ⊆ four A) :
    2^j*(lastPart A j).card ≤ (plus (four A) A).card := by
  have h: (range j).powerset.card=2^j := by simp
  rw [←h,←card_product]
  apply card_le_card_of_injOn (fun p => p.1 ∪ p.2)
  · rintro ⟨x,y⟩ t
    obtain ⟨a,b⟩ := mem_product.mp t
    obtain ⟨m,l⟩ := mem_filter.mp b
    exact plusMem.mpr ⟨_,u a,_,m,symmDiff_eq_union (disjoint_left.mpr
      (fun _ p q => not_lt.mpr (l _ q) (mem_range.mp (mem_powerset.mp a p))))⟩
  have inv (x y: Word) (t: (x,y) ∈ (range j).powerset ×ˢ lastPart A j) :
      ((x ∪ y) ∩ range j,(x ∪ y) \ range j)=(x,y) := by
    obtain ⟨a,b⟩ := mem_product.mp t
    have p := mem_powerset.mp a
    have q := (mem_filter.mp b).2
    apply Prod.ext <;> ext i <;> simp only [mem_sdiff,mem_inter,mem_union,mem_range]
    · have xh: i ∈ x → i < j := fun h => mem_range.mp (p h)
      have yh: i ∈ y → j ≤ (i) := q i
      grind
    have xh: i ∈ x → i < j := fun h => mem_range.mp (p h)
    have yh: i ∈ y → j ≤ (i) := q i
    grind
  rintro ⟨x,y⟩ a ⟨z,w⟩ b e
  exact (inv x y a).symm.trans ((congrArg (fun p => (p ∩ range j,p \ range j)) e).trans (inv z w b))

theorem plusDown (a: down A) (b: down B) : down (plus A B) := by
  rw [prove_claim_14 A B a b]
  intro x u y v
  obtain ⟨⟨z,w⟩,p,rfl⟩ := mem_image.mp u
  obtain ⟨l,k⟩ := mem_product.mp p
  refine mem_image.mpr ⟨(y ∩ z,y ∩ w),mem_product.mpr
    ⟨a z l _ inter_subset_right,b w k _ inter_subset_right⟩,?_⟩
  ext i
  have m: i ∈ y → i ∈ z ∨ i ∈ w := fun q => mem_union.mp (v q)
  simp only [mem_union,mem_inter]
  tauto
-- A word supported beyond the first j coordinates can be shifted to cover
-- any specified subset there of at most its weight. The set z records shifts already made.
theorem moveToStart (s: smd (range n) A) (jn: j ≤ n)
    (t: z ∪ x ∈ A) (hz: z ⊆ range j) (hx: ∀ i ∈ x, j ≤ (i))
    (hy: y ⊆ range j) (h: y.card ≤ x.card) (d: Disjoint y z) : z ∪ y ∈ A := by
  induction y using Finset.induction_on generalizing x z with
  | empty => simpa using s.1 _ t z subset_union_left
  | @insert i y iy ih =>
    rw [card_insert_of_notMem iy] at h
    obtain ⟨k,p⟩ := card_pos.mp (show 0 < x.card by omega)
    have hi := mem_range.mp (hy (mem_insert_self _ _))
    have lk := hx k p
    have q := s.2 _ t k (mem_union_right _ p) i (mem_range.mpr (hi.trans_le jn)) (by omega)
      (fun u => (mem_union.mp u).elim (disjoint_left.mp d (mem_insert_self _ _))
        (fun r => not_lt.mpr (hx _ r) hi))
    have kz: k ∉ z := fun u => not_lt.mpr lk (mem_range.mp (hz u))
    have e: insert i ((z ∪ x).erase k)=insert i z ∪ x.erase k := by
      ext w
      simp only [mem_insert,mem_erase,mem_union]
      grind
    rw [e] at q
    have dh: Disjoint y (insert i z) := by
      refine disjoint_left.mpr fun w a b => ?_
      rcases mem_insert.mp b with rfl|b
      · exact iy a
      exact disjoint_left.mp d (mem_insert_of_mem a) b
    have r := ih q (insert_subset (mem_range.mpr hi) hz) (fun _ m => hx _ (mem_of_mem_erase m))
      ((subset_insert _ _).trans hy) (by rw [card_erase_of_mem p];omega) dh
    simpa only [insert_union,union_insert] using r

theorem saturation (s: smd (range n) A) (jn: j ≤ n)
    (p: x ∈ lastPart A j) (a: B ⊆ (range j).powerset) (b: B ⊆ A)
    (h: (2:ℝ)^(3*j) ≤ (2+Real.sqrt 5)^x.card*B.card*B.card*B.card) :
    range j ∈ four A := by
  rw [←card_range j] at h
  obtain ⟨y,q,v⟩ := weakRadius a a a h
  rw [card_range] at v
  have yj := mem_powerset.mp (plusIn (plusIn a a) a q)
  obtain ⟨t,r⟩ := mem_filter.mp p
  have m : range j \ y ∈ A := by
    simpa using moveToStart (z:=∅) (x:=x) (y:=range j \ y) s jn (by simpa using t)
      (empty_subset _) r sdiff_subset (by rw [card_sdiff_of_subset yj,card_range];omega) (by simp)
  have q' : y ∈ plus (plus A A) A := by
    obtain ⟨u,g,w,l,rfl⟩ := plusMem.mp q
    obtain ⟨i,d,k,e,rfl⟩ := plusMem.mp g
    exact plusMem.mpr ⟨_,plusMem.mpr ⟨_,b d,_,b e,rfl⟩,_,b l,rfl⟩
  refine plusMem.mpr ⟨_,q',_,m,?_⟩
  rw [symmDiff_eq_union (disjoint_left.mpr fun _ u w => (mem_sdiff.mp w).2 u),
    union_sdiff_of_subset yj]

-- Choose the largest initial segment contained in 4A. Maximality will bound all tail weights.
theorem boundary (a: A.Nonempty) (s: down A) (n: ℕ) :
    ∃ j ≤ n, (range j).powerset ⊆ four A ∧ (j < n → range (j+1) ∉ four A) := by
  obtain ⟨x,t⟩ := a
  have u := s _ t _ (empty_subset x)
  have e: (∅:Word) ∈ four A :=
    plusMem.mpr ⟨_,plusMem.mpr ⟨_,plusMem.mpr ⟨_,u,_,u,rfl⟩,_,u,rfl⟩,_,u,by simp⟩
  let V := (range (n+1)).filter (fun j => range j ∈ four A)
  have ne: V.Nonempty := ⟨0,mem_filter.mpr ⟨by simp,by simpa using e⟩⟩
  let j := V.max' ne
  obtain ⟨m,q⟩ := mem_filter.mp (show j ∈ V from max'_mem V ne)
  have p := mem_range.mp m
  refine ⟨j,by omega,fun _ t => (plusDown (plusDown (plusDown s s) s) s) _ q _ (mem_powerset.mp t),?_⟩
  intro l r
  have g: j+1 ≤ j := le_max' _ _ (show j+1 ∈ V from
    mem_filter.mpr ⟨mem_range.mpr (by omega),r⟩)
  omega

theorem density (s: down A) (a: A.Nonempty) (hk: 1 ≤ K) (hd: doubling A ≤ K)
    (p: (range j).powerset ⊆ four A) :
    (2:ℝ)^j ≤ K^5*(base A j).card := by
  have h := fiveBound a hd
  have t : (2:ℝ)^j*(lastPart A j).card ≤ (plus (four A) A).card := by
    exact_mod_cast prodInFive p
  have g : (A.card:ℝ) ≤ (base A j).card*(lastPart A j).card := by exact_mod_cast baseLast s j
  have k : 0 ≤ K := by linarith
  obtain ⟨x,u⟩ := a
  have z : (lastPart A j).Nonempty := ⟨∅,mem_filter.mpr ⟨s _ u _ (empty_subset x),by simp⟩⟩
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (lastPart A j).card by exact_mod_cast card_pos.mpr z)).mp
  rw [mul_assoc (K^5)]
  exact (t.trans h).trans (mul_le_mul_of_nonneg_left g (by positivity))

theorem weightRate (hk: 1 ≤ K) (s: smd (range n) A) (a: A ⊆ (range n).powerset)
    (q: j < n → range (j+1) ∉ four A) (h: (2:ℝ)^j ≤ K^5*(base A j).card)
    (t: x ∈ lastPart A j) :
    (2+Real.sqrt 5)^x.card ≤ 40*K^15 := by
  have pk: 1 ≤ K^15 := one_le_pow₀ hk
  by_cases v: x=∅
  · rw [v,card_empty,pow_zero]
    linarith
  obtain ⟨m,l⟩ := mem_filter.mp t
  obtain ⟨i,c⟩ := nonempty_iff_ne_empty.mpr v
  have jn := lt_of_le_of_lt (l i c) (mem_range.mp (mem_powerset.mp (a m) c))
  have b : base A j ⊆ (range (j+1)).powerset := by
    intro y u
    exact mem_powerset.mpr ((mem_powerset.mp (mem_inter.mp u).2).trans
      (range_mono (Nat.le_succ j)))
  have w: x.erase j ∈ lastPart A (j+1) := by
    refine mem_filter.mpr ⟨s.1 _ m _ (erase_subset _ _),fun i p => ?_⟩
    obtain ⟨k,r⟩ := mem_erase.mp p
    exact lt_of_le_of_ne (l i r) k.symm
  have g := lt_of_not_ge (fun y => q jn
    (saturation s jn w b (fun _ u => (mem_inter.mp u).1) y))
  have g' : (2+Real.sqrt 5)^(x.erase j).card < 8*K^15 := by
    have bp : 0 < (base A j).card := card_pos.mpr
      ⟨∅,mem_inter.mpr ⟨s.1 _ m _ (empty_subset x),by simp⟩⟩
    apply (mul_lt_mul_iff_left₀ (show (0:ℝ) < ((base A j).card:ℝ)^3 by positivity)).mp
    have v := pow_le_pow_left₀ (by positivity) h 3
    rw [mul_comm 3,pow_mul,pow_succ] at g
    convert g.trans_le (show ((2:ℝ)^j*2)^3 ≤ 8*K^15*((base A j).card:ℝ)^3 by
      linear_combination 8*v) using 1
    ring
  have r: 2+Real.sqrt 5 ≤ 5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have u : x.card ≤ (x.erase j).card+1 := by
    by_cases e: j ∈ x
    · rw [card_erase_of_mem e];omega
    simp [e]
  calc
    _ ≤ (2+Real.sqrt 5)^((x.erase j).card+1) := pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg 5]) u
    _ ≤ 8*K^15*5 := by rw [pow_succ];exact mul_le_mul g'.le r (by positivity) (by positivity)
    _ = _ := by ring

theorem weightNine (hk: 1 ≤ K) (h: (2+Real.sqrt 5)^r ≤ 40*K^15) :
    (9:ℝ)^r ≤ 1600*K^23 := by
  have l: (423:ℝ)/100 ≤ 2+Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
  have m: (9:ℝ)^15 ≤ (2+Real.sqrt 5)^23 :=
    (show (9:ℝ)^15 ≤ (423/100:ℝ)^23 by norm_num).trans (pow_le_pow_left₀ (by norm_num) l _)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 15 ≠ 0)).mp
  calc
    _ = ((9:ℝ)^15)^r := by rw [←pow_mul,←pow_mul,mul_comm]
    _ ≤ ((2+Real.sqrt 5)^23)^r := pow_le_pow_left₀ (by positivity) m _
    _ = ((2+Real.sqrt 5)^r)^23 := by rw [←pow_mul,←pow_mul,mul_comm]
    _ ≤ (40*K^15)^23 := pow_le_pow_left₀ (by positivity) h _
    _ ≤ (1600*K^23)^15 := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm 15 23]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

-- For a fixed union, the first word is determined on the initial segment. Count the
-- two remaining parts by three choices at each occupied tail coordinate.
theorem tailIn (s: down A) (a: x ∈ A) (j: ℕ) : x \ range j ∈ lastPart A j :=
  mem_filter.mpr ⟨s x a _ sdiff_subset,fun _ p => not_lt.mp
    (fun t => (mem_sdiff.mp p).2 (mem_range.mpr t))⟩

theorem tailCount (s: down A) (z: Word) (j: ℕ) :
    ((A ×ˢ lastPart A j).filter fun p => p.1 ∪ p.2=z).card ≤ 3^(z \ range j).card := by
  apply le_trans _ (countPairs (lastPart A j) (lastPart A j) (z \ range j))
  apply card_le_card_of_injOn (fun p => (p.1 \ range j,p.2))
  · rintro ⟨x,y⟩ e
    obtain ⟨u,rfl⟩ := mem_filter.mp e
    obtain ⟨a,b⟩ := mem_product.mp u
    refine mem_filter.mpr ⟨mem_product.mpr ⟨tailIn s a _,b⟩,?_⟩
    ext i
    have q : i ∈ y → j ≤ (i) := (mem_filter.mp b).2 i
    simp only [mem_union,mem_sdiff,mem_range]
    grind
  rintro ⟨x,y⟩ a ⟨v,w⟩ b e
  obtain ⟨a,m⟩ := mem_filter.mp a
  obtain ⟨b,l⟩ := mem_filter.mp b
  simp only [Prod.mk.injEq] at e
  refine Prod.ext ?_ e.2
  ext i
  by_cases p: i ∈ range j
  · have h := mem_range.mp p
    have f: i ∉ y := fun u => not_lt.mpr ((mem_filter.mp (mem_product.mp a).2).2 i u) h
    have g: i ∉ w := fun u => not_lt.mpr ((mem_filter.mp (mem_product.mp b).2).2 i u) h
    simpa [f,g] using (show i ∈ x ∪ y ↔ i ∈ v ∪ w by rw [m,l])
  simpa [p] using (show i ∈ x \ range j ↔ i ∈ v \ range j by rw [e.1])

theorem tailBudget (s: down A) (w: ∀ x ∈ lastPart A j, x.card ≤ r) :
    A.card*(lastPart A j).card ≤ (plus A A).card*9^r := by
  let T := lastPart A j
  have eq : A.card*T.card=∑ z ∈ joins A T, ((A ×ˢ T).filter fun p => p.1 ∪ p.2=z).card := by
    simpa using (sum_fiberwise_of_maps_to (g:=fun p: Word × Word => p.1 ∪ p.2)
      (s:=A ×ˢ T) (t:=joins A T) (fun _ m => mem_image_of_mem _ m) (fun _ => 1: Word × Word → ℕ)).symm
  have u: joins A T ⊆ plus A A := by
    rw [prove_claim_14 _ _ s s]
    intro z h
    obtain ⟨⟨x,y⟩,k,rfl⟩ := mem_image.mp h
    obtain ⟨p,q⟩ := mem_product.mp k
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨p,(mem_filter.mp q).1⟩,rfl⟩
  apply le_trans _ (Nat.mul_le_mul_right _ (card_le_card u))
  rw [eq,show (joins A T).card*9^r=∑ _ ∈ joins A T, (9:ℕ)^r by simp]
  refine sum_le_sum fun z h => (tailCount s z j).trans ?_
  obtain ⟨⟨x,y⟩,k,rfl⟩ := mem_image.mp h
  obtain ⟨p,q⟩ := mem_product.mp k
  have e: (x ∪ y) \ range j ⊆ (x \ range j) ∪ y := by
    intro i
    simp only [mem_sdiff,mem_union]
    tauto
  have l := ((card_le_card e).trans (card_union_le _ _)).trans
    (Nat.add_le_add (w _ (tailIn s p _)) (w _ q))
  rw [show 9^r=3^(r+r) by rw [←two_mul,pow_mul];rfl]
  exact Nat.pow_le_pow_right (by decide) l

theorem tailSmall (hk: 1 ≤ K) (s: smd (range n) A) (a: A ⊆ (range n).powerset)
    (ne: A.Nonempty) (hd: doubling A ≤ K)
    (q: j < n → range (j+1) ∉ four A) (h: (2:ℝ)^j ≤ K^5*(base A j).card) :
    ((lastPart A j).card:ℝ) ≤ 1600*K^24 := by
  have e : (lastPart A j).Nonempty := by
    obtain ⟨x,t⟩ := ne
    exact ⟨_,tailIn s.1 t _⟩
  obtain ⟨x,t,w⟩ := exists_max_image _ card e
  have b := weightNine hk (weightRate hk s a q h t)
  have ap : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  have l := (div_le_iff₀ ap).mp hd
  apply (mul_le_mul_iff_right₀ ap).mp
  calc
    _ ≤ ((plus A A).card:ℝ)*9^x.card := by exact_mod_cast tailBudget s.1 w
    _ ≤ K*A.card*(1600*K^23) := mul_le_mul l b (by positivity) (by positivity)
    _ = _ := by ring

theorem baseDown (s: down A) (j: ℕ) : down (base A j) := by
  intro x t y u
  obtain ⟨a,b⟩ := mem_inter.mp t
  exact mem_inter.mpr ⟨s _ a _ u,mem_powerset.mpr (u.trans (mem_powerset.mp b))⟩

theorem shrinkPrefix (s: down A) (j m: ℕ) :
    (base A j).card ≤ (base A m).card*2^(j-m) := by
  apply (baseLast (baseDown s j) m).trans
  apply Nat.mul_le_mul
  · exact card_le_card fun _ t => mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp t).1).1,(mem_inter.mp t).2⟩
  have h : lastPart (base A j) m ⊆ (range j \ range m).powerset := by
    intro x u
    obtain ⟨t,l⟩ := mem_filter.mp u
    exact mem_powerset.mpr fun i p => mem_sdiff.mpr
      ⟨mem_powerset.mp (mem_inter.mp t).2 p,fun q => not_lt.mpr (l i p) (mem_range.mp q)⟩
  apply (card_le_card h).trans
  rw [card_powerset]
  rcases le_total m j with l|l
  · rw [card_sdiff_of_subset (range_mono l),card_range,card_range]
  rw [sdiff_eq_empty_iff_subset.mpr (range_mono l),card_empty,Nat.sub_eq_zero_of_le l]

theorem prefixSize (hk: 1 ≤ K) (h: (2:ℝ)^j ≤ K^5*(base A j).card) :
    (2:ℝ)^(j-Nat.log 2 A.card) ≤ 2*K^5 := by
  let m := Nat.log 2 A.card
  rcases le_total j m with l|l
  · rw [Nat.sub_eq_zero_of_le l,pow_zero]
    linarith [one_le_pow₀ (n:=5) hk]
  have u : (base A j).card ≤ 2^(m+1) :=
    (card_le_card inter_subset_left).trans (Nat.lt_pow_succ_log_self (by decide) A.card).le
  have b : ((base A j).card:ℝ) ≤ 2^(m+1) := by exact_mod_cast u
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 2^m by positivity)).mp
  rw [←pow_add,Nat.sub_add_cancel l]
  exact h.trans ((mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ K^5)).trans_eq (by ring))

theorem prefixEstimate5 (a : A ⊆ (range n).powerset) (ne : A.Nonempty)
    (s : smd (range n) A) (hd : doubling A ≤ K) (hk : 1 ≤ K) :
    (1/3200:ℝ) * A.card ≤ K^29 * (base A (Nat.log 2 A.card)).card := by
  obtain ⟨j,_,p,q⟩ := boundary ne s.1 n
  have h := density s.1 ne hk hd p
  have t := tailSmall hk s a ne hd q h
  let m := Nat.log 2 A.card
  have b : ((base A j).card:ℝ) ≤ (base A m).card*2^(j-m) := by exact_mod_cast shrinkPrefix s.1 j m
  have v := b.trans (mul_le_mul_of_nonneg_left (prefixSize hk h) (by positivity))
  have w : (A.card:ℝ) ≤ (base A j).card*(lastPart A j).card := by exact_mod_cast baseLast s.1 j
  have u := mul_le_mul_of_nonneg_left (w.trans (mul_le_mul v t (by positivity) (by positivity)))
    (by norm_num : (0:ℝ) ≤ 1/3200)
  refine u.trans_eq ?_
  change _ = K^29*((base A m).card:ℝ)
  ring
def tails22 (A : Family) (J : Word) := A.image (fun x => x \ J)

theorem tailProd22 (d : down A) (b : B ⊆ J.powerset) :
    B.card*(tails22 A J).card ≤ (plus B A).card := by
  rw [←card_product]
  apply card_le_card_of_injOn (fun p => p.1 ∪ p.2)
  · rintro ⟨x,y⟩ h
    obtain ⟨u,v⟩ := mem_product.mp h
    obtain ⟨z,t,e⟩ := mem_image.mp v
    change z \ J = y at e
    subst y
    exact plusMem.mpr ⟨_,u,_,d _ t _ sdiff_subset,
      symmDiff_eq_union (disjoint_left.mpr fun _ g k => (mem_sdiff.mp k).2 (mem_powerset.mp (b u) g))⟩
  have inv (x y: Word) (t: (x,y) ∈ B ×ˢ tails22 A J) :
      ((x ∪ y) ∩ J,(x ∪ y) \ J)=(x,y) := by
    obtain ⟨m,l⟩ := mem_product.mp t
    have f := mem_powerset.mp (b m)
    obtain ⟨v,h,e⟩ := mem_image.mp l
    change v \ J = y at e
    subst y
    apply Prod.ext <;> ext i <;> simp only [mem_sdiff,mem_inter,mem_union] <;>
      have tr : i ∈ x → i ∈ J := fun z => f z <;> tauto
  rintro ⟨x,y⟩ p ⟨z,w⟩ q e
  exact (inv x y p).symm.trans ((congrArg (fun m => (m ∩ J,m \ J)) e).trans (inv z w q))

theorem kOne22 (d : down A) (ne : A.Nonempty) : 1 ≤ doubling A := by
  obtain ⟨x,hx⟩ := id ne
  have z : (∅:Word) ∈ A := d _ hx _ (empty_subset x)
  have sub : A ⊆ plus A A := fun _ p => plusMem.mpr ⟨_,p,_,z,by simp⟩
  have ap : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  rw [doubling,le_div_iff₀ ap,one_mul]
  exact_mod_cast card_le_card sub

def pos5 (I : Word) (i : ℕ) := (I.filter fun j => j < i).card

def num5 (I : Word) (i : ℕ) := if i ∈ I then pos5 I i else I.card + i

theorem numLt5 (p : i ∈ I) : num5 I i < I.card := by
  rw [num5,ite_eq_left p]
  exact card_lt_card ⟨filter_subset _ _,fun a => lt_irrefl i (mem_filter.mp (a p)).2⟩

theorem numStrict5 (p : i ∈ I) (q : j ∈ I) (h : i < j) :
    num5 I i < num5 I j := by
  rw [num5,num5,ite_eq_left p,ite_eq_left q]
  refine card_lt_card ⟨?_,fun a => lt_irrefl i (mem_filter.mp (a (mem_filter.mpr ⟨p,h⟩))).2⟩
  intro k b
  exact mem_filter.mpr ⟨(mem_filter.mp b).1,(mem_filter.mp b).2.trans h⟩

theorem numInj5 (I : Word) : Function.Injective (num5 I) := by
  intro i j e
  by_cases p : i ∈ I
  · by_cases q : j ∈ I
    · rcases lt_trichotomy i j with h|h|h
      · exact ((numStrict5 p q h).ne e).elim
      · exact h
      · exact ((numStrict5 q p h).ne e.symm).elim
    have l := numLt5 p
    rw [e,num5,ite_eq_right q] at l
    omega
  by_cases q : j ∈ I
  · have l := numLt5 q
    rw [←e,num5,ite_eq_right p] at l
    omega
  simpa [num5,p,q] using e

theorem numRange5 (I : Word) : I.image (num5 I) = range I.card := by
  apply eq_of_subset_of_card_le
  · intro y t
    obtain ⟨i,h,rfl⟩ := mem_image.mp t
    exact mem_range.mpr (numLt5 h)
  rw [card_image_of_injective _ (numInj5 I),card_range]

def ren5 (I : Word) (A : Family) := A.image (fun x => x.image (num5 I))

theorem renSize5 (I : Word) (A : Family) : (ren5 I A).card = A.card :=
  card_image_of_injective _ (image_injective (numInj5 I))

theorem renSub5 (a : A ⊆ I.powerset) : ren5 I A ⊆ (range I.card).powerset := by
  intro x t
  obtain ⟨y,h,rfl⟩ := mem_image.mp t
  exact mem_powerset.mpr ((image_subset_image (f:=num5 I) (mem_powerset.mp (a h))).trans
    (numRange5 I).le)

theorem renDbl5 (I : Word) (A : Family) : doubling (ren5 I A) ≤ doubling A := by
  have sub : plus (ren5 I A) (ren5 I A) ⊆ ren5 I (plus A A) := by
    intro z h
    obtain ⟨u,a,v,b,rfl⟩ := plusMem.mp h
    obtain ⟨x,p,rfl⟩ := mem_image.mp a
    obtain ⟨y,q,rfl⟩ := mem_image.mp b
    exact mem_image.mpr ⟨_,plusMem.mpr ⟨_,p,_,q,rfl⟩,image_symmDiff x y (numInj5 I)⟩
  rw [doubling,doubling,renSize5]
  have t := card_le_card sub
  rw [renSize5] at t
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr t) (by positivity)

theorem renSmd5 (a : A ⊆ I.powerset) (s : smd I A) :
    smd (range I.card) (ren5 I A) := by
  constructor
  · intro x hx y h
    obtain ⟨z,t,rfl⟩ := mem_image.mp hx
    let w := z.filter fun i => num5 I i ∈ y
    refine mem_image.mpr ⟨w,s.1 _ t _ (filter_subset _ _),?_⟩
    ext i
    constructor
    · intro b
      obtain ⟨u,p,rfl⟩ := mem_image.mp b
      exact (mem_filter.mp p).2
    intro b
    obtain ⟨u,p,rfl⟩ := mem_image.mp (h b)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨p,b⟩,rfl⟩
  intro x hx j hj i hi lt ne
  obtain ⟨y,p,rfl⟩ := mem_image.mp hx
  obtain ⟨u,m,rfl⟩ := mem_image.mp hj
  rw [←numRange5] at hi
  obtain ⟨v,t,rfl⟩ := mem_image.mp hi
  have l : v < u := by
    by_contra! h
    rcases h.eq_or_lt with e|e
    · exact lt.ne (congrArg (num5 I) e.symm)
    exact not_lt.mpr (numStrict5 (mem_powerset.mp (a p) m) t e).le lt
  have w := s.2 y p u m v t l (fun h => ne (mem_image_of_mem _ h))
  exact mem_image.mpr ⟨_,w,by simp only [image_insert,image_erase (numInj5 I)]⟩

theorem firstBound5 (I : Word) (m : ℕ) : (firstD I m).card ≤ m := by
  have h : (firstD I m).image (num5 I) ⊆ range m := by
    intro x a
    obtain ⟨i,b,rfl⟩ := mem_image.mp a
    obtain ⟨u,v⟩ := mem_filter.mp b
    rw [num5,ite_eq_left u]
    exact mem_range.mpr v
  simpa only [card_range,card_image_of_injective _ (numInj5 I)] using card_le_card h

theorem baseCard5 (a : A ⊆ I.powerset) (m : ℕ) :
    (base (ren5 I A) m).card ≤ (A ∩ (firstD I m).powerset).card := by
  have h : base (ren5 I A) m ⊆ ren5 I (A ∩ (firstD I m).powerset) := by
    intro z t
    obtain ⟨u,v⟩ := mem_inter.mp t
    obtain ⟨x,b,rfl⟩ := mem_image.mp u
    refine mem_image_of_mem _ (mem_inter.mpr ⟨b,mem_powerset.mpr ?_⟩)
    intro j hj
    have p := mem_powerset.mp (a b) hj
    have e : num5 I j < m := mem_range.mp (mem_powerset.mp v (mem_image_of_mem _ hj))
    rw [num5,ite_eq_left p] at e
    exact mem_filter.mpr ⟨p,e⟩
  exact (card_le_card h).trans_eq (renSize5 _ _)

theorem firstCore5 (a : A ⊆ I.powerset) (ne : A.Nonempty) (s : smd I A) :
    (1/3200:ℝ) * A.card ≤ (doubling A)^29 *
      ((A ∩ (firstD I (Nat.log 2 A.card)).powerset).card:ℝ) := by
  have hk := kOne22 s.1 ne
  have v : (ren5 I A).Nonempty := ne.image _
  have b := prefixEstimate5 (renSub5 a) v (renSmd5 a s) (renDbl5 I A) hk
  rw [renSize5] at b
  exact b.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (baseCard5 a _)) (by positivity))

theorem firstCover4 (a : A ⊆ I.powerset) (ne : A.Nonempty) (s : smd I A) :
    ((tails22 A (firstD I (Nat.log 2 A.card))).card:ℝ) ≤ 3200*(doubling A)^30 := by
  let m := Nat.log 2 A.card
  let J := firstD I m
  let B := A ∩ J.powerset
  have sub : plus B A ⊆ plus A A := by
    intro x t
    obtain ⟨y,u,z,v,rfl⟩ := plusMem.mp t
    exact plusMem.mpr ⟨_,(mem_inter.mp u).1,_,v,rfl⟩
  have h : B.card * (tails22 A J).card ≤ (plus A A).card :=
    (tailProd22 s.1 (inter_subset_right : B ⊆ J.powerset)).trans (card_le_card sub)
  have ap : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  have eq : ((plus A A).card:ℝ) = doubling A * A.card :=
    (div_mul_cancel₀ _ ap.ne').symm
  have v : (A.card:ℝ) ≤ 3200 * doubling A ^ 29 * B.card := by
    have w : (1/3200:ℝ) * A.card ≤ doubling A ^ 29 * B.card := firstCore5 a ne s
    linarith
  have hk := kOne22 s.1 ne
  apply (mul_le_mul_iff_right₀ ap).mp
  calc
    _ ≤ 3200 * doubling A ^ 29 * B.card * (tails22 A J).card :=
      mul_le_mul_of_nonneg_right v (by positivity)
    _ = 3200 * doubling A ^ 29 * (B.card * (tails22 A J).card:ℝ) := by ring
    _ ≤ 3200 * doubling A ^ 29 * ((plus A A).card:ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
    _ = _ := by rw [eq]; ring



variable {m : ℕ}
-- Rank the coordinates by order, with no restriction on their original labels.
theorem first23 (I : Word) (m : ℕ) (h : m ≤ I.card) :
    ∃ J ⊆ I, J.card = m ∧ ∀ i ∈ J, ∀ j ∈ I \ J, i < j := by
  induction m generalizing I with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ m ih =>
    have s : I.Nonempty := card_pos.mp (by omega)
    let a := I.min' s
    have p : a ∈ I := min'_mem I s
    obtain ⟨J,t,c,e⟩ := ih (I.erase a) (by rw [card_erase_of_mem p]; omega)
    have u : a ∉ J := fun h => notMem_erase _ _ (t h)
    refine ⟨insert a J,insert_subset p (t.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem u,c],?_⟩
    intro i hi j hj
    obtain ⟨v,w⟩ := mem_sdiff.mp hj
    rw [mem_insert,not_or] at w
    rcases mem_insert.mp hi with rfl|l
    · exact lt_of_le_of_ne (min'_le _ _ v) (Ne.symm w.1)
    exact e i l j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨w.1,v⟩,w.2⟩)

-- Count disjoint sums by retaining the chosen coordinates in the image.
theorem tally23 (u : ∀ y ∈ B, (y ∩ J).card ≤ d)
    (s : J.powersetCard r ⊆ A) :
    B.card * (J.card - d).choose r ≤ (plus A B).card * (d+r).choose r := by
  let P : Finset (Σ _ : Word, Word) := B.sigma fun y => (J \ y).powersetCard r
  let T := (plus A B).filter fun z => (z ∩ J).card ≤ d+r
  let Q : Finset (Σ _ : Word, Word) := T.sigma fun z => (z ∩ J).powersetCard r
  have lo : B.card * (J.card - d).choose r ≤ P.card := by
    rw [show B.card * (J.card - d).choose r = ∑ _y ∈ B, (J.card - d).choose r by simp]
    unfold P
    rw [card_sigma]
    refine sum_le_sum fun y hy => ?_
    rw [card_powersetCard]
    apply Nat.choose_le_choose
    have := u y hy
    have eq : J \ y = J \ (y ∩ J) := by
      ext i
      simp only [mem_sdiff,mem_inter]; tauto
    rw [eq,card_sdiff_of_subset inter_subset_right]
    omega
  have hi : Q.card ≤ (plus A B).card * (d+r).choose r := by
    refine le_trans (b := T.card * (d+r).choose r) ?_ (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _)))
    unfold Q
    rw [card_sigma,show T.card * (d+r).choose r = ∑ _z ∈ T, (d+r).choose r by simp]
    refine sum_le_sum fun z hz => ?_
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ (mem_filter.mp hz).2
  refine lo.trans (le_trans ?_ hi)
  let f : (Σ _ : Word, Word) → (Σ _ : Word, Word) := fun p => ⟨p.2 ∆ p.1,p.2⟩
  apply card_le_card_of_injOn f
  · rintro ⟨y,x⟩ h
    obtain ⟨hy,hx⟩ := mem_sigma.mp h
    obtain ⟨a,b⟩ := mem_powersetCard.mp hx
    have g : x ⊆ J := a.trans sdiff_subset
    have m := s (mem_powersetCard.mpr ⟨g,b⟩)
    have e : x ∆ y = x ∪ y := symmDiff_eq_union (disjoint_left.mpr
      (fun i p q => (mem_sdiff.mp (a p)).2 q))
    have t : (x ∆ y) ∩ J ⊆ (y ∩ J) ∪ x := by
      rw [e]
      intro i
      simp only [mem_inter,mem_union]; tauto
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨plusMem.mpr ⟨_,m,_,hy,rfl⟩,?_⟩,mem_powersetCard.mpr ⟨?_,b⟩⟩
    · exact ((card_le_card t).trans (card_union_le _ _)).trans (Nat.add_le_add (u y hy) b.le)
    exact subset_inter (show x ⊆ x ∆ y by rw [e]; exact subset_union_left) g
  have inv : Function.LeftInverse (fun p : (Σ _ : Word, Word) => ⟨p.2 ∆ p.1,p.2⟩) f := by
    rintro ⟨x,y⟩
    simp [f,symmDiff_symmDiff_cancel_left]
  exact inv.injective.injOn

theorem push23 (s: smd I A) (j : J ⊆ I) (l : ∀ i ∈ J, ∀ k ∈ I \ J, i < k)
    (t: z ∪ x ∈ A) (hz: z ⊆ J) (hx: x ⊆ I \ J)
    (hy: y ⊆ J) (h: y.card ≤ x.card) (d: Disjoint y z) : z ∪ y ∈ A := by
  induction y using Finset.induction_on generalizing x z with
  | empty => simpa using s.1 _ t z subset_union_left
  | @insert i y iy ih =>
    rw [card_insert_of_notMem iy] at h
    obtain ⟨k,p⟩ := card_pos.mp (show 0 < x.card by omega)
    have hi := hy (mem_insert_self _ _)
    have lk := hx p
    have q := s.2 _ t k (mem_union_right _ p) i (j hi) (l _ hi _ lk)
      (fun u => (mem_union.mp u).elim (disjoint_left.mp d (mem_insert_self _ _))
        (fun r => (mem_sdiff.mp (hx r)).2 hi))
    have kz: k ∉ z := fun u => (mem_sdiff.mp lk).2 (hz u)
    have e: insert i ((z ∪ x).erase k)=insert i z ∪ x.erase k := by
      ext w
      simp only [mem_insert,mem_erase,mem_union]
      grind
    rw [e] at q
    have dh: Disjoint y (insert i z) := by
      refine disjoint_left.mpr fun w a b => ?_
      rcases mem_insert.mp b with rfl|b
      · exact iy a
      exact disjoint_left.mp d (mem_insert_of_mem a) b
    have r := ih q (insert_subset hi hz) ((erase_subset _ _).trans hx)
      ((subset_insert _ _).trans hy) (by rw [card_erase_of_mem p];omega) dh
    simpa only [insert_union,union_insert] using r

theorem count23 (a : smd I A) (b : B ⊆ A) (e : ball I 1 ⊆ A)
    (w : ∀ x ∈ B, (x ∩ I).card ≤ d)
    (big : I.card * (d+2).choose 2 ≤ (m-d).choose 2) :
    (I.card - m - 1) * B.card ≤ 2 * (plus A B).card := by
  by_cases h : m ≤ I.card
  · obtain ⟨J,j,u,l⟩ := first23 I m h
    by_cases v : ∀ x ∈ B, (x ∩ (I \ J)).card ≤ 1
    · have sub : (I \ J).powersetCard 1 ⊆ A := by
        intro x t
        obtain ⟨p,q⟩ := mem_powersetCard.mp t
        exact e (mem_filter.mpr ⟨mem_powerset.mpr (p.trans sdiff_subset),q.le⟩)
      have t := tally23 v sub
      rw [card_sdiff_of_subset j,u,Nat.choose_one_right,Nat.choose_one_right,
        mul_comm B.card,mul_comm (plus A B).card] at t
      exact t
    push Not at v
    obtain ⟨x,p,q⟩ := v
    have sub : J.powersetCard 2 ⊆ A := by
      intro y t
      obtain ⟨f,g⟩ := mem_powersetCard.mp t
      have st := a.1 _ (b p) (x ∩ (I \ J)) inter_subset_left
      simpa using push23 (z:=∅) (x:=x ∩ (I \ J)) a j l (by simpa using st)
        (empty_subset _) inter_subset_right f (by omega) (by simp)
    have t := tally23 (fun y z => le_trans (card_le_card (inter_subset_inter (Subset.refl y) j)) (w y z)) sub
    rw [u] at t
    have t' := (Nat.mul_le_mul_left B.card big).trans t
    rw [←mul_assoc] at t'
    have small := Nat.le_of_mul_le_mul_right t' (Nat.choose_pos (by omega))
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (show I.card-m-1 ≤ I.card by omega)).trans (by omega)
  rw [show I.card-m-1=0 by omega,zero_mul]
  exact Nat.zero_le _

noncomputable def width23 (n d : ℕ) :=
  ⌈Real.sqrt n*((d:ℝ)+2)⌉₊+1+d

theorem area23 (n d : ℕ) : n * (d+2).choose 2 ≤ (width23 n d - d).choose 2 := by
  let m := ⌈Real.sqrt n*((d:ℝ)+2)⌉₊
  have le : n*(d+2)^2 ≤ m^2 := by
    have h : Real.sqrt n*((d:ℝ)+2) ≤ (m:ℝ) := Nat.le_ceil _
    have v := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at v
    exact_mod_cast v
  have e : width23 n d-d=m+1 := by unfold width23 m;omega
  rw [e,Nat.choose_two_right,Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [mul_assoc]
  calc
    _ ≤ n * ((d+2)*(d+2-1)) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ ≤ n * (d+2)^2 := by rw [sq];gcongr;omega
    _ ≤ m^2 := le
    _ ≤ (m+1)*(m+1-1) := by rw [sq, Nat.add_sub_cancel]; gcongr; omega


-- Control only the coordinates beyond the first floor(log₂ |A|).
theorem weight2 (a : A ⊆ I.powerset) (ne : A.Nonempty) (s : smd I A)
    (hk : 2 ≤ K) (h : doubling A ≤ K) (u : x ∈ A) :
    (x \ firstD I (Nat.log 2 A.card)).card ≤ ⌊42*Real.log K / Real.log 2⌋₊ := by
  let J := firstD I (Nat.log 2 A.card)
  have sub : (x \ J).powerset ⊆ tails22 A J := by
    intro y p
    have q := mem_powerset.mp p
    refine mem_image.mpr ⟨y,s.1 _ u _ (q.trans sdiff_subset),?_⟩
    ext i
    exact mem_sdiff.trans ⟨fun b => b.1,fun g => ⟨g,(mem_sdiff.mp (q g)).2⟩⟩
  have c := card_le_card sub
  rw [card_powerset] at c
  have hp := kOne22 s.1 ne
  have le : (2:ℝ)^(x \ J).card ≤ K^42 := by
    calc
      _ ≤ ((tails22 A J).card:ℝ) := by exact_mod_cast c
      _ ≤ 3200*(doubling A)^30 := firstCover4 a ne s
      _ ≤ K^12 * K^30 := mul_le_mul
        (le_trans (by norm_num : (3200:ℝ) ≤ 2^12) (pow_le_pow_left₀ (by norm_num) hk _))
        (pow_le_pow_left₀ (by linarith) h _) (by positivity) (by positivity)
      _ = _ := by ring
  have p := Real.log_le_log (by positivity) le
  rw [Real.log_pow,Real.log_pow] at p
  push_cast at p
  exact Nat.le_floor ((le_div_iff₀ (Real.log_pos (by norm_num))).mpr p)

theorem extent2 (a : A ⊆ I.powerset) (ne : A.Nonempty) (s : smd I A)
    (hk : 2 ≤ K) (h : doubling A ≤ K)
    (D : Word) (hd : D = A.biUnion id \ firstD I (Nat.log 2 A.card)) :
    (D.card:ℝ) ≤ 2*K + (width23 D.card ⌊42*Real.log K / Real.log 2⌋₊:ℝ) + 1 := by
  have di : D ⊆ I := by
    intro i hi
    rw [hd] at hi
    obtain ⟨x,p,q⟩ := mem_biUnion.mp (mem_sdiff.mp hi).1
    exact mem_powerset.mp (a p) q
  have sd : smd D A :=
    ⟨s.1, fun x b j pj i pi => s.2 x b j pj i (di pi)⟩
  have e : ball D 1 ⊆ A := by
    rw [←standardBall]
    intro x t
    rcases standardMem.mp t with rfl|⟨i,q,rfl⟩
    · obtain ⟨y,p⟩ := ne
      exact s.1 _ p _ (empty_subset _)
    rw [hd] at q
    obtain ⟨y,p,b⟩ := mem_biUnion.mp (mem_sdiff.mp q).1
    exact s.1 _ p _ (singleton_subset_iff.mpr b)
  let d := ⌊42*Real.log K / Real.log 2⌋₊
  let M := width23 D.card d
  have w : ∀ x ∈ A, (x ∩ D).card ≤ d := by
    intro x u
    refine le_trans (card_le_card ?_) (weight2 a ne s hk h u)
    rw [hd]
    exact fun i hi => mem_sdiff.mpr ⟨(mem_inter.mp hi).1,(mem_sdiff.mp (mem_inter.mp hi).2).2⟩
  have p := count23 sd (Subset.refl A) e w (area23 D.card d)
  have q : ((D.card - M - 1:ℕ):ℝ)*A.card ≤ 2*(plus A A).card := by exact_mod_cast p
  have ap : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  have t := (div_le_iff₀ ap).mp h
  have le : ((D.card - M - 1:ℕ):ℝ) ≤ 2*K := (mul_le_mul_iff_left₀ ap).mp (by linarith)
  have sub : (D.card:ℝ) ≤ ((D.card-M-1:ℕ):ℝ)+M+1 := by
    exact_mod_cast (show D.card ≤ D.card-M-1+M+1 by omega)
  exact sub.trans (by gcongr)

theorem linearError2 (hk : 2 ≤ K) (hn : 1 ≤ n) :
    (width23 n ⌊42*Real.log K / Real.log 2⌋₊:ℝ)+1 ≤ Real.sqrt n * (600 * Real.log K) := by
  have p := Real.log_le_log (by norm_num : (0:ℝ)<2) hk
  have q := Real.log_two_gt_d9
  have ss : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1:ℝ) ≤ n)
  let L := 42*Real.log K / Real.log 2
  have k : 1 ≤ L := by
    unfold L
    rw [le_div_iff₀ (Real.log_pos (by norm_num)),one_mul]
    linarith
  have lf : (⌊L⌋₊:ℝ) ≤ L := Nat.floor_le (by linarith)
  have lf' := Nat.ceil_lt_add_one (show (0:ℝ) ≤ Real.sqrt n*((⌊L⌋₊:ℝ)+2) by positivity)
  have y : 8*L ≤ 600 * Real.log K := by
    unfold L
    rw [←mul_div_assoc,div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left y (Real.sqrt_nonneg _))
  rw [width23]
  push_cast
  change (⌈Real.sqrt n*((⌊L⌋₊:ℝ)+2)⌉₊:ℝ)+1+(⌊L⌋₊:ℝ)+1 ≤ Real.sqrt n * (8 * L)
  nlinarith [mul_le_mul_of_nonneg_left lf (Real.sqrt_nonneg n)]

theorem rootBound2 (hk : 2 ≤ K)
    (t : (n:ℝ) ≤ 2*K + (width23 n ⌊42*Real.log K / Real.log 2⌋₊:ℝ) + 1) :
    (n:ℝ) ≤ 2*K + 721200 * Real.sqrt K * Real.log K := by
  have pk : 0 < K := by linarith
  have q := Real.log_pos (show 1<K by linarith)
  rcases Nat.eq_zero_or_pos n with e|hn
  · rw [e,Nat.cast_zero]; positivity
  have bound : (n:ℝ) ≤ 2*K + Real.sqrt n * (600 * Real.log K) := by
    linarith [linearError2 hk hn]
  have sn : Real.sqrt n ≤ 2*Real.sqrt K + 600*Real.log K := by
    by_contra! h
    have a : 2*Real.sqrt K < Real.sqrt n - 600*Real.log K := by linarith
    have b : 2*Real.sqrt K < Real.sqrt n := by linarith
    have u := mul_lt_mul_of_pos_left a (show 0 < Real.sqrt n by positivity)
    have v := mul_lt_mul_of_pos_right b (show 0 < 2*Real.sqrt K by positivity)
    nlinarith [Real.sq_sqrt pk.le,Real.sq_sqrt (Nat.cast_nonneg n)]
  have l : Real.log K ≤ 2*Real.sqrt K := by
    linarith [Real.log_sqrt pk.le,Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr pk)]
  have le : Real.sqrt n ≤ 1202 * Real.sqrt K := by linarith
  refine bound.trans ?_
  nlinarith [mul_le_mul_of_nonneg_right le q.le]

theorem room2 (hk : 2 ≤ K) :
    Fbound smd K (2^(2*K + 721200 * Real.sqrt K * Real.log K)) := by
  intro I A a ne s h
  let T := A.biUnion id
  let m := Nat.log 2 A.card
  let J := firstD I m
  let D := T \ J
  have sub : T ⊆ I := by
    intro i hi
    obtain ⟨x,p,g⟩ := mem_biUnion.mp hi
    exact mem_powerset.mp (a p) g
  have inside : A ⊆ T.powerset := fun x u => mem_powerset.mpr
    (fun i p => mem_biUnion.mpr ⟨_,u,p⟩)
  have af : affine T.powerset :=
    ⟨⟨∅,by simp⟩,plusIn (plusIn (Subset.refl _) (Subset.refl _)) (Subset.refl _)⟩
  refine ⟨T.powerset,powerset_mono.mpr sub,af,inside,?_⟩
  have le : T.card ≤ D.card+m := by
    have u : T ⊆ D ∪ J := by
      intro i t
      by_cases g : i ∈ J
      · exact mem_union_right _ g
      exact mem_union_left _ (mem_sdiff.mpr ⟨t,g⟩)
    exact ((card_le_card u).trans (card_union_le _ _)).trans (Nat.add_le_add_left (firstBound5 I m) _)
  have w := rootBound2 hk (extent2 a ne s hk h D rfl)
  have c : (2:ℝ)^m ≤ A.card := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt (card_pos.mpr ne))
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ (2:ℝ)^(D.card+m) := pow_le_pow_right₀ (by norm_num) le
    _ = (2:ℝ)^(D.card:ℝ)*2^m := by rw [Real.rpow_natCast,pow_add]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) w) c
      (by positivity) (by positivity)

-- [REPAIR] L118-122,L601-621: the proof uses only the weaker hypothesis H₁ ⊆ A in the finite-field count, so no one-coordinate ball assumption is needed for individual fibres. Apply the count to all tails at once. Use √n log n as stated at L563, obtaining the original error term. Both bounds use one constant.
theorem prove_claim_2 : Audit.A8402.claim_2 := by
  obtain ⟨c,p,b⟩ := prove_claim_1
  refine ⟨max (2*c) 721200,by positivity,?_⟩
  intro K hk
  have k : 1 ≤ K := by linarith
  have l := Real.log_pos (show 1 < K by linarith)
  have pk : 0 < K := by linarith
  have sq : 1 ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt k
  constructor
  · intro d h
    refine le_trans ?_ (b K k d h)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have w : Real.log (1+K) ≤ 2 * Real.log K := by
      have t := Real.log_le_log (by positivity : 0 < 1+K) (show 1+K ≤ K^2 by nlinarith)
      rw [Real.log_pow] at t
      exact_mod_cast t
    have m : 2*c ≤ max (2*c) 721200 * Real.sqrt K :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) sq)
    nlinarith [mul_le_mul_of_nonneg_right m l.le,mul_le_mul_of_nonneg_left w p.le]
  apply reduction
  intro I A a ne s h
  obtain ⟨V,v,f,t,u⟩ := room2 hk I A a ne s h
  refine ⟨V,v,f,t,u.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  gcongr
  exact le_max_right _ _

end Sub.S10384

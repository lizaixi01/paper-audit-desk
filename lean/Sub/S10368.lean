import Mathlib
import Audit.A8402

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10368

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
theorem logarithm22 {N : ℕ} (p : 0 < N) (h : 1 ≤ K)
    (u : (N:ℝ) ≤ 3200 * K^39 * 2^r) :
    Real.logb 2 N - 42 * Real.logb 2 K - 12 ≤ (r:ℝ) := by
  have pk : 0 < K := by linarith
  have v : (N:ℝ) ≤ 2^12 * K^42 * 2^r := by
    refine u.trans (mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by norm_num)) (by positivity))
    · norm_num
    · exact pow_le_pow_right₀ h (by decide)
  have t := Real.log_le_log (show (0:ℝ) < N by positivity) v
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow] at t
  unfold Real.logb
  have b : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  push_cast at t
  linarith

theorem near22 (hk : 1 ≤ K) (a : (2:ℝ)^j ≤ K^5*(base A j).card)
    (v : plus (plus A A) A ⊆ ball (range n) r) :
    (2:ℝ)^j ≤ 2 * K^15 * 2^r := by
  have pk : 0 < K := by linarith
  by_cases small : j ≤ r
  · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) small).trans
      (le_mul_of_one_le_left (by positivity) (by linarith [one_le_pow₀ (n:=15) hk]))
  let t := j-r-1
  have ht : t+1+r=j := by unfold t; omega
  have b : base A j ⊆ (range j).powerset := inter_subset_right
  have l : ¬ (2:ℝ)^(3*j) ≤ (2+Real.sqrt 5)^t * (base A j).card * (base A j).card * (base A j).card := by
    intro e
    obtain ⟨x,h,w⟩ := weakRadius (r:=t) b b b (by rw [card_range]; exact e)
    have u : x ∈ plus (plus A A) A := by
      obtain ⟨y,hy,z,hz,rfl⟩ := plusMem.mp h
      obtain ⟨g,hg,d,hd,rfl⟩ := plusMem.mp hy
      exact plusMem.mpr ⟨_,plusMem.mpr ⟨_,(mem_inter.mp hg).1,_,(mem_inter.mp hd).1,rfl⟩,_,
        (mem_inter.mp hz).1,rfl⟩
    have c := (mem_filter.mp (v u)).2
    rw [card_range] at w
    omega
  have pos : (0:ℝ) < (base A j).card :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) a) (by positivity)
  have e : (2:ℝ)^t ≤ K^15 := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < ((base A j).card:ℝ)^3 by positivity)).mp
    calc
      _ ≤ (2+Real.sqrt 5)^t * ((base A j).card:ℝ)^3 := by
        gcongr
        exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      _ ≤ (2:ℝ)^(3*j) := by convert (lt_of_not_ge l).le using 1; ring
      _ ≤ K^15 * ((base A j).card:ℝ)^3 := by
        rw [mul_comm 3,pow_mul]
        exact (pow_le_pow_left₀ (by positivity) a 3).trans_eq (by ring)
  calc
    (2:ℝ)^j = 2 * 2^t * 2^r := by rw [←ht,pow_add,pow_succ,mul_comm _ (2:ℝ)]
    _ ≤ _ := by gcongr

theorem narrow22 (hk : 1 ≤ K) (a : A ⊆ (range n).powerset) (ne : A.Nonempty)
    (s : smd (range n) A) (h : doubling A ≤ K) (v : plus (plus A A) A ⊆ ball (range n) r) :
    (A.card:ℝ) ≤ 3200 * K^39 * 2^r := by
  obtain ⟨j,_,u,q⟩ := boundary ne s.1 n
  have d := density s.1 ne hk h u
  have b : ((base A j).card:ℝ) ≤ 2^j := by
    have t : (base A j).card ≤ (range j).powerset.card := card_le_card inter_subset_right
    rw [card_powerset,card_range] at t
    exact_mod_cast t
  have p := b.trans (near22 hk d v)
  have z := tailSmall hk s a ne h q d
  calc
    _ ≤ ((base A j).card:ℝ) * (lastPart A j).card := by exact_mod_cast baseLast s.1 j
    _ ≤ (2 * K^15 * 2^r) * (1600 * K^24) := mul_le_mul p z (by positivity) (by positivity)
    _ = _ := by ring

theorem transfer22 (hk : 1 ≤ K) (a : A ⊆ (range n).powerset) (ne : A.Nonempty)
    (h : doubling A ≤ K) (v : plus (plus A A) A ⊆ ball (range n) r) :
    (A.card:ℝ) ≤ 3200 * K^39 * 2^r := by
  refine reduceThree a a a
    (fun X Y Z => X=Y → Y=Z → X.Nonempty → doubling X ≤ K →
      plus (plus X X) X ⊆ ball (range n) r → (X.card:ℝ) ≤ 3200*K^39*2^r)
      ?_ ?_ rfl rfl ne h v
  · intro X Y Z sx _ _ J j c ih
    rintro rfl rfl pn x t
    have e := compSz sx j
    have p : (comp (range n) J X).Nonempty := card_pos.mp (e.symm ▸ card_pos.mpr pn)
    have l := (prove_claim_12 _ J j X sx pn).trans x
    have q := compMono (range n) J t
    rw [ballPacked _ _ _ j c] at q
    rw [← e]
    exact ih rfl rfl p l ((tripleComp j sx sx sx).trans q)
  intro X Y Z sx _ _ sd _ _ _ _ pn x t
  exact narrow22 hk sx pn sd x t

-- [REPAIR] L118, L122, L167, L518-527: nonempty A and K≥1 express the domain of doubling. General finite coordinates are embedded in a longer interval by zero extension. Use the at-least form of L401 even at radius zero and direct initial segment bounds, obtaining the stated 42 with absolute constant 12.
theorem prove_claim_22 : Audit.A8402.claim_22 := by
  refine ⟨12, by norm_num, ?_⟩
  intro K hk I A a ne h r v
  let n := I.sup id+1
  have p : I ⊆ range n := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  have sub : I.powerset ⊆ (range n).powerset := powerset_mono.mpr p
  have q : ball I r ⊆ ball (range n) r := filter_subset_filter _ sub
  exact logarithm22 (card_pos.mpr ne) hk (transfer22 hk (a.trans sub) ne h (v.trans q))

def tails22 (A : Family) (J : Word) := A.image (fun x => x \ J)

theorem cover22 {b : ℝ} (a : A ⊆ I.powerset) (t : ((tails22 A J).card:ℝ) ≤ b) :
    coverBy I A J.powerset b := by
  refine ⟨tails22 A J,?_,t,?_⟩
  · intro z h
    obtain ⟨x,u,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp (a u)))
  intro x u
  refine plusMem.mpr ⟨x \ J,mem_image_of_mem _ u,x ∩ J,mem_powerset.mpr inter_subset_right,?_⟩
  rw [symmDiff_eq_union (disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2)]
  ext i
  simp only [mem_union,mem_sdiff,mem_inter]
  tauto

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

theorem large22 (hk : 1 ≤ K) (a : A ⊆ I.powerset) (ne : A.Nonempty)
    (h : doubling A ≤ K) (v : plus (plus A A) A ⊆ ball I r) :
    (A.card:ℝ) ≤ 3200 * K^39 * 2^r := by
  let n := I.sup id+1
  have p : I ⊆ range n := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  have sub : I.powerset ⊆ (range n).powerset := powerset_mono.mpr p
  have q : ball I r ⊆ ball (range n) r := filter_subset_filter _ sub
  exact transfer22 hk (a.trans sub) ne h (v.trans q)

theorem coverDown22 (a : A ⊆ I.powerset) (ne : A.Nonempty) (d : down A) :
    ∃ J ⊆ I, 2^J.card ≤ A.card ∧ coverBy I A J.powerset (3200*(doubling A)^46) := by
  let K := doubling A
  have hk := kOne22 d ne
  have pk : 1 ≤ K := hk
  have ap : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  have z : (∅:Word) ∈ A := by obtain ⟨x,t⟩ := ne; exact d _ t _ (empty_subset x)
  let T := plus (plus A A) A
  have e : T.Nonempty :=
    ⟨_,plusMem.mpr ⟨_,plusMem.mpr ⟨_,z,_,z,rfl⟩,_,z,rfl⟩⟩
  have inT : T ⊆ I.powerset := plusIn (plusIn a a) a
  obtain ⟨x,h,g⟩ := exists_max_image _ card e
  have u := large22 pk a ne le_rfl (show T ⊆ ball I x.card from
    fun y v => mem_filter.mpr ⟨inT v,g y v⟩)
  let m := Nat.log 2 A.card
  obtain ⟨J,j,l⟩ := exists_subset_card_eq (show min x.card m ≤ x.card from min_le_left _ _)
  have jc : 2^J.card ≤ A.card :=
    (Nat.pow_le_pow_right (by decide) (l.le.trans (min_le_right _ _))).trans
      (Nat.pow_log_le_self _ (Nat.ne_of_gt (card_pos.mpr ne)))
  refine ⟨J,j.trans (mem_powerset.mp (inT h)),jc,cover22 a ?_⟩
  have u' : (A.card:ℝ) ≤ 3200 * K^39 * 2^J.card := by
    rw [l]
    rcases le_total x.card m with le|le
    · rwa [min_eq_left le]
    rw [min_eq_right le]
    have b : (A.card:ℝ) ≤ 2^(m+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) A.card).le
    rw [pow_succ,mul_comm] at b
    exact b.trans (mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ (n:=39) pk]) (by positivity))
  have sub : J.powerset ⊆ T := fun _ t =>
    plusDown (plusDown d d) d _ h _ ((mem_powerset.mp t).trans j)
  have s : plus J.powerset A ⊆ plus (four A) A := by
    intro y m
    obtain ⟨p,hp,q,hq,rfl⟩ := plusMem.mp m
    exact plusMem.mpr ⟨p,plusMem.mpr ⟨_,sub hp,_,z,by simp⟩,_,hq,rfl⟩
  have w := (tailProd22 d (Subset.refl J.powerset)).trans (card_le_card s)
  rw [card_powerset] at w
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2^J.card by positivity)).mp
  calc
    _ ≤ ((plus (four A) A).card:ℝ) := by exact_mod_cast w
    _ ≤ K^5 * A.card := fiveBound ne le_rfl
    _ ≤ K^5 * (3200 * K^39 * 2^J.card) := mul_le_mul_of_nonneg_left u' (by positivity)
    _ = 2^J.card * (3200 * K^44) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pk (by decide : 44 ≤ 46)) (by norm_num))
      (by positivity)

-- [REPAIR] L118, L122, L199-201, L530-535. Use arbitrary finite coordinates and nonempty A. The printed statement assumes SMD. The stronger downset version used in its proof is established separately in coverDown22, with no change to the frozen claim.
theorem prove_claim_7 : Audit.A8402.claim_7 := by
  refine ⟨3200, by norm_num, ?_⟩
  intro I A a ne s
  exact coverDown22 a ne s.1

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

-- [REPAIR] L118, L167, L189-192: the ambient coordinates can be any finite ordered set by relabeling, and A is nonempty as required for doubling. The first floor(log₂ |A|) coordinates are retained. The proof uses direct counting of the disjoint translates instead of a covering lemma.
theorem prove_claim_5 : Audit.A8402.claim_5 := by
  refine ⟨3200, by norm_num, ?_⟩
  intro I A a ne s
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
  apply cover22 a
  apply (mul_le_mul_iff_right₀ ap).mp
  calc
    _ ≤ 3200 * doubling A ^ 29 * B.card * (tails22 A J).card :=
      mul_le_mul_of_nonneg_right v (by positivity)
    _ = 3200 * doubling A ^ 29 * (B.card * (tails22 A J).card:ℝ) := by ring
    _ ≤ 3200 * doubling A ^ 29 * ((plus A A).card:ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
    _ = _ := by rw [eq]; ring


variable {C : Family}

-- Compare each enlarged factor with its original size at the same scale.
theorem combine20 (c a b d u v w x y : ℝ)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (au : u ≤ a) (bv : v ≤ b) (dw : w ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : c*a*b*d ≤ x^3)
    (h1 : c*u*b*d ≤ y^3) (h2 : c*a*v*d ≤ y^3) (h3 : c*a*b*w ≤ y^3) :
    c*(a+u)*(b+v)*(d+w) ≤ (x+y)^3 := by
  by_cases hp : 0 < c*a*b*d
  · let z := (c*a*b*d) ^ ((3:ℕ):ℝ)⁻¹
    have hz : 0 ≤ z := by unfold z; positivity
    have he : z^3 = c*a*b*d := Real.rpow_inv_natCast_pow hp.le (by decide)
    have zx : z ≤ x :=
      (pow_le_pow_iff_left₀ hz hx (by decide : (3:ℕ) ≠ 0)).mp (he.le.trans h0)
    have scale (p q t : ℝ) (hn : 0 ≤ p) (hm : 0 ≤ q) (ht : 0 ≤ t)
        (h : q ≤ p) (e : z^3=t*p) (k : t*q ≤ y^3) :
        z*(p+q) ≤ (x+y)*p := by
      have small : z*q ≤ y*p := by
        apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
        calc
          _ = t*q*p*q^2 := by rw [mul_pow,e]; ring
          _ ≤ y^3*p*p^2 := by gcongr
          _ = _ := by ring
      rw [mul_add, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right zx hn) small
    have f := scale a u (c*b*d) ha hu (by positivity) au
      (by rw [he]; ring) (by convert h1 using 1; ring)
    have g := scale b v (c*a*d) hb hv (by positivity) bv
      (by rw [he]; ring) (by convert h2 using 1; ring)
    have j := scale d w (c*a*b) hd hw (by positivity) dw he h3
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = c*(z*(a+u))*(z*(b+v))*(z*(d+w)) := by rw [← he]; ring
      _ ≤ c*((x+y)*a)*((x+y)*b)*((x+y)*d) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ c*(a+a)*(b+b)*(d+d) := by gcongr
    _ = 8*(c*a*b*d) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hp)
    _ ≤ _ := by positivity


def lo20 (i : ℕ) (A : Family) : Family := A.filter fun x => i ∉ x

def hi20 (i : ℕ) (A : Family) : Family :=
  (A.filter fun x => i ∈ x).image fun x => x.erase i

theorem split20 (i : ℕ) (A : Family) :
    A.card = (lo20 i A).card + (hi20 i A).card := by
  have inj : Set.InjOn (fun x : Word => x.erase i) ↑(A.filter fun x => i ∈ x) := by
    intro x hx y hy h
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    simpa [insert_erase a, insert_erase b] using congrArg (fun z : Word => insert i z) h
  unfold lo20 hi20
  rw [card_image_of_injOn inj, add_comm]
  exact (card_filter_add_card_filter_not (s := A) (fun x => i ∈ x)).symm

theorem sub20 (a : A ⊆ (insert i I).powerset) :
    lo20 i A ⊆ I.powerset ∧ hi20 i A ⊆ I.powerset := by
  constructor
  · intro x hx
    obtain ⟨m,n⟩ := mem_filter.mp hx
    refine mem_powerset.mpr ?_
    intro j hj
    exact (mem_insert.mp ((mem_powerset.mp (a m)) hj)).resolve_left
      (fun e => n (e ▸ hj))
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    refine mem_powerset.mpr ?_
    intro j hj
    obtain ⟨e,m⟩ := mem_erase.mp hj
    exact (mem_insert.mp ((mem_powerset.mp (a (mem_filter.mp hy).1)) m)).resolve_left e

theorem small20 (i : ℕ) (d : down A) : hi20 i A ⊆ lo20 i A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨d y (mem_filter.mp hy).1 _ (erase_subset i y),notMem_erase _ _⟩

theorem addLo20 {A' B' : Family} (ha : A' ⊆ lo20 i A) (hb : B' ⊆ lo20 i B) :
    plus A' B' ⊆ lo20 i (plus A B) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := plusMem.mp hz
  obtain ⟨m,u⟩ := mem_filter.mp (ha hx)
  obtain ⟨n,v⟩ := mem_filter.mp (hb hy)
  exact mem_filter.mpr ⟨plusMem.mpr ⟨x,m,y,n,rfl⟩, by simp [mem_symmDiff,u,v]⟩

theorem addHi20 {A' B' : Family} (ha : A' ⊆ hi20 i A) (hb : B' ⊆ lo20 i B) :
    plus A' B' ⊆ hi20 i (plus A B) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := plusMem.mp hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (ha hx)
  obtain ⟨m,u⟩ := mem_filter.mp ht
  obtain ⟨n,v⟩ := mem_filter.mp (hb hy)
  refine mem_image.mpr ⟨t ∆ y,mem_filter.mpr ⟨plusMem.mpr ⟨t,m,y,n,rfl⟩,
    mem_symmDiff.mpr (Or.inl ⟨u,v⟩)⟩,?_⟩
  ext j
  by_cases h : j = i
  · subst j
    simp [mem_symmDiff,v]
  simp [mem_erase,h,mem_symmDiff]

theorem addHiR20 {A' B' : Family} (ha : A' ⊆ lo20 i A) (hb : B' ⊆ hi20 i B) :
    plus A' B' ⊆ hi20 i (plus A B) := by
  rw [swapPlus A' B',swapPlus A B]
  exact addHi20 hb ha


def sum20 (I : Word) (r : ℕ) (A B C : Family) :=
  plus (plus (plus A B) C) (ball I r)

theorem dense20 (a : A ⊆ I.powerset) (b : B ⊆ I.powerset) (c : C ⊆ I.powerset)
    (d : down A) (e : down B) (f : down C)
    (h : (2:ℝ)^(3*I.card) ≤ (2+Real.sqrt 5)^r*A.card*B.card*C.card) :
    (2:ℝ)^(3*I.card) ≤ ((sum20 I r A B C).card:ℝ)^3 := by
  obtain ⟨x,hx,l⟩ := weakRadius a b c h
  have sub := plusIn (plusIn a b) c
  have xi := mem_powerset.mp (sub hx)
  have s : I ∈ sum20 I r A B C := by
    refine plusMem.mpr ⟨x,hx,I \ x,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩,?_⟩
    · rw [card_sdiff_of_subset xi]
      omega
    ext u
    simp only [mem_symmDiff,mem_sdiff]
    have t : u ∈ x → u ∈ I := fun p => xi p
    tauto
  have lm := (prove_claim_13 I I (Subset.refl _) _ a _ b).2.1 d e
  have ln := (prove_claim_13 I I (Subset.refl _) _ (plusIn a b) _ c).2.1 lm f
  have dm := ((prove_claim_10 I _ (ballSub I r)).2.2.1.mp (ballPacked I r)).1
  have dt := (prove_claim_13 I I (Subset.refl _) _ sub _ (ballSub I r)).2.1 ln dm
  have tot : I.powerset ⊆ sum20 I r A B C := fun y p => dt I s y (mem_powerset.mp p)
  have hcard := card_le_card tot
  rw [card_powerset] at hcard
  rw [mul_comm 3,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcard) _

theorem ball20 (h : i ∉ I) (r : ℕ) :
    ball I r ⊆ lo20 i (ball (insert i I) r) := by
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  have t := mem_powerset.mp a
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
    (t.trans (subset_insert _ _)),b⟩,fun e => h (t e)⟩

noncomputable def f20 (r : ℕ) : ℝ := (2+Real.sqrt 5)^r / 8

def prop20 (I : Word) (r : ℕ) (A B C : Family) : Prop :=
  min (f20 r * A.card * B.card * C.card) ((2:ℝ)^(3*I.card)) ≤
    ((sum20 I r A B C).card:ℝ)^3

theorem induct20 (h : i ∉ I)
    (ih : ∀ X ⊆ I.powerset, ∀ Y ⊆ I.powerset, ∀ Z ⊆ I.powerset, prop20 I r X Y Z)
    (a : A ⊆ (insert i I).powerset) (b : B ⊆ (insert i I).powerset)
    (c : C ⊆ (insert i I).powerset) (d : down A) (e : down B) (f : down C)
    (small : (2+Real.sqrt 5)^r*A.card*B.card*C.card < (2:ℝ)^(3*(insert i I).card)) :
    prop20 (insert i I) r A B C := by
  have fa : lo20 i A ⊆ A := filter_subset _ _
  have fb : lo20 i B ⊆ B := filter_subset _ _
  have fc : lo20 i C ⊆ C := filter_subset _ _
  have k : 0 ≤ f20 r := by unfold f20; positivity
  have cap : f20 r * A.card * B.card * C.card ≤ (2:ℝ)^(3*I.card) := by
    rw [card_insert_of_notMem h,mul_add,mul_one,pow_add] at small
    unfold f20
    linarith
  have bound {X Y Z T : Family} (xa : X ⊆ I.powerset) (yb : Y ⊆ I.powerset)
      (zc : Z ⊆ I.powerset) (u : X ⊆ A) (v : Y ⊆ B) (w : Z ⊆ C)
      (ss : sum20 I r X Y Z ⊆ T) : f20 r * X.card * Y.card * Z.card ≤ (T.card:ℝ)^3 := by
    have low := ih X xa Y yb Z zc
    have limit : f20 r * X.card * Y.card * Z.card ≤ (2:ℝ)^(3*I.card) := by
      refine le_trans ?_ cap
      gcongr
    unfold prop20 at low
    rw [min_eq_left limit] at low
    exact low.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast card_le_card ss) 3)
  obtain ⟨a₀,a₁⟩ := sub20 a
  obtain ⟨b₀,b₁⟩ := sub20 b
  obtain ⟨c₀,c₁⟩ := sub20 c
  have da := small20 i d
  have eb := small20 i e
  have fc' := small20 i f
  let U := sum20 (insert i I) r A B C
  have s := ball20 h r
  refine le_trans (min_le_left _ _) ?_
  change _ ≤ (U.card:ℝ)^3
  rw [split20 i U,split20 i A,split20 i B,split20 i C]
  push_cast
  refine combine20 _ _ _ _ _ _ _ _ _ k (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast card_le_card da)
    (by exact_mod_cast card_le_card eb) (by exact_mod_cast card_le_card fc')
    (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · exact bound a₀ b₀ c₀ fa fb fc (addLo20 (addLo20
      (addLo20 (Subset.refl _) (Subset.refl _)) (Subset.refl _)) s)
  · exact bound a₁ b₀ c₀ (da.trans fa) fb fc (addHi20 (addHi20
      (addHi20 (Subset.refl _) (Subset.refl _)) (Subset.refl _)) s)
  · exact bound a₀ b₁ c₀ fa (eb.trans fb) fc (addHi20 (addHi20
      (addHiR20 (Subset.refl _) (Subset.refl _)) (Subset.refl _)) s)
  · exact bound a₀ b₀ c₁ fa fb (fc'.trans fc) (addHi20 (addHiR20
      (addLo20 (Subset.refl _) (Subset.refl _)) (Subset.refl _)) s)

theorem lift20 (a : A ⊆ I.powerset) (b : B ⊆ I.powerset) (c : C ⊆ I.powerset)
    {J : Word} (j : J ⊆ I) (t : J.card ≤ 2)
    (h : prop20 I r (comp I J A) (comp I J B) (comp I J C)) : prop20 I r A B C := by
  unfold prop20 at h ⊢
  rw [compSz a j,compSz b j,compSz c j] at h
  have sub : sum20 I r (comp I J A) (comp I J B) (comp I J C) ⊆
      comp I J (sum20 I r A B C) := by
    intro x hx
    apply plusComp j (plusIn (plusIn a b) c) (ballSub I r)
    obtain ⟨p,hp,y,hy,rfl⟩ := plusMem.mp hx
    refine plusMem.mpr ⟨p,tripleComp j a b c hp, y,?_,rfl⟩
    rwa [ballPacked I r J j t]
  have hh := card_le_card sub
  unfold sum20 at hh
  rw [compSz (plusIn (plusIn (plusIn a b) c) (ballSub I r)) j] at hh
  exact h.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hh) _)

-- [REPAIR] L122,L323-325,L425,L439-444: take the discrete Hamming radius as in the r-th counter argument, allowing also r>|I| with the whole cube as ball. Finite natural coordinate labels may include zero by relabeling. We cube both nonnegative sides equivalently.
-- [REPAIR] In the proof L469 the complementary case to L467 uses >, not <. We prove full coverage at the weaker threshold in L462 with weakRadius (non-strict distance suffices). This changes no hypothesis or constant in the proposition.
theorem prove_claim_20 : Audit.A8402.claim_20 := by
  intro I r
  suffices ∀ J : Word, ∀ X ⊆ J.powerset, ∀ Y ⊆ J.powerset, ∀ Z ⊆ J.powerset, prop20 J r X Y Z by
    intro X a Y b Z c
    have h := this I X a Y b Z c
    unfold prop20 f20 sum20 at h
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div] at h
    exact h
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro X a Y b Z c
    by_cases h : (X ×ˢ Y ×ˢ Z).Nonempty
    · obtain ⟨⟨x,y,z⟩,m⟩ := h
      simp only [mem_product] at m
      have he : (∅:Word) ∈ ball ∅ r := by simp [ball]
      have hc := card_pos.mpr (show (sum20 ∅ r X Y Z).Nonempty from
        ⟨_,plusMem.mpr ⟨_,plusMem.mpr ⟨_,plusMem.mpr ⟨x,m.1,y,m.2.1,rfl⟩,z,m.2.2,rfl⟩,∅,he,rfl⟩⟩)
      refine le_trans (min_le_right _ _) ?_
      simp only [card_empty,mul_zero,pow_zero]
      exact one_le_pow₀ (by exact_mod_cast hc)
    have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    rw [card_product,card_product] at zero
    simp only [Nat.mul_eq_zero] at zero
    refine le_trans (min_le_left _ _) ?_
    rcases zero with hx|hy|hz <;> simp [*] <;> positivity
  | @insert i J e ih =>
    intro X a Y b Z c
    refine reduceThree a b c (prop20 (insert i J) r) (fun _ _ _ s t u _ j l => lift20 s t u j l) ?_
    intro X Y Z s t u d f g
    rcases lt_or_ge ((2+Real.sqrt 5)^r*X.card*Y.card*Z.card) ((2:ℝ)^(3*(insert i J).card)) with h|h
    · exact induct20 e ih s t u d.1 f.1 g.1 h
    exact le_trans (min_le_right _ _) (dense20 s t u d.1 f.1 g.1 h)

end Sub.S10368

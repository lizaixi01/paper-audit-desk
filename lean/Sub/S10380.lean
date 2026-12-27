import Mathlib
import Audit.A7865

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10380

open Finset Audit.A7865
open scoped Classical
variable {f : SeqZ} {d k n m r b z h i j a t u v x y l p q : ℕ} {S T A B : Finset ℕ}

def neg11 (f : SeqZ) (S : Finset ℕ) := S.filter fun x => f x = -1
def pos11 (f : SeqZ) (S : Finset ℕ) := S.filter fun x => f x = 1
def c11 (f : SeqZ) (S : Finset ℕ) := (neg11 f S).card

theorem nm11 : x ∈ neg11 f S ↔ x ∈ S ∧ f x = -1 := mem_filter
theorem pm11 : x ∈ pos11 f S ↔ x ∈ S ∧ f x = 1 := mem_filter

theorem mono11 (sub : S ⊆ T) (f : SeqZ) : c11 f S ≤ c11 f T :=
  card_le_card (filter_subset_filter _ sub)

theorem cover11 (sg : signSeq f n) (sn : S ⊆ range n) :
    (neg11 f S) ∪ (pos11 f S) = S := by
  ext x
  simp only [mem_union,nm11,pm11]
  exact ⟨fun h => h.elim And.left And.left,fun hx =>
    (sg x (mem_range.mp (sn hx))).imp (fun e => ⟨hx,e⟩) (fun e => ⟨hx,e⟩)⟩

theorem counts11 (sg : signSeq f n) (sn : S ⊆ range n) :
    c11 f S + (pos11 f S).card = S.card := by
  have ds : Disjoint (neg11 f S) (pos11 f S) := disjoint_left.mpr fun x a b => by
    have := (nm11.mp a).2; have := (pm11.mp b).2; omega
  rw [c11, ←card_union_of_disjoint ds,cover11 sg sn]

theorem weight11 (sg : signSeq f n) (sn : S ⊆ range n) :
    ∑ x ∈ S, f x = (S.card:ℤ) - 2 * c11 f S := by
  have per (i) (hi : i ∈ S) :
      f i = 1 - 2 * (if f i = -1 then (1:ℤ) else 0) := by
    rcases sg i (mem_range.mp (sn hi)) with e|e <;> norm_num [e]
  rw [sum_congr rfl per,sum_sub_distrib,←mul_sum,sum_boole]
  simp [c11,neg11]

theorem sum11 (sg : signSeq f n) :
    win f 0 n = (n:ℤ) - 2 * c11 f (range n) := by
  simpa [win] using weight11 sg (Subset.refl (range n))

theorem sub11 (l : t ≤ n) : Ico a t ⊆ range n :=
  fun _ h => mem_range.mpr ((mem_Ico.mp h).2.trans_le l)

theorem cat11 (f : SeqZ) (a t u : ℕ) (h : a ≤ t) (j : t ≤ u) :
    c11 f (Ico a u) = c11 f (Ico a t) + c11 f (Ico t u) := by
  have ds : Disjoint (neg11 f (Ico a t)) (neg11 f (Ico t u)) :=
    disjoint_left.mpr fun x a b => by
      have := mem_Ico.mp (nm11.mp a).1
      have := mem_Ico.mp (nm11.mp b).1
      omega
  rw [c11,c11,c11,←card_union_of_disjoint ds]
  congr 1
  ext x
  simp only [mem_union,nm11,mem_Ico]
  grind

theorem slide11 (hd : 0 < d) (ls : S ⊆ range (t+1)) (_m : t ∈ S)
    (ns : nearGaps S d) (hole : x ∉ S) (nxt : x+1 ∈ S) :
    nearGaps (insert x (S.erase t)) d := by
  intro a ha b hb ab g
  have u := mem_range.mp (ls nxt)
  rcases mem_insert.mp ha with he|h
  · subst a
    by_cases e : x+1=t
    · have := mem_range.mp (ls (mem_of_mem_erase (mem_of_mem_insert_of_ne hb (by omega))))
      have := (mem_erase.mp (mem_of_mem_insert_of_ne hb (by omega))).1
      omega
    have := g _ (mem_insert_of_mem (mem_erase.mpr ⟨e,nxt⟩)) (show x<x+1 by omega)
    omega
  have aS := mem_of_mem_erase h
  rcases mem_insert.mp hb with e|h'
  · subst b
    have : x+1 ≤ a+d := by
      apply ns a aS _ nxt (by omega)
      intro z hz az
      by_cases eq : z=t
      · omega
      have := g _ (mem_insert_of_mem (mem_erase.mpr ⟨eq,hz⟩)) az
      have : z ≠ x := fun e => hole (e ▸ hz)
      omega
    omega
  refine ns a aS b (mem_of_mem_erase h') ab ?_
  intro z hz az
  by_cases e : z=t
  · have := mem_range.mp (ls (mem_of_mem_erase h'));omega
  exact g _ (mem_insert_of_mem (mem_erase.mpr ⟨e,hz⟩)) az

-- [REPAIR] Proof only, L574-578 and L646. Use interpolation only for the even k of L585, proving connectivity by replacing a maximal index with a missing predecessor.
theorem color11 (sg : signSeq f n) (hd : 0 < d) (nz : ¬ hasZero n d (2*h) f)
    (g : gBlock n d (2*h) S) :
    c11 f S < h ↔ c11 f (range (2*h)) < h := by
  have bad (A) (b : gBlock n d (2*h) A) : c11 f A ≠ h := by
    intro e
    apply nz
    exact ⟨A,b,by rw [weight11 sg b.1,b.2.1,e];push_cast;ring⟩
  suffices ∀ t, ∀ A, gBlock n d (2*h) A → A ⊆ range t →
      (c11 f A < h ↔ c11 f (range (2*h)) < h) from this n S g g.1
  intro t
  induction t with
  | zero =>
    intro A a sub
    have := card_le_card sub
    rw [card_range,a.2.1] at this
    rw [eq_of_subset_of_card_le sub (by rw [card_range,a.2.1];omega), show 2*h=0 by omega]
  | succ t ih =>
    intro A a sub
    by_cases eq : A=range (t+1)
    · have : 2*h=t+1 := by rw [←a.2.1,eq,card_range]
      rw [eq,this]
    by_cases e : t ∈ A
    · have ne : (range (t+1) \ A).Nonempty := by
        by_contra m
        exact eq (Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp m)))
      let x := (range (t+1) \ A).max' ne
      obtain ⟨u,v⟩ := mem_sdiff.mp (max'_mem _ ne)
      change x ∉ A at v
      have xl : x < t := by
        have : x < t+1 := mem_range.mp u
        exact lt_of_le_of_ne (by omega) (fun h => v (h.symm ▸ e))
      have w : x+1 ∈ A := by
        by_contra z
        have : x+1 ≤ x := le_max' _ _ (mem_sdiff.mpr ⟨mem_range.mpr (by omega),z⟩)
        omega
      let B := insert x (A.erase t)
      have p : x ∉ A.erase t := fun z => v (mem_of_mem_erase z)
      have b : gBlock n d (2*h) B := by
        refine ⟨insert_subset (mem_range.mpr (xl.trans (mem_range.mp (a.1 e))))
          ((erase_subset _ _).trans a.1),?_,slide11 hd sub e a.2.2 v w⟩
        unfold B
        rw [card_insert_of_notMem p]
        exact (card_erase_add_one e).trans a.2.1
      have s : B ⊆ range t := by
        apply insert_subset (mem_range.mpr xl)
        intro j hj
        obtain ⟨n,j'⟩ := mem_erase.mp hj
        have := mem_range.mp (sub j')
        exact mem_range.mpr (by omega)
      rw [←ih B b s]
      have ma := bad A a
      have mb := bad B b
      have ya := weight11 sg a.1
      have yb := weight11 sg b.1
      rw [a.2.1,←sum_erase_add _ _ e] at ya
      rw [b.2.1,show B = insert x (A.erase t) from rfl,sum_insert p] at yb
      have hx := sg x (xl.trans (mem_range.mp (a.1 e)))
      have ht := sg t (mem_range.mp (a.1 e))
      unfold B at mb ⊢
      omega
    refine ih A a ?_
    intro j hj
    have := mem_range.mp (sub hj)
    have : j ≠ t := fun e' => e (e' ▸ hj)
    exact mem_range.mpr (by omega)

theorem small11 (sg : signSeq f n) (hd : 2 ≤ d) (hz : 2 ≤ z)
    (size : n = (d+1)*(m+1)*z) (tot : c11 f (range n) = (m+1)*z)
    (nz : ¬ hasZero n d (2*(z+1)) f) :
    ∀ S, gBlock n d (2*(z+1)) S → c11 f S ≤ z := by
  let k := 2*(z+1)
  have l : (m+1)*k ≤ n := by
    rw [size,mul_assoc (d+1),mul_left_comm (d+1)]
    apply Nat.mul_le_mul_left
    unfold k
    nlinarith
  have eq (S) (g : gBlock n d k S) := color11 sg (by omega) nz g
  suffices c11 f (range k) < z+1 from fun S g => Nat.le_of_lt_succ ((eq S g).mpr this)
  by_contra! hbad
  have per (a) (b : a+k ≤ n) : z+1 ≤ c11 f (Ico a (a+k)) := by
    by_contra! e
    apply (not_lt.mpr hbad)
    apply (eq _ _).mp e
    refine ⟨sub11 b,by simp,?_⟩
    intro x hx y hy lt h
    have := mem_Ico.mp hx
    have := mem_Ico.mp hy
    have := h (x+1) (mem_Ico.mpr (by omega)) (by omega)
    omega
  have many (i) (p : i*k ≤ n) : i*(z+1) ≤ c11 f (Ico 0 (i*k)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul] at p
      rw [Nat.succ_mul,Nat.succ_mul,cat11 f 0 (i*k) _ (by omega) (by omega)]
      exact add_le_add (ih (by omega)) (per _ p)
  have v := (many _ l).trans (mono11 (sub11 l) f)
  rw [tot,Nat.mul_add,mul_one] at v
  omega

theorem cap11 (small : ∀ S, gBlock n d (2*(z+1)) S → c11 f S ≤ z)
    (hd : 2 ≤ d) (wa : b = z+d*(z+2)) (len : a+b ≤ n) :
    c11 f (Ico a (a+b)) ≤ z := by
  by_contra! e
  let J := Ico a (a+b)
  obtain ⟨F,sub,cc⟩ := exists_subset_card_eq (show z+1 ≤ (neg11 f J).card from e)
  have sj : F ⊆ J := sub.trans (filter_subset _ _)
  have jj : J.card = b := by simp [J]
  obtain ⟨i,lt,v⟩ := smallestFibre (J \ F) (show 0 < d by omega)
  let U := (J \ F).filter fun x => x%d=i
  have cu := card_sdiff_add_card_eq_card sj
  have lu : U.card ≤ z+1 := by
    by_contra! m
    have h := Nat.mul_le_mul_left d (show z+2 ≤ U.card from m)
    exact (not_lt.mpr (h.trans v)) (by omega)
  have sj' : F ∪ U ⊆ J := union_subset sj ((filter_subset _ _).trans sdiff_subset)
  obtain ⟨A,sA,aj,ca⟩ := exists_subsuperset_card_eq sj'
    (show (F ∪ U).card ≤ 2*(z+1) by have := card_union_le F U;omega)
    (by nlinarith)
  have aF : F ⊆ neg11 f A := by
    intro x hx
    exact nm11.mpr ⟨sA (mem_union_left _ hx),(nm11.mp (sub hx)).2⟩
  have r : z+1 ≤ c11 f A := cc ▸ card_le_card aF
  suffices gBlock n d (2*(z+1)) A from (not_lt.mpr (small A this)) r
  refine ⟨aj.trans (sub11 len),ca,?_⟩
  let L := A ∪ (range a)
  have lL : L ⊆ range (a+b) := union_subset (aj.trans (sub11 le_rfl))
    (range_mono (by omega))
  have keep (j) (h : j < a+b) (c : j%d=i) : j ∈ L := by
    by_cases e : j < a
    · exact mem_union_right _ (mem_range.mpr e)
    apply mem_union_left
    apply sA
    by_cases w : j ∈ F
    · exact mem_union_left _ w
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,h⟩,w⟩,c⟩)
  intro x hx y hy xy step
  refine gapByResidue (by omega) lt lL keep x (mem_union_left _ hx) y
    (mem_union_left _ hy) xy ?_
  intro j hj jx
  rcases mem_union.mp hj with p|p
  · exact step j p jx
  have := mem_range.mp p
  have := (mem_Ico.mp (aj hx)).1
  omega

theorem short11 (cap : ∀ a, a+b ≤ n → c11 f (Ico a (a+b)) ≤ z)
    (bn : b ≤ n) (vn : v ≤ n) (wid : v ≤ u+b) :
    c11 f (Ico u v) ≤ z := by
  apply le_trans _ (cap (min u (n-b)) (by omega))
  apply mono11
  intro j hj
  have := mem_Ico.mp hj
  exact mem_Ico.mpr (by omega)

def R11 (b r i : ℕ) := Ico (i*b) (i*b+r)
def T11 (b r i : ℕ) := Ico (i*b+r) ((i+1)*b)

theorem far11 (l : i ≤ j) : i*b ≤ j*b := Nat.mul_le_mul_right _ l

theorem layout11 (cap : ∀ a, a+b ≤ n → c11 f (Ico a (a+b)) ≤ z)
    (bn : b ≤ n) (sz : n=m*b+r) (rb : r ≤ b) (tot : c11 f (range n)=(m+1)*z)
    (sg : signSeq f n) :
    (∀ i ≤ m, c11 f (R11 b r i) = z) ∧
    (∀ i < m, ∀ x ∈ T11 b r i, f x = 1) := by
  have many (a t) (p : a+t*b ≤ n) : c11 f (Ico a (a+t*b)) ≤ t*z := by
    induction t with
    | zero => simp [c11,neg11]
    | succ t ih =>
      rw [Nat.succ_mul, ←add_assoc] at p
      rw [Nat.succ_mul,←add_assoc,Nat.succ_mul,cat11 f a (a+t*b) _ (by omega) (by omega)]
      exact add_le_add (ih (by omega)) (cap _ p)
  have per (i) (hi : i ≤ m) : c11 f (R11 b r i) = z := by
    have inb : i*b+r ≤ n := by have := far11 (b:=b) hi;omega
    refine le_antisymm (short11 cap bn inb (by omega)) ?_
    have tail : i*b+r+(m-i)*b=n := by
      rw [Nat.sub_mul];have := far11 (b:=b) hi;omega
    have a := many 0 i (by omega)
    have c := many (i*b+r) (m-i) tail.le
    rw [tail,Nat.sub_mul] at c
    rw [zero_add] at a
    rw [←Nat.Ico_zero_eq_range, cat11 f 0 (i*b) _ (by omega) (by omega),
      cat11 f (i*b) (i*b+r) n (by omega) inb,Nat.succ_mul] at tot
    have := far11 (b:=z) hi
    unfold R11
    omega
  refine ⟨per,?_⟩
  intro i hi x hx
  have endi : (i+1)*b ≤ n := (far11 hi).trans (by omega)
  have st : i*b+r ≤ (i+1)*b := by rw [Nat.succ_mul];omega
  have u := cap (i*b) (by rw [←Nat.succ_mul]; exact endi)
  rw [←Nat.succ_mul,cat11 f _ (i*b+r) _ (by omega) st] at u
  have v := per i hi.le
  rcases sg x (mem_range.mp (sub11 endi hx)) with e|e
  · have w : 0 < c11 f (T11 b r i) := card_pos.mpr ⟨x,nm11.mpr ⟨hx,e⟩⟩
    unfold T11 at w
    unfold R11 at v
    omega
  exact e

theorem total11 (sz : n=m*b+r) (rb : r ≤ b)
    (per : ∀ i ≤ m, c11 f (R11 b r i) = z)
    (pos : ∀ i < m, ∀ x ∈ T11 b r i, f x = 1) :
    c11 f (range n) = (m+1)*z := by
  unfold R11 at per
  unfold T11 at pos
  have many (i) (hi : i ≤ m) : c11 f (Ico 0 (i*b)) = i*z := by
    induction i with
    | zero => simp [c11,neg11]
    | succ i ih =>
      have ht : c11 f (T11 b r i) = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro x hx
        have := pos i hi x (nm11.mp hx).1
        have := (nm11.mp hx).2
        omega
      unfold T11 at ht
      have e := per i (by omega)
      rw [cat11 f 0 (i*b) _ (by omega) (by rw [Nat.succ_mul];omega),
        cat11 f (i*b) (i*b+r) _ (by omega) (by rw [Nat.succ_mul];omega),
        ih (by omega), e,ht,Nat.succ_mul,add_zero]
  rw [sz,←Nat.Ico_zero_eq_range,cat11 f 0 (m*b) _ (by omega) (by omega),
    many m le_rfl,per m le_rfl,Nat.succ_mul]

def mid11 (f : SeqZ) (A T B : Finset ℕ) :=
  (A ∪ T ∪ B).filter fun x => f x = -1 ∧ (∃ y ∈ pos11 f A, y < x) ∧
    ∃ z ∈ pos11 f B, x < z

-- [REPAIR] L510 specifies the maximal positive block. Require it to contain T_i as explicitly stipulated in L698. The proof constructs the unique largest such interval.
def allow11 (f : SeqZ) (A T B W : Finset ℕ) :=
  W ⊆ A ∪ T ∪ B ∧ T ⊆ W ∧ consecutive W ∧ ∀ x ∈ W, f x = 1

def pair11 (f : SeqZ) (d z : ℕ) (A T B : Finset ℕ) :=
  ∃ W, allow11 f A T B W ∧ (∀ U, allow11 f A T B U → U ⊆ W) ∧
    (¬ consecutive (pos11 f A) → d ≤ (W \ T).card) ∧
    (consecutive (pos11 f A) → Disjoint A W → consecutive (pos11 f B) ∧
      (mid11 f A T B).card ≤ z)

-- Every intervening interval of d places contains at least one selected point.
theorem hit11 (g : nearGaps S d) (_da : 0 < d) (u : x ∈ S) (v : y ∈ S)
    (p : x < a) (q : a ≤ y) : ∃ j ∈ S, a ≤ j ∧ j < a+d := by
  have nl : (S.filter fun t => t < a).Nonempty := ⟨x,mem_filter.mpr ⟨u,p⟩⟩
  have nr : (S.filter fun t => a ≤ t).Nonempty := ⟨y,mem_filter.mpr ⟨v,q⟩⟩
  obtain ⟨l,hl,ml⟩ := exists_max_image _ id nl
  obtain ⟨r,hr,mr⟩ := exists_min_image _ id nr
  obtain ⟨ls,la⟩ := mem_filter.mp hl
  obtain ⟨rs,ar⟩ := mem_filter.mp hr
  have : r ≤ l+d := by
    apply g l ls r rs (by omega)
    intro j hj lj
    by_cases e : j < a
    · exact (lj.not_ge (ml j (mem_filter.mpr ⟨hj,e⟩))).elim
    exact mr j (mem_filter.mpr ⟨hj,le_of_not_gt e⟩)
  exact ⟨r,rs,ar,by omega⟩

theorem cross11 (g : nearGaps S d) (hd : 0 < d) (u : x ∈ S) (v : y ∈ S)
    (p : x < a) (q : t ≤ y) (width : a+h*d ≤ t) :
    h ≤ (S ∩ Ico a t).card := by
  have per (j) (hj : j ∈ range h) : ∃ w ∈ S, a+j*d ≤ w ∧ w < a+(j+1)*d := by
    have := far11 (b:=d) (show j+1 ≤ h from mem_range.mp hj)
    rw [Nat.succ_mul] at this ⊢
    rw [←add_assoc]
    exact hit11 g hd u v (by omega) (by omega)
  choose! t' ht h1 h2 using per
  have lt (i) (hi : i ∈ range h) (j) (hj : j ∈ range h) (ij : i<j) : t' i < t' j := by
    have := far11 (b:=d) (show i+1 ≤ j from ij)
    have := h2 i hi
    have := h1 j hj
    omega
  rw [← card_range h]
  refine card_le_card_of_injOn t' ?_ ?_
  · intro j hj
    have := far11 (b:=d) (show j+1 ≤ h from mem_range.mp hj)
    have := h2 j hj
    have := h1 j hj
    exact mem_inter.mpr ⟨ht _ hj,mem_Ico.mpr (by omega)⟩
  intro i hi j hj eq
  rcases lt_trichotomy i j with l|l|l
  · exact ((lt i hi j hj l).ne eq).elim
  · exact l
  exact ((lt j hj i hi l).ne eq.symm).elim

theorem tight11 (sg : signSeq f n) (vn : v ≤ n)
    (cnt : (pos11 f (Ico u v)).card = d)
    (ct : ¬consecutive (pos11 f (Ico u v))) :
    nearGaps (neg11 f (Ico u v)) d := by
  intro x hx y hy lt next
  by_contra! gt
  have sub : Ioo x y ⊆ pos11 f (Ico u v) := by
    intro j hj
    have := mem_Ioo.mp hj
    have := mem_Ico.mp (nm11.mp hx).1
    have := mem_Ico.mp (nm11.mp hy).1
    have mem : j ∈ Ico u v := mem_Ico.mpr (by omega)
    refine pm11.mpr ⟨mem,?_⟩
    rcases sg j (by omega) with e|e
    · have := next j (nm11.mpr ⟨mem,e⟩) (by omega)
      omega
    exact e
  have eq := eq_of_subset_of_card_le sub (by rw [cnt,Nat.card_Ioo];omega)
  apply ct
  rw [←eq]
  intro i a j b k x y
  have := mem_Ioo.mp a
  have := mem_Ioo.mp b
  exact mem_Ioo.mpr (by omega)

theorem join11 (a : nearGaps A d) (b : nearGaps B d)
    (p : x ∈ A) (q : y ∈ B) (mx : ∀ j ∈ A, j ≤ x) (my : ∀ j ∈ B, y ≤ j)
    (l : x < y) (w : y ≤ x+d) : nearGaps (A ∪ B) d := by
  intro i hi j hj ij step
  rcases mem_union.mp hi with u|u <;> rcases mem_union.mp hj with v|v
  · exact a _ u _ v ij (fun k hk => step k (mem_union_left _ hk))
  · have ir := mx i u
    have jl := my j v
    have jy := step y (mem_union_right _ q) (by omega)
    rcases ir.eq_or_lt with e|e
    · omega
    have := step x (mem_union_left _ p) e
    omega
  · have := mx j v;have := my i u;omega
  exact b _ u _ v ij (fun k hk => step k (mem_union_right _ hk))

theorem one11 (x d : ℕ) : nearGaps {x} d := by
  intro i a j b l
  rw [mem_singleton.mp a,mem_singleton.mp b] at l
  exact (lt_irrefl _ l).elim

theorem bridge11 (hd : 0 < d) (a : nearGaps A d) (b : nearGaps B d)
    (p : x ∈ A) (q : y ∈ B) (mx : ∀ j ∈ A, j ≤ x) (my : ∀ j ∈ B, y ≤ j)
    (u : A ⊆ range n) (v : B ⊆ range n)
    (l : x+h*d < y) (w : y ≤ x+(h+1)*d) :
    ∃ U, A ∪ B ⊆ U ∧ U ⊆ range n ∧ U.card = A.card+B.card+h ∧ nearGaps U d := by
  induction h generalizing x A with
  | zero =>
    simp only [zero_mul,zero_add,one_mul,add_zero] at l w ⊢
    have dis : Disjoint A B := disjoint_left.mpr fun j s t => by
      have := mx j s; have := my j t; omega
    exact ⟨A ∪ B,Subset.refl _,union_subset u v,card_union_of_disjoint dis,join11 a b p q mx my l w⟩
  | succ h ih =>
    rw [Nat.succ_mul] at l w
    let F : Finset ℕ := {x+d}
    have ma (j) (hj : j ∈ F) : j=x+d := mem_singleton.mp hj
    have g := join11 a (one11 (x+d) d) p (mem_singleton_self _) mx
      (fun j hj => (ma j hj).ge) (by omega) le_rfl
    have t := mem_range.mp (v q)
    have fin : A ∪ F ⊆ range n := union_subset u (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
    have mx' (j) (hj : j ∈ A ∪ F) : j ≤ x+d := by
      rcases mem_union.mp hj with s|s
      · have := mx j s;omega
      exact (ma j s).le
    obtain ⟨U,s1,s2,s3,s4⟩ := ih g (mem_union_right A (mem_singleton_self (x+d)))
      mx' fin (by omega) (by omega)
    refine ⟨U,(union_subset_union_left subset_union_left).trans s1,s2,?_,s4⟩
    have ds : Disjoint A F := disjoint_left.mpr fun j s t => by
      have := mx j s;have := ma j t;omega
    change U.card = (A ∪ F).card+B.card+h at s3
    rw [card_union_of_disjoint ds] at s3
    have : F.card=1 := card_singleton _
    omega

theorem block11 (small : ∀ S, gBlock n d (2*(z+1)) S → c11 f S ≤ z)
    (hd : 0 < d) (a : nearGaps A d) (b : nearGaps B d)
    (p : x ∈ A) (q : y ∈ B) (mx : ∀ j ∈ A, j ≤ x) (my : ∀ j ∈ B, y ≤ j)
    (u : A ⊆ range n) (v : B ⊆ range n)
    (l : x+(z+1)*d < y) (size : A.card+B.card=z+1)
    (neg : ∀ j ∈ A ∪ B, f j = -1) : x+(z+2)*d < y := by
  by_contra! short
  obtain ⟨U,s1,s2,s3,s4⟩ := bridge11 hd a b p q mx my u v l short
  have bad := small U ⟨s2,by omega,s4⟩
  have lo : (A ∪ B).card ≤ c11 f U :=
    card_le_card (fun j hj => nm11.mpr ⟨s1 hj,neg j hj⟩)
  have ds : Disjoint A B := disjoint_left.mpr fun j s t => by
    have := mx j s;have := my j t;omega
  rw [card_union_of_disjoint ds] at lo
  omega

-- [REPAIR] Proof completion for F2(iv) at L702. The bound on the number of negatives between the positive blocks follows from the b-window cap at L658, including when the blocks are internal.
theorem middle11 (sg : signSeq f n) (cap : ∀ a, a+b ≤ n → c11 f (Ico a (a+b)) ≤ z)
    (bn : b ≤ n) (tn : t ≤ n) (uv : v+z < u+b)
    (ua : u ≤ v) (cp : consecutive (pos11 f (Ico a u))) (cq : consecutive (pos11 f (Ico v t)))
    (lp : (pos11 f (Ico a u)).Nonempty) (rq : (pos11 f (Ico v t)).Nonempty) :
    (mid11 f (Ico a u) (Ico u v) (Ico v t)).card ≤ z := by
  obtain ⟨p,hp,mp⟩ := exists_max_image _ id lp
  obtain ⟨q,hq,mq⟩ := exists_min_image _ id rq
  change ∀ j ∈ pos11 f (Ico a u), j ≤ p at mp
  change ∀ j ∈ pos11 f (Ico v t), q ≤ j at mq
  have ap := mem_Ico.mp (pm11.mp hp).1
  have qt := mem_Ico.mp (pm11.mp hq).1
  have len : q ≤ p+1+b := by
    by_contra! e
    have lo : pos11 f (Ico (p+1) (p+1+b)) ⊆ Ico u v := by
      intro j hj
      obtain ⟨m,r⟩ := pm11.mp hj
      have := mem_Ico.mp m
      by_cases h : j < u
      · have := mp j (pm11.mpr ⟨mem_Ico.mpr (by omega),r⟩)
        omega
      by_cases s : v ≤ j
      · have := mq j (pm11.mpr ⟨mem_Ico.mpr (by omega),r⟩)
        omega
      exact mem_Ico.mpr (by omega)
    have d := card_le_card lo
    have c := cap (p+1) (by omega)
    have h := counts11 sg (sub11 (a:=p+1) (t:=p+1+b) (by omega))
    rw [Nat.card_Ico] at h d
    omega
  apply le_trans _ (short11 cap bn (show q ≤ n by omega) len)
  apply card_le_card
  intro j hj
  obtain ⟨_,neg,⟨x,hx,xj⟩,⟨y,hy,jy⟩⟩ := mem_filter.mp hj
  have xA := mem_Ico.mp (pm11.mp hx).1
  have yB := mem_Ico.mp (pm11.mp hy).1
  refine nm11.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,neg⟩
  · by_contra! l
    have := (pm11.mp (cp x hx p hp j xj.le (by omega))).2
    omega
  · by_contra! l
    have := (pm11.mp (cq q hq y hy j l jy.le)).2
    omega

theorem necessity11 (sg : signSeq f n) (hd : 0 < d) (hz : 0 < z)
    (small : ∀ S, gBlock n d (2*(z+1)) S → c11 f S ≤ z)
    (cap : ∀ i, i+b ≤ n → c11 f (Ico i (i+b)) ≤ z)
    (bn : b ≤ n) (tn : t ≤ n) (width : b=z+(z+2)*d)
    (len : v=u+(z+1)*d)
    (na : c11 f (Ico a u)=z) (nb : c11 f (Ico v t)=z)
    (pa : (pos11 f (Ico a u)).card=d) (pb : (pos11 f (Ico v t)).card=d)
    (pt : ∀ x ∈ Ico u v, f x = 1) :
    pair11 f d z (Ico a u) (Ico u v) (Ico v t) := by
  let A := neg11 f (Ico a u)
  let B := neg11 f (Ico v t)
  have neA : A.Nonempty := card_pos.mp (na.symm ▸ hz : 0 < c11 f (Ico a u))
  have neB : B.Nonempty := card_pos.mp (nb.symm ▸ hz : 0 < c11 f (Ico v t))
  obtain ⟨x,hx,mx⟩ := exists_max_image _ id neA
  obtain ⟨y,hy,my⟩ := exists_min_image _ id neB
  change ∀ j ∈ A, j ≤ x at mx
  change ∀ j ∈ B, y ≤ j at my
  obtain ⟨ax,fx⟩ := nm11.mp hx
  obtain ⟨by',fy⟩ := nm11.mp hy
  have xu := mem_Ico.mp ax
  have vy := mem_Ico.mp by'
  have len' : v=u+z*d+d := by rw [len,Nat.succ_mul];omega
  have au : A ⊆ range n := (filter_subset _ _).trans (sub11 (by omega))
  have bu : B ⊆ range n := (filter_subset _ _).trans (sub11 tn)
  have w : x+(z+1)*d < y := by omega
  let W := Ioo x y
  have inside : Ico u v ⊆ W := by
    intro j hj
    have := mem_Ico.mp hj
    exact mem_Ioo.mpr (by omega)
  have first : u ∈ Ico u v := mem_Ico.mpr (by omega)
  have wc := card_sdiff_add_card_eq_card inside
  unfold W at wc
  rw [Nat.card_Ioo,Nat.card_Ico] at wc
  have d2 : (z+2)*d = (z+1)*d+d := Nat.succ_mul _ _
  refine ⟨W,⟨?_,inside,?_,?_⟩,?_,?_,?_⟩
  · intro j hj
    have := mem_Ioo.mp hj
    simp only [mem_union,mem_Ico]
    omega
  · intro i hi j hj k a b
    have := mem_Ioo.mp hi
    have := mem_Ioo.mp hj
    exact mem_Ioo.mpr (by omega)
  · intro j hj
    have := mem_Ioo.mp hj
    rcases sg j (by omega) with e|e
    · by_cases h : j < u
      · have := mx j (nm11.mpr ⟨mem_Ico.mpr (by omega),e⟩);omega
      by_cases h' : v ≤ j
      · have := my j (nm11.mpr ⟨mem_Ico.mpr (by omega),e⟩);omega
      have := pt j (mem_Ico.mpr (by omega));omega
    exact e
  · rintro U ⟨_,inc,ct,p⟩ j hj
    apply mem_Ioo.mpr
    constructor
    · by_contra! l
      have := p x (ct _ hj u (inc first) x l (by omega));omega
    · by_contra! l
      have := p y (ct u (inc first) j hj y (by omega) l);omega
  · intro h
    have v' := block11 small hd (tight11 sg (by omega) pa h) (one11 y d) hx
      (mem_singleton_self _) mx (fun j hj => (mem_singleton.mp hj).ge)
      au (singleton_subset_iff.mpr (bu hy)) w
      (by rw [card_singleton];exact congrArg (· + 1) na) (by
        intro j hj
        rcases mem_union.mp hj with s|s
        · exact (nm11.mp s).2
        · rwa [mem_singleton.mp s])
    unfold W
    omega
  intro ca ds
  have v1 : u=x+1 := by
    by_contra bad
    exact disjoint_left.mp ds (show x+1 ∈ Ico a u from mem_Ico.mpr (by omega)) (mem_Ioo.mpr (by omega))
  have cb : consecutive (pos11 f (Ico v t)) := by
    by_contra h
    have v' := block11 small hd (one11 x d) (tight11 sg tn pb h)
      (mem_singleton_self _) hy (fun j hj => (mem_singleton.mp hj).le) my
      (singleton_subset_iff.mpr (au hx)) bu w
      (by rw [card_singleton,add_comm];exact congrArg (· + 1) nb) (by
        intro j hj
        rcases mem_union.mp hj with s|s
        · rwa [mem_singleton.mp s]
        · exact (nm11.mp s).2)
    have eq := eq_of_subset_of_card_le (show Ico v y ⊆ pos11 f (Ico v t) by
      intro j hj
      have := mem_Ico.mp hj
      have e : j ∈ Ico v t := mem_Ico.mpr (by omega)
      refine pm11.mpr ⟨e,?_⟩
      rcases sg j (by omega) with s|s
      · have := my j (nm11.mpr ⟨e,s⟩);omega
      exact s) (by rw [pb,Nat.card_Ico];omega)
    apply h
    rw [←eq]
    intro i a j b k x y
    have := mem_Ico.mp a;have := mem_Ico.mp b;exact mem_Ico.mpr (by omega)
  exact ⟨cb,middle11 sg cap bn tn (by omega) (by omega) ca cb
    (card_pos.mp (by omega)) (card_pos.mp (by omega))⟩

theorem joinCon11 (c : consecutive A) (d : consecutive B)
    (a : x ∈ A) (b : x ∈ B) : consecutive (A ∪ B) := by
  intro i hi j hj k ik kj
  rcases mem_union.mp hi with u|u <;> rcases mem_union.mp hj with v|v
  · exact mem_union_left _ (c i u j v k ik kj)
  · rcases le_total k x with l|l
    · exact mem_union_left _ (c i u x a k ik l)
    exact mem_union_right _ (d x b j v k l kj)
  · rcases le_total k x with l|l
    · exact mem_union_right _ (d i u x b k ik l)
    exact mem_union_left _ (c x a j v k l kj)
  exact mem_union_right _ (d i u j v k ik kj)

theorem convex11 (c : consecutive A) (ne : A.Nonempty) :
    ∃ l u, A=Ico l u ∧ l ∈ A ∧ u-1 ∈ A ∧ l<u := by
  obtain ⟨i,a,s⟩ := exists_min_image _ id ne
  obtain ⟨j,b,t⟩ := exists_max_image _ id ne
  refine ⟨i,j+1,?_,a,by simpa using b,Nat.lt_succ_of_le (s j b)⟩
  ext y
  exact ⟨fun h => mem_Ico.mpr ⟨s y h,Nat.lt_succ_of_le (t y h)⟩,
    fun h => c _ a _ b _ (mem_Ico.mp h).1 (Nat.le_of_lt_succ (mem_Ico.mp h).2)⟩

theorem avoid11 (hd : 0 < d) (g : nearGaps S d) (sx : x ∈ S) (sy : y ∈ S)
    (c : consecutive A) (ad : A.card=d) (dis : Disjoint A S)
    (all : ∀ j ∈ A, x < j ∧ j < y) : False := by
  obtain ⟨l,u,e,a,b,h⟩ := convex11 c (card_pos.mp (ad.symm ▸ hd))
  have xl := (all _ a).1
  have uy := (all _ b).2
  rw [e,Nat.card_Ico] at ad
  obtain ⟨j,hj,jl,ju⟩ := hit11 g hd sx sy xl (by omega)
  exact disjoint_left.mp dis (show j ∈ A from e.symm ▸ mem_Ico.mpr (by omega)) hj

theorem bridgeMax11 (hd : 0 < d) (g : nearGaps S d) (cp : (pos11 f S).card=h)
    (sx : x ∈ S) (sy : y ∈ S) (p : x < u) (q : v ≤ y)
    (pos : ∀ j ∈ Ico u v, f j=1) (width : u+h*d ≤ v) :
    pos11 f S ⊆ Ico u v ∧ v < u+(h+1)*d := by
  have sub : S ∩ Ico u v ⊆ pos11 f S := by
    intro j hj
    obtain ⟨a,b⟩ := mem_inter.mp hj
    exact pm11.mpr ⟨a,pos j b⟩
  constructor
  · have e := eq_of_subset_of_card_le sub (cp.le.trans (cross11 g hd sx sy p q width))
    rw [←e]
    exact inter_subset_right
  by_contra! l
  have := (cross11 g hd sx sy p q l).trans (card_le_card sub)
  omega

-- [REPAIR] Proof only, L640. When s=1 the run of positive terms need not have length d*(k/2+1). Crossing T consumes every positive entry of a candidate block. Rule F2(iv) then bounds the number of usable negatives.
theorem crossing11 (g : nearGaps S d) (hd : 0 < d) (cn : c11 f S=z+1)
    (cp : (pos11 f S).card=z+1) (ab : u < v) (ln : v=u+(z+1)*d)
    (pt : ∀ j ∈ Ico u v, f j = 1)
    (pa : (pos11 f (Ico a u)).card=d) (pb : (pos11 f (Ico v t)).card=d)
    (p : pair11 f d z (Ico a u) (Ico u v) (Ico v t))
    (sx : x ∈ neg11 f S) (sy : y ∈ neg11 f S)
    (ax : x ∈ Ico a u) (by' : y ∈ Ico v t)
    (lo : ∀ j ∈ neg11 f S, x ≤ j) (hi : ∀ j ∈ neg11 f S, j ≤ y) : False := by
  obtain ⟨xs,fx⟩ := nm11.mp sx
  obtain ⟨ys,fy⟩ := nm11.mp sy
  obtain ⟨xa,xu⟩ := mem_Ico.mp ax
  obtain ⟨yv,yt⟩ := mem_Ico.mp by'
  obtain ⟨W,⟨sub,inc,ct,wf⟩,maxi,c1,c2⟩ := p
  have um := inc (mem_Ico.mpr (show u ≤ u ∧ u < v from ⟨le_rfl,ab⟩))
  have few : (W \ Ico u v).card < d := by
    obtain ⟨l,r,e,wl,wr,lr⟩ := convex11 ct ⟨u,um⟩
    have a : x < l := by
      by_contra! z
      have := wf _ (ct l wl u um _ z xu.le);omega
    have b : r ≤ y := by
      by_contra! z
      have := wf _ (ct u um (r-1) wr y (by omega) (by omega));omega
    have c := card_sdiff_add_card_eq_card inc
    rw [Nat.card_Ico,e,Nat.card_Ico] at c
    by_contra! h
    rw [e] at h
    have w : l+(z+2)*d ≤ r := by rw [show z+2=z+1+1 by rfl,Nat.succ_mul];omega
    have := cross11 g hd xs ys a b w
    rw [←e] at this
    have s : S ∩ W ⊆ pos11 f S := fun j hj =>
      pm11.mpr ⟨(mem_inter.mp hj).1,wf _ (mem_inter.mp hj).2⟩
    have := card_le_card s
    omega
  have ca : consecutive (pos11 f (Ico a u)) := by
    by_contra h
    exact few.not_ge (c1 h)
  have ds : Disjoint (Ico a u) W := by
    apply disjoint_left.mpr
    intro j hj jw
    let P := pos11 f (Ico a u)
    have h : P ∪ W ⊆ W := by
      apply maxi
      have ip : j ∈ P := pm11.mpr ⟨hj,wf _ jw⟩
      refine ⟨union_subset ((filter_subset _ _).trans (subset_union_left.trans subset_union_left)) sub,
        inc.trans subset_union_right,joinCon11 ca ct ip jw,?_⟩
      intro k hk
      exact (mem_union.mp hk).elim (fun m => (pm11.mp m).2) (wf _)
    have p : P ⊆ W \ Ico u v := by
      intro k hk
      have := mem_Ico.mp (pm11.mp hk).1
      exact mem_sdiff.mpr ⟨h (mem_union_left _ hk),fun z => by have := mem_Ico.mp z;omega⟩
    exact few.not_ge (pa.ge.trans (card_le_card p))
  obtain ⟨cb,lim⟩ := c2 ca ds
  have subP := (bridgeMax11 hd g cp xs ys xu yv pt ln.ge).1
  have left : ∃ j ∈ pos11 f (Ico a u), j < x := by
    by_contra! h
    apply avoid11 hd g xs ys ca pa
    · apply disjoint_left.mpr
      intro j hj js
      have := mem_Ico.mp (pm11.mp hj).1
      have := mem_Ico.mp (subP (pm11.mpr ⟨js,(pm11.mp hj).2⟩));omega
    intro j hj
    have := h _ hj
    have := mem_Ico.mp (pm11.mp hj).1
    have : x ≠ j := fun e => by rw [e] at fx; have := (pm11.mp hj).2;omega
    omega
  have right : ∃ j ∈ pos11 f (Ico v t), y < j := by
    by_contra! h
    apply avoid11 hd g xs ys cb pb
    · apply disjoint_left.mpr
      intro j hj js
      have := mem_Ico.mp (pm11.mp hj).1
      have := mem_Ico.mp (subP (pm11.mpr ⟨js,(pm11.mp hj).2⟩));omega
    intro j hj
    have := h _ hj
    have := mem_Ico.mp (pm11.mp hj).1
    have : y ≠ j := fun e => by rw [e] at fy; have := (pm11.mp hj).2;omega
    omega
  obtain ⟨i,pi,ix⟩ := left
  obtain ⟨j,qj,yj⟩ := right
  have q : neg11 f S ⊆ mid11 f (Ico a u) (Ico u v) (Ico v t) := by
    intro k hk
    have l := lo k hk
    have r := hi k hk
    refine mem_filter.mpr ⟨?_,(nm11.mp hk).2,⟨i,pi,by omega⟩,⟨j,qj,by omega⟩⟩
    simp only [mem_union,mem_Ico]
    omega
  have t' : c11 f S ≤ z := (card_le_card q).trans lim
  omega

theorem locate11 (sz : n=m*b+r) (rb : r ≤ b) (bp : 0 < b)
    (pos : ∀ i < m, ∀ j ∈ T11 b r i, f j = 1)
    (xn : x < n) (fx : f x = -1) : ∃ i ≤ m, x ∈ R11 b r i := by
  let i := x/b
  have left : i*b ≤ x := Nat.div_mul_le_self x b
  have right : x < (i+1)*b := by
    rw [Nat.succ_mul i b]
    have := Nat.mod_add_div x b
    have := Nat.mod_lt x bp
    unfold i
    rw [mul_comm (x/b)]
    omega
  have im : i ≤ m := by
    by_contra! h
    have p := far11 (b:=b) h
    rw [Nat.succ_mul m b] at p
    omega
  refine ⟨i,im,mem_Ico.mpr ⟨left,?_⟩⟩
  rcases im.eq_or_lt with e|e
  · rw [e];omega
  by_contra! h
  have := pos i e x (mem_Ico.mpr ⟨h,right⟩)
  omega

theorem region11 (sz : n=m*b+r) (rb : r ≤ b) (bp : 0 < b)
    (pos : ∀ i < m, ∀ j ∈ T11 b r i, f j = 1)
    (per : ∀ i ≤ m, c11 f (R11 b r i)=z)
    (sn : S ⊆ range n) (cn : c11 f S=z+1)
    (sx : x ∈ neg11 f S) (sy : y ∈ neg11 f S)
    (lo : ∀ j ∈ neg11 f S, x ≤ j) (hi : ∀ j ∈ neg11 f S, j ≤ y) :
    ∃ i j, i < j ∧ j ≤ m ∧ x ∈ R11 b r i ∧ y ∈ R11 b r j := by
  obtain ⟨i,im,xi⟩ := locate11 sz rb bp pos (mem_range.mp (sn (nm11.mp sx).1)) (nm11.mp sx).2
  obtain ⟨j,jm,yj⟩ := locate11 sz rb bp pos (mem_range.mp (sn (nm11.mp sy).1)) (nm11.mp sy).2
  refine ⟨i,j,?_,jm,xi,yj⟩
  by_contra! le
  have sub : neg11 f S ⊆ neg11 f (R11 b r i) := by
    intro t ht
    have := lo _ ht
    have := hi _ ht
    have := mem_Ico.mp xi
    have := mem_Ico.mp yj
    have := far11 (b:=b) le
    exact nm11.mpr ⟨mem_Ico.mpr (by omega),(nm11.mp ht).2⟩
  have lt : c11 f S ≤ z := (card_le_card sub).trans (per i im).le
  omega

theorem noZero11 (sg : signSeq f n) (sz : n=m*b+r) (hd : 0 < d)
    (gap : r+(z+1)*d=b ∨ r+(z+2)*d=b)
    (pos : ∀ i < m, ∀ j ∈ T11 b r i, f j = 1)
    (per : ∀ i ≤ m, c11 f (R11 b r i)=z)
    (step : r+(z+1)*d=b → (∀ i ≤ m, (pos11 f (R11 b r i)).card=d) ∧
      ∀ i < m, pair11 f d z (R11 b r i) (T11 b r i) (R11 b r (i+1))) :
    ¬hasZero n d (2*(z+1)) f := by
  rintro ⟨S,⟨sn,sc,g⟩,zero⟩
  rw [weight11 sg sn] at zero
  have cn : c11 f S=z+1 := by omega
  have cp : (pos11 f S).card=z+1 := by have := counts11 sg sn;omega
  have ne : (neg11 f S).Nonempty := card_pos.mp (show 0 < c11 f S by omega)
  obtain ⟨x,sx,lo⟩ := exists_min_image _ id ne
  obtain ⟨y,sy,hi⟩ := exists_max_image _ id ne
  have h : 0 < (z+1)*d := by positivity
  have gap' : (z+2)*d = (z+1)*d + d := Nat.succ_mul _ _
  obtain ⟨i,j,lt,jm,xi,yj⟩ := region11 sz (by omega) (by omega) pos per sn cn sx sy lo hi
  have ex := (nm11.mp sx).1
  have ey := (nm11.mp sy).1
  have p := mem_Ico.mp xi
  have q := mem_Ico.mp yj
  have u : (i+1)*b ≤ j*b := far11 lt
  have width : i*b+r+(z+1)*d ≤ (i+1)*b := by rw [Nat.succ_mul i b];omega
  obtain ⟨sub,short⟩ := bridgeMax11 hd g cp ex ey p.2 (u.trans q.1)
    (pos i (by omega)) width
  have he : r+(z+1)*d=b := by
    change (i+1)*b < i*b+r+(z+2)*d at short
    rw [Nat.succ_mul i b] at short
    omega
  have je : j=i+1 := by
    by_contra bad
    have w : (i+1)*b+r+(z+1)*d ≤ (i+1+1)*b := by rw [Nat.succ_mul (i+1)];omega
    have v : (i+1+1)*b ≤ j*b := far11 (by omega)
    have a := (bridgeMax11 hd g cp ex ey (show x<(i+1)*b+r by omega)
      (v.trans q.1) (pos (i+1) (by omega)) w).1
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (pos11 f S).card by omega)
    have := mem_Ico.mp (sub hj)
    have := mem_Ico.mp (a hj)
    omega
  subst j
  obtain ⟨p',q'⟩ := step he
  exact crossing11 g hd cn cp (by omega : i*b+r<(i+1)*b)
    (by rw [Nat.succ_mul i b];omega) (pos i (by omega))
    (p' i (by omega)) (p' (i+1) jm) (q' i (by omega)) sx sy xi yj lo hi

def shape11 (f : SeqZ) (d h z s m b r : ℕ) :=
  (s=0 → (∀ i ≤ m, ∀ x ∈ R11 b r i, f x = -1) ∧
    (∀ i < m, ∀ x ∈ T11 b r i, f x = 1)) ∧
  (s=1 → (∀ i < m, ∀ x ∈ T11 b r i, f x = 1) ∧
    (∀ i ≤ m, ∑ x ∈ R11 b r i, f x = (d:ℤ) - h + 1) ∧
    ∀ i < m, pair11 f d z (R11 b r i) (T11 b r i) (R11 b r (i+1)))

variable {s : ℕ}

-- [REPAIR] Proof only, L651 and L694. Use the lengths r=k/2-1+ds and b-r=d(k/2+1-s) of L486-491 and the intersections of L510 and L634 in both directions.
theorem classify11 (sg : signSeq f n) (hd : 2 ≤ d) (hz : 2 ≤ z)
    (hh : h=z+1) (ss : s=0 ∨ s=1) (mm : 0 < m)
    (sz : n=m*b+r) (size : n=(d+1)*(m+1)*z)
    (be : b=z+d*(z+2)) (re : r=z+d*s) :
    (c11 f (range n) = (m+1)*z ∧ ¬hasZero n d (2*(z+1)) f) ↔ shape11 f d h z s m b r := by
  have bn : b ≤ n := by have := far11 (b:=b) (show 1 ≤ m from mm);rw [one_mul] at this;omega
  have p : 0 < (z+1)*d := by positivity
  have eq : (z+2)*d = (z+1)*d+d := Nat.succ_mul _ _
  have w : b=z+(z+2)*d := by rw [be,mul_comm d]
  have b0 (e : s=0) : r=z := by simp [re,e]
  have b1 (e : s=1) : r=z+d := by simp [re,e]
  have gap : r+(z+1)*d=b ∨ r+(z+2)*d=b := by
    rcases ss with e|e
    · have := b0 e;omega
    · have := b1 e;omega
  have rb : r ≤ b := by omega
  have inR (i) (hi : i ≤ m) : i*b+r ≤ n := by have := far11 (b:=b) hi;omega
  have ns (i) (hi : i ≤ m) : R11 b r i ⊆ range n := sub11 (a:=i*b) (inR i hi)
  have szR (i) : (R11 b r i).card=r := by simp [R11]
  have ca (e : s=1) (i) (hi : i ≤ m) :
      c11 f (R11 b r i) = z ↔ (∑ x ∈ R11 b r i, f x) = (d:ℤ) - h + 1 := by
    rw [weight11 sg (ns i hi),szR]
    have := b1 e
    omega
  have cb (e : s=1) (per : ∀ i ≤ m, c11 f (R11 b r i)=z)
      (i) (hi : i ≤ m) : (pos11 f (R11 b r i)).card=d := by
    have c : c11 f (R11 b r i)+(pos11 f (R11 b r i)).card=(R11 b r i).card :=
      counts11 sg (ns i hi)
    rw [per i hi,szR] at c
    have := b1 e
    omega
  constructor
  · rintro ⟨tot,nz⟩
    have small := small11 sg hd hz size tot nz
    have cap := fun a (ha : a+b ≤ n) => cap11 small hd be ha
    obtain ⟨per,pt⟩ := layout11 cap bn sz rb tot sg
    constructor
    · intro e
      refine ⟨?_,pt⟩
      intro i hi x hx
      have sub : neg11 f (R11 b r i) ⊆ R11 b r i := filter_subset _ _
      have same := eq_of_subset_of_card_le sub (show (R11 b r i).card ≤ c11 f (R11 b r i)
        by rw [per i hi,szR,b0 e])
      exact (nm11.mp (show x ∈ neg11 f (R11 b r i) by rw [same];exact hx)).2
    intro e
    refine ⟨pt,fun i hi => (ca e i hi).mp (per i hi),?_⟩
    intro i hi
    have le : (i+1)*b = i*b+r+(z+1)*d := by
      have := b1 e
      rw [Nat.succ_mul i b];omega
    exact necessity11 sg (by omega) (by omega) small cap bn (inR (i+1) hi)
      w le (per i hi.le) (per (i+1) hi) (cb e per i hi.le) (cb e per (i+1) hi) (pt i hi)
  rintro ⟨left,right⟩
  have per (i) (hi : i ≤ m) : c11 f (R11 b r i)=z := by
    rcases ss with e|e
    · have neg : neg11 f (R11 b r i) = R11 b r i := filter_true_of_mem ((left e).1 i hi)
      rw [c11,neg,szR,b0 e]
    exact (ca e i hi).mpr ((right e).2.1 i hi)
  have pt : ∀ i < m, ∀ x ∈ T11 b r i, f x = 1 := by
    rcases ss with e|e
    · exact (left e).2
    exact (right e).1
  refine ⟨total11 sz rb per pt,noZero11 sg sz (by omega) gap pt per ?_⟩
  intro e
  have se : s=1 := by
    rcases ss with a|a
    · have := b0 a;omega
    exact a
  exact ⟨cb se per,(right se).2.2⟩

theorem side11 (sg : signSeq f n) (hd : 2 ≤ d) (hk : 6 ≤ k) (ev : k % 2=0)
    (size : eightGap d k=8*(n:ℤ)) :
    (((d:ℤ)+1)*win f 0 n=((d:ℤ)-1)*n ∧ ¬hasZero n d k f) ↔ plusFamily d k f := by
  let z := k/2-1
  let s := ((k-2)/2)%2
  let m := (k-2*s-2)/4
  let b := (d+1)*(k/2)+d-1
  let r := z+d*s
  have hh : k/2=z+1 := by unfold z;omega
  have hz : 2 ≤ z := by omega
  have ke : k=2*(z+1) := by omega
  have sm : s=0 ∨ s=1 := by unfold s;omega
  have mm : 0 < m := by unfold m;omega
  have zm : z=2*m+s := by unfold z m s;omega
  have ni : (n:ℤ)=((d:ℤ)+1)*(m+1)*(z:ℤ) := by
    change ((d:ℤ)+1) * ((k:ℤ)^2 - 2*(s:ℤ)*k + 4*s - 4) = 8*(n:ℤ) at size
    rw [ke,zm] at size
    rw [zm]
    push_cast at size ⊢
    apply mul_left_cancel₀ (show (8:ℤ) ≠ 0 by norm_num)
    linear_combination -size
  have ns : n=(d+1)*(m+1)*z := by exact_mod_cast ni
  have be : b=z+d*(z+2) := by
    unfold b
    rw [hh,Nat.add_mul, Nat.mul_add,Nat.mul_add d z 2]
    omega
  have nb : n=m*b+r := by
    unfold r
    rw [ns,be,zm]
    ring
  have cnt : ((d:ℤ)+1)*win f 0 n=((d:ℤ)-1)*n ↔ c11 f (range n)=(m+1)*z := by
    rw [sum11 sg,ni]
    constructor
    · intro e
      have eq : (c11 f (range n):ℤ)=((m:ℤ)+1)*(z:ℤ) := by
        apply mul_left_cancel₀ (show 2*((d:ℤ)+1) ≠ 0 by omega)
        linear_combination -e
      exact_mod_cast eq
    intro e
    rw [e]
    push_cast
    ring
  have cv : hasZero n d k f ↔ hasZero n d (2*(z+1)) f := by rw [ke]
  rw [cnt,cv]
  have re : r=z+d*s := rfl
  have result := classify11 sg hd hz hh sm mm nb ns be re
  refine result.trans ?_
  apply iff_of_eq
  simp only [plusFamily,shape11,pair11,mid11,pos11,allow11,R11,T11,r,b,m,z,s]
  congr! 40

theorem prove_claim_11 : Audit.A7865.claim_11 := by
  intro k d n hk ev hd hn sz f sg
  let g := fun x => -f x
  have gn : signSeq g n := by
    intro i hi
    unfold g
    rcases sg i hi with e|e <;> simp [e]
  have fz : hasZero n d k g ↔ hasZero n d k f := by simp [hasZero,g]
  have gw : win g 0 n = -win f 0 n := by simp [g,win]
  change _ ↔ plusFamily d k f ∨ plusFamily d k g
  rw [←side11 sg hd hk ev sz,←side11 gn hd hk ev sz,gw,fz,←or_and_right]
  have p : 0 ≤ ((d:ℤ)-1)*n := mul_nonneg (by omega) (by omega)
  have m : 0 < (d:ℤ)+1 := by omega
  constructor
  · rintro ⟨e,nz⟩
    refine ⟨?_,nz⟩
    rcases le_total 0 (win f 0 n) with a|a
    · left; rwa [abs_of_nonneg a] at e
    right; rwa [abs_of_nonpos a] at e
  rintro ⟨e|e,nz⟩
  · have v := nonneg_of_mul_nonneg_right (p.trans e.ge) m
    exact ⟨by rwa [abs_of_nonneg v],nz⟩
  have v := nonneg_of_mul_nonneg_right (p.trans e.ge) m
  exact ⟨by rwa [abs_of_nonpos (neg_nonneg.mp v)],nz⟩

end Sub.S10380

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8402

open Finset Colex
open scoped Classical symmDiff
abbrev Word := Finset ℕ
abbrev Family := Finset Word
variable {I J x y z D: Word} {A B H S: Family} {r d: ℕ}

-- A binary vector is its support. Addition is symmetric difference.
def plus (A B: Family) := (A ×ˢ B).image fun p => p.1 ∆ p.2
def joins (A B: Family) := (A ×ˢ B).image fun p => p.1 ∪ p.2
def linear (V: Family) := ∅ ∈ V ∧ plus V V ⊆ V
def affine (V: Family) := V.Nonempty ∧ plus (plus V V) V ⊆ V
noncomputable def doubling (A: Family) : ℝ := ((plus A A).card:ℝ)/A.card
def down (A: Family) := ∀ x ∈ A, ∀ y ⊆ x, y ∈ A
def leftStable (I: Word) (A: Family) := ∀ x ∈ A, ∀ j ∈ x, ∀ i ∈ I,
  i < j → i ∉ x → insert i (x.erase j) ∈ A
def smd (I: Word) (A: Family) := down A ∧ leftStable I A
def initial (I: Word) (A: Family) := ∀ x ∈ A, ∀ y ⊆ I, toColex y < toColex x → y ∈ A
def firstD (I: Word) (d: ℕ) := I.filter fun i => (I.filter fun j => j < i).card < d
def ball (I: Word) (r: ℕ) := I.powerset.filter fun x => x.card ≤ r
def fiber (J: Word) (A: Family) (x: Word) := A.filter fun y => y \ J=x \ J
def before (J: Word) (A: Family) (x: Word) :=
  (fiber J A x).filter fun y => toColex y < toColex x
-- Within one fibre, comparing supports compares just the J-coordinates.
def comp (I J: Word) (A: Family) := I.powerset.filter fun x =>
  (before J I.powerset x).card < (fiber J A x).card
def packed (I: Word) (A: Family) (r: ℕ) := ∀ J ⊆ I, J.card ≤ r → comp I J A=A
def moves (I: Word) (r: ℕ) (A B: Family) := ∃ J ⊆ I, J.card ≤ r ∧ B=comp I J A

abbrev Kind := Word → Family → Prop
def anySet: Kind := fun _ _ => True
def lowerSet: Kind := fun _ => down
def coverBy (I: Word) (A V: Family) (c: ℝ) := ∃ T ⊆ I.powerset, (T.card:ℝ) ≤ c ∧ A ⊆ plus T V
def Fbound (R: Kind) (K c: ℝ) :=
  ∀ I: Word, ∀ A ⊆ I.powerset, A.Nonempty → R I A → doubling A ≤ K →
    ∃ V ⊆ I.powerset, affine V ∧ A ⊆ V ∧ (V.card:ℝ) ≤ c*A.card
def Gbound (R: Kind) (K c: ℝ) :=
  ∀ I: Word, ∀ A ⊆ I.powerset, A.Nonempty → R I A → doubling A ≤ K →
    ∃ V ⊆ I.powerset, linear V ∧ V.card ≤ A.card ∧ coverBy I A V c
def lower (P: ℝ → Prop) (r: ℝ) := ∀ c, P c → r ≤ c
def exactAt (P: ℝ → Prop) (r: ℝ) := P r ∧ lower P r
def growth (R: Kind) (a: ℕ) := ∃ c C: ℝ, 0 < c ∧ 0 < C ∧ ∀ K: ℝ, 1 ≤ K →
  lower (Gbound R K) (c*K^(1.46601:ℝ)) ∧ Gbound R K (C*K^a)
def smallG (R: Kind) := ∀ K: ℝ,
  (1 < K → K < 7/4 → exactAt (Gbound R K) 2) ∧
  (7/4 ≤ K → K < 9/5 → exactAt (Gbound R K) 3)

def claim_1: Prop := ∃ c: ℝ, 0 < c ∧ ∀ K: ℝ, 1 ≤ K →
  lower (Fbound anySet K) (2^(2*K-c*Real.log (1+K)))
def claim_2: Prop := ∃ c: ℝ, 0 < c ∧ ∀ K: ℝ, 2 ≤ K →
  lower (Fbound anySet K) (2^(2*K-c*Real.sqrt K*Real.log K)) ∧
  Fbound anySet K (2^(2*K+c*Real.sqrt K*Real.log K))
def claim_3: Prop := ∀ K: ℝ, 1 ≤ K → ∀ c,
  (Fbound anySet K c ↔ Fbound lowerSet K c) ∧ (Fbound lowerSet K c ↔ Fbound smd K c)
def claim_4: Prop := growth smd 30
def claim_5: Prop := ∃ C: ℝ, 0 < C ∧ ∀ I: Word, ∀ A ⊆ I.powerset, A.Nonempty → smd I A →
  coverBy I A (firstD I (Nat.log 2 A.card)).powerset (C*(doubling A)^30)
def claim_6: Prop := growth lowerSet 46
def claim_7: Prop := ∃ C: ℝ, 0 < C ∧ ∀ I: Word, ∀ A ⊆ I.powerset, A.Nonempty → smd I A →
  ∃ J ⊆ I, 2^J.card ≤ A.card ∧ coverBy I A J.powerset (C*(doubling A)^46)

def claim_8: Prop := ∀ I: Word, ∀ A ⊆ I.powerset, ∀ B ⊆ I.powerset,
  initial I A → initial I B → initial I (plus A B)
def claim_9: Prop := ∀ I: Word, ∀ J ⊆ I, ∀ A ⊆ I.powerset,
  let C := comp I J A
  C.card=A.card ∧ (C ⊆ A ↔ C=A) ∧ (A ⊆ C ↔ C=A) ∧ comp I J C=C ∧
  ∀ B ⊆ I.powerset, A ⊆ B → C ⊆ comp I J B
def claim_10: Prop := ∀ I: Word, ∀ A ⊆ I.powerset,
  packed I A 0 ∧ (packed I A 1 ↔ down A) ∧
  (packed I A 2 ↔ smd I A) ∧ (packed I A I.card ↔ initial I A)
def claim_11: Prop := ∀ I: Word, ∀ J ⊆ I, ∀ A ⊆ I.powerset, ∀ B ⊆ I.powerset,
  plus (comp I J A) (comp I J B) ⊆ comp I J (plus A B) ∧
  (plus (comp I J A) (comp I J B)).card ≤ (plus A B).card
def claim_12: Prop := ∀ I: Word, ∀ J ⊆ I, ∀ A ⊆ I.powerset,
  A.Nonempty → doubling (comp I J A) ≤ doubling A
def claim_13: Prop := ∀ I: Word, ∀ J ⊆ I, ∀ A ⊆ I.powerset, ∀ B ⊆ I.powerset,
  (comp I J A=A → comp I J B=B → comp I J (plus A B)=plus A B) ∧
  (down A → down B → down (plus A B)) ∧ (smd I A → smd I B → smd I (plus A B))
def claim_14: Prop := ∀ A B, down A → down B → plus A B=joins A B
def claim_15: Prop := ∀ I: Word, ∀ A ⊆ I.powerset, ∀ r, 1 ≤ r → r ≤ I.card →
  ∃ B ⊆ I.powerset, packed I B r ∧ Relation.ReflTransGen (moves I r) A B
def claim_16: Prop := ∀ I: Word, ∀ r, r ≤ I.card →
  packed I (ball I r) 2 ∧ ∀ A ⊆ I.powerset, ∀ J ⊆ I, J.card ≤ 2 →
    (ball I r ⊆ A → ball I r ⊆ comp I J A) ∧
    (A ⊆ ball I r → comp I J A ⊆ ball I r)
def claim_17: Prop := ∀ I: Word, ∀ A ⊆ I.powerset, smd I A →
  ∀ H ⊆ I.powerset, affine H → ∀ d: ℕ, H.card=2^d →
    let V := (firstD I d).powerset
    (∀ J ⊆ I, affine (comp I J H) ∧ (comp I J H).card=2^d) ∧
    (smd I H ↔ H=V) ∧ (H ⊆ A → V ⊆ A) ∧ (A ⊆ H → A ⊆ V) ∧ (A=H → A=V)
def claim_18: Prop := ∀ (I: Word) r, ∀ A ⊆ ball I r, ∀ B ⊆ ball I r,
    A.card*B.card ≤ 9^r*(plus A B).card
def claim_19: Prop := ∀ (I: Word) (r: ℕ), ∀ A ⊆ I.powerset,
    ∀ B ⊆ I.powerset, ∀ C ⊆ I.powerset,
    (2:ℝ)^(3*I.card) ≤ (2+Real.sqrt 5)^r*A.card*B.card*C.card →
    ∃ x ∈ plus (plus A B) C, I.card < x.card+r
def claim_20: Prop := ∀ (I: Word) (r: ℕ), ∀ A ⊆ I.powerset,
    ∀ B ⊆ I.powerset, ∀ C ⊆ I.powerset,
    min ((2+Real.sqrt 5)^r*A.card*B.card*C.card/8) ((2:ℝ)^(3*I.card)) ≤
    ((plus (plus (plus A B) C) (ball I r)).card:ℝ)^3
def claim_21: Prop := ∃ c: ℝ, 0 < c ∧ ∀ K: ℝ, 1 ≤ K →
    ∀ I: Word, ∀ A ⊆ I.powerset, A.Nonempty → smd I A → doubling A ≤ K →
    c*A.card ≤ K^29*((A ∩ (firstD I (Nat.log 2 A.card)).powerset).card:ℝ)
def claim_22: Prop := ∃ c: ℝ, 0 < c ∧ ∀ K: ℝ, 1 ≤ K → ∀ I: Word,
    ∀ A ⊆ I.powerset, A.Nonempty → doubling A ≤ K →
    ∀ r, plus (plus A A) A ⊆ ball I r →
      Real.logb 2 A.card - 42*Real.logb 2 K-c ≤ (r:ℝ)
def claim_23: Prop := ∀ C: ℝ, 1 ≤ C → ∃ c: ℝ, 0 < c ∧
    ∀ I: Word, ∀ A ⊆ I.powerset, ∀ B ⊆ A, ball I 1 ⊆ B →
      (A.card:ℝ) ≤ (I.card:ℝ)^C →
      ((I.card:ℝ)/2-c*Real.sqrt I.card*Real.log I.card)*B.card ≤ (plus A B).card
def claim_24: Prop := ∀ K: ℝ, 1 ≤ K →
    (K < 7/4 → exactAt (Fbound anySet K) K) ∧
    (7/4 ≤ K → K < 9/5 → exactAt (Fbound anySet K) (8/7*K))
def claim_25: Prop := smallG smd ∧ smallG lowerSet ∧ smallG anySet

theorem xorIn (s: x ⊆ I) (t: y ⊆ I) : x ∆ y ⊆ I := by
  intro i h
  exact (mem_symmDiff.mp h).elim (fun l => s l.1) (fun l => t l.1)

theorem plusMem: z ∈ plus A B ↔ ∃ x ∈ A, ∃ y ∈ B, x ∆ y=z := by
  simp [plus,Finset.mem_image,mem_product]
  grind

theorem plusIn (a: A ⊆ I.powerset) (b: B ⊆ I.powerset) : plus A B ⊆ I.powerset := by
  intro z t
  obtain ⟨_,u,_,v,rfl⟩ := plusMem.mp t
  exact mem_powerset.mpr (xorIn (mem_powerset.mp (a u)) (mem_powerset.mp (b v)))

def sectioned (I J: Word) (A: Family) :=
  ∀ x ∈ A, ∀ y ⊆ I, y \ J=x \ J → toColex y < toColex x → y ∈ A

theorem compIn (I J: Word) (A: Family) : comp I J A ⊆ I.powerset := filter_subset _ _

theorem compMono (I J: Word) (u: A ⊆ B) : comp I J A ⊆ comp I J B := by
  intro x t
  obtain ⟨h,l⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨h,l.trans_le (card_le_card (filter_subset_filter _ u))⟩

theorem sectionFix (u: A ⊆ I.powerset) (s: sectioned I J A) : comp I J A=A := by
  ext x
  constructor
  · intro t
    obtain ⟨m,h⟩ := mem_filter.mp t
    by_contra n
    apply not_le.mpr h
    apply card_le_card
    intro y a
    obtain ⟨b,c⟩ := mem_filter.mp a
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨u b,c⟩,?_⟩
    rcases lt_trichotomy (toColex y) (toColex x) with l|l|l
    · exact l
    · exact (n ((show y=x from congrArg ofColex l) ▸ b)).elim
    exact (n (s _ b _ (mem_powerset.mp m) c.symm l)).elim
  intro m
  refine mem_filter.mpr ⟨u m,card_lt_card ⟨?_,?_⟩⟩
  · intro y a
    obtain ⟨l,k⟩ := mem_filter.mp a
    obtain ⟨h,c⟩ := mem_filter.mp l
    exact mem_filter.mpr ⟨s x m y (mem_powerset.mp h) c k,c⟩
  intro p
  exact lt_irrefl _ (mem_filter.mp (p (mem_filter.mpr ⟨m,rfl⟩))).2

theorem sectComp (I J: Word) (A: Family) : sectioned I J (comp I J A) := by
  intro x v y h e l
  have eq: fiber J A y=fiber J A x := by simp [fiber,e]
  refine mem_filter.mpr ⟨mem_powerset.mpr h,?_⟩
  rw [eq]
  apply lt_of_le_of_lt _ (mem_filter.mp v).2
  apply card_le_card
  intro z u
  obtain ⟨b,p⟩ := mem_filter.mp u
  obtain ⟨f,k⟩ := mem_filter.mp b
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨f,k.trans e⟩,p.trans l⟩

theorem fixIff (a: A ⊆ I.powerset) : comp I J A=A ↔ sectioned I J A :=
  ⟨fun e => e ▸ sectComp I J A,sectionFix a⟩

variable {i j: ℕ}
def topBit (D: Word) (i: ℕ) := i ∈ D ∧ ∀ j ∈ D, j ≤ i
def pick (i: ℕ) (D: Word) (A: Family) (x: Word) :=
  if i ∈ x ∧ x ∆ D ∉ A then x ∆ D else x
def push (i: ℕ) (D: Word) (A: Family) := A.image (pick i D A)
def price (x: Word) := ∑ i ∈ x, (2:ℕ)^i
def energy (A: Family) := ∑ x ∈ A, price x

theorem xorToggle (h: i ∈ D) : i ∈ x ∆ D ↔ i ∉ x := by simp [mem_symmDiff,h]
theorem xorOutside (j: D ⊆ J) : (x ∆ D) \ J=x \ J := by
  ext k
  by_cases s: k ∈ D
  · simp [j s]
  simp [mem_symmDiff,s]

theorem xorDrop (h: topBit D i) (p: i ∈ x) : toColex (x ∆ D) < toColex x := by
  refine Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mpr
    ⟨i,p,fun e => (xorToggle h.1).mp e p,?_⟩
  intro j u v
  have t := ((mem_symmDiff.mp u).resolve_left (fun l => v l.1)).1
  exact lt_of_le_of_ne (h.2 _ t) (fun z => v (z.symm ▸ p))

theorem pickInj (i: ℕ) (D: Word) (A: Family) : Set.InjOn (pick i D A) ↑A := by
  intro x a y b h
  unfold pick at h
  split at h <;> rename_i p <;> split at h <;> rename_i q
  · simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ D) h
  · exact (p.2 (h.symm ▸ b)).elim
  · exact (q.2 (h ▸ a)).elim
  exact h

theorem pushSize (i: ℕ) (D: Word) (A: Family) : (push i D A).card=A.card :=
  card_image_of_injOn (pickInj i D A)

theorem pushIn (d: D ⊆ I) (a: A ⊆ I.powerset) : push i D A ⊆ I.powerset := by
  intro x u
  obtain ⟨y,m,rfl⟩ := mem_image.mp u
  unfold pick
  split
  · exact mem_powerset.mpr (xorIn (mem_powerset.mp (a m)) d)
  exact a m

theorem compPush (i: ℕ) (j: D ⊆ J) : comp I J (push i D A)=comp I J A := by
  ext x
  have eq: fiber J (push i D A) x = (fiber J A x).image (pick i D A) := by
    have f (y) : pick i D A y \ J=y \ J := by unfold pick;split;exact xorOutside j;rfl
    ext z
    simp only [fiber,push,mem_filter,mem_image]
    exact ⟨fun ⟨⟨y,b,e⟩,s⟩ => ⟨y,⟨b,(f y).symm.trans (by rw [e];exact s)⟩,e⟩,
      fun ⟨y,⟨b,s⟩,e⟩ => ⟨⟨y,b,e⟩,by rw [←e,f,s]⟩⟩
  have sub : ↑(fiber J A x) ⊆ (A: Set Word) := fun _ h => (mem_filter.mp h).1
  simp only [comp,mem_filter,eq,card_image_of_injOn ((pickInj i D A).mono sub)]

theorem pushCases (h: i ∈ D) :
    x ∈ push i D A ↔ (x ∈ A ∨ x ∆ D ∈ A) ∧ (i ∈ x → x ∈ A ∧ x ∆ D ∈ A) := by
  constructor
  · intro m
    obtain ⟨z,t,rfl⟩ := mem_image.mp m
    by_cases z' : i ∈ z ∧ z ∆ D ∉ A
    · rw [pick,ite_eq_left z',symmDiff_symmDiff_cancel_right]
      exact ⟨Or.inr t,fun n => ((xorToggle h).mp n z'.1).elim⟩
    rw [pick,ite_eq_right z']
    exact ⟨Or.inl t,fun e => ⟨t,by_contra fun u => z' ⟨e,u⟩⟩⟩
  rintro ⟨p,q⟩
  by_cases m: x ∈ A
  · exact mem_image.mpr ⟨x,m,ite_eq_right fun a => a.2 (q a.1).2⟩
  have u: i ∉ x := fun e => m (q e).1
  exact mem_image.mpr ⟨x ∆ D,p.resolve_left m,by
    rw [pick,ite_eq_left ⟨(xorToggle h).mpr u,by rwa [symmDiff_symmDiff_cancel_right]⟩,
      symmDiff_symmDiff_cancel_right]⟩

theorem bothSum (h: x ∈ A) (h' : x ∆ D ∈ A) (k: y ∈ B ∨ y ∆ D ∈ B) :
    x ∆ y ∈ plus A B ∧ (x ∆ y) ∆ D ∈ plus A B := by
  rcases k with k|k
  · exact ⟨plusMem.mpr ⟨x,h,y,k,rfl⟩,plusMem.mpr ⟨_,h',_,k,symmDiff_right_comm _ _ _⟩⟩
  refine ⟨plusMem.mpr ⟨_,h',_,k,?_⟩,plusMem.mpr ⟨_,h,_,k,(symmDiff_assoc _ _ _).symm⟩⟩
  rw [←symmDiff_assoc,symmDiff_right_comm x D y,symmDiff_symmDiff_cancel_right]

theorem swapPlus (A B: Family) : plus A B=plus B A := by
  have p (U V: Family) : plus U V ⊆ plus V U := by
    intro x h
    obtain ⟨a,m,b,t,rfl⟩ := plusMem.mp h
    exact plusMem.mpr ⟨b,t,a,m,symmDiff_comm _ _⟩
  exact Subset.antisymm (p _ _) (p _ _)

theorem twoCosets (h: i ∈ D) :
    plus (push i D A) (push i D B) ⊆ push i D (plus A B) := by
  intro z t
  obtain ⟨x,l,y,r,rfl⟩ := plusMem.mp t
  obtain ⟨a,b⟩ := (pushCases h).mp l
  obtain ⟨c,d⟩ := (pushCases h).mp r
  apply (pushCases h).mpr
  by_cases p: i ∈ x
  · have k := bothSum (b p).1 (b p).2 c
    exact ⟨Or.inl k.1,fun _ => k⟩
  by_cases q: i ∈ y
  · have k := bothSum (d q).1 (d q).2 a
    rw [swapPlus,symmDiff_comm x y]
    exact ⟨Or.inl k.1,fun _ => k⟩
  refine ⟨?_,by simp [mem_symmDiff,p,q]⟩
  rcases a with a|a <;> rcases c with c|c
  · exact Or.inl (plusMem.mpr ⟨_,a,_,c,rfl⟩)
  · exact Or.inr (plusMem.mpr ⟨_,a,_,c,(symmDiff_assoc _ _ _).symm⟩)
  · exact Or.inr (plusMem.mpr ⟨_,a,_,c,symmDiff_right_comm _ _ _⟩)
  exact Or.inl (plusMem.mpr ⟨_,a,_,c,by rw [←symmDiff_assoc,symmDiff_right_comm x D y,symmDiff_symmDiff_cancel_right]⟩)

theorem smaller (h: topBit D i) (v: i ∈ x) : price (x ∆ D) < price x :=
  (geomSum_lt_geomSum_iff_toColex_lt_toColex (by decide : 2 ≤ (2:ℕ))).mpr (xorDrop h v)

theorem pickCost (h: topBit D i) (A: Family) (x: Word) :
    price (pick i D A x) ≤ price x := by
  unfold pick
  split
  · rename_i p; exact (smaller h p.1).le
  exact le_rfl

theorem noninc (h: topBit D i) (A: Family) : energy (push i D A) ≤ energy A := by
  rw [energy,push,sum_image (pickInj _ _ _)]
  exact sum_le_sum fun _ _ => pickCost h A _

theorem unchanged (h: ∀ x ∈ A, pick i D A x=x) : push i D A=A :=
  (Finset.image_congr (g:=id) h).trans image_id

theorem strictCost (h: topBit D i) (t: push i D A ≠ A) :
    energy (push i D A) < energy A := by
  rw [energy,push,sum_image (pickInj _ _ _)]
  refine sum_lt_sum (fun _ _ => pickCost h A _) ?_
  by_contra! e
  apply t
  apply unchanged
  intro x a
  unfold pick
  split <;> rename_i p
  · have le := e x a
    rw [pick,ite_eq_left p] at le
    exact (not_lt.mpr le (smaller h p.1)).elim
  rfl

theorem fixedPair (h: topBit D i) :
    push i D A=A ↔ ∀ x ∈ A, i ∈ x → x ∆ D ∈ A := by
  constructor
  · intro e x t u
    have p: x ∈ push i D A := by rwa [e]
    exact ((pushCases h.1).mp p).2 u |>.2
  intro f
  apply unchanged
  exact fun x t => ite_eq_right (fun m => m.2 (f x t m.1))

theorem invariance (a: A ⊆ I.powerset) (j: J ⊆ I) :
    sectioned I J A ↔ ∀ D ⊆ J, ∀ i, topBit D i → push i D A=A := by
  constructor
  · intro h D s i t
    apply (fixedPair t).mpr
    intro x u v
    exact h x u _ (xorIn (mem_powerset.mp (a u)) (s.trans j)) (xorOutside s) (xorDrop t v)
  intro h x p y _ e l
  obtain ⟨n,u⟩ := Finset.Colex.toColex_lt_toColex_iff_max'_mem.mp l
  have sub: y ∆ x ⊆ J := by
    intro i t
    by_contra g
    have z: i ∈ y ↔ i ∈ x := by simpa [g] using (show i ∈ y \ J ↔ i ∈ x \ J by rw [e])
    simp [mem_symmDiff,z] at t
  have ne : (y ∆ x).Nonempty := by
    obtain ⟨i,b,k,_⟩ := Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mp l
    exact ⟨i,mem_symmDiff.mpr (Or.inr ⟨b,k⟩)⟩
  have hi: topBit (y ∆ x) ((y ∆ x).max' ne) :=
    ⟨max'_mem _ ne,fun _ m => le_max' _ _ m⟩
  have r := (fixedPair hi).mp (h _ sub _ hi) x p u
  rwa [symmDiff_comm y x,symmDiff_symmDiff_cancel_left] at r

theorem packedSum (a: A ⊆ I.powerset) (b: B ⊆ I.powerset)
    (j: J ⊆ I) (x: sectioned I J A) (y: sectioned I J B) :
    sectioned I J (plus A B) := by
  apply (invariance (plusIn a b) j).mpr
  intro D d i t
  have sub := twoCosets (A:=A) (B:=B) t.1
  rw [(invariance a j).mp x _ d _ t,(invariance b j).mp y _ d _ t] at sub
  exact (eq_of_subset_of_card_le sub (pushSize _ _ _).le).symm

theorem minimize (I J: Word) (j: J ⊆ I) (A B: Family)
    (a: A ⊆ I.powerset) (b: B ⊆ I.powerset) :
    (comp I J A).card=A.card ∧ energy (comp I J A) ≤ energy A ∧
    (comp I J A ≠ A → energy (comp I J A) < energy A) ∧
    plus (comp I J A) (comp I J B) ⊆ comp I J (plus A B) := by
  generalize eq: energy A+energy B=k
  induction k using Nat.strong_induction_on generalizing A B with
  | ind k ih =>
    by_cases h: sectioned I J A ∧ sectioned I J B
    · rw [sectionFix a h.1,sectionFix b h.2,sectionFix (plusIn a b) (packedSum a b j h.1 h.2)]
      simp
    have w : ∃ D ⊆ J, ∃ i, topBit D i ∧ (push i D A ≠ A ∨ push i D B ≠ B) := by
      by_contra! n
      exact h ⟨(invariance a j).mpr (fun D d i p => (n D d i p).1),
        (invariance b j).mpr (fun D d i p => (n D d i p).2)⟩
    obtain ⟨D,d,i,t,u⟩ := w
    have l: energy (push i D A)+energy (push i D B) < k := by
      rw [←eq]
      rcases u with u|u
      · exact Nat.add_lt_add_of_lt_of_le (strictCost t u) (noninc t B)
      exact Nat.add_lt_add_of_le_of_lt (noninc t A) (strictCost t u)
    obtain ⟨p,q,m,f⟩ := ih _ l _ _ (pushIn (d.trans j) a) (pushIn (d.trans j) b) rfl
    rw [compPush i d] at p q m
    rw [compPush i d,compPush i d] at f
    refine ⟨p.trans (pushSize _ _ _),q.trans (noninc t A),?_,?_⟩
    · intro g
      by_cases e: push i D A=A
      · rw [e] at m
        exact m g
      exact q.trans_lt (strictCost t e)
    exact f.trans ((compMono I J (twoCosets t.1)).trans_eq (compPush i d))

theorem compSz (a: A ⊆ I.powerset) (j: J ⊆ I) : (comp I J A).card=A.card :=
  (minimize _ _ j _ _ a a).1

theorem prove_claim_11: claim_11 := by
  intro I J j A a B b
  have h := (minimize _ _ j _ _ a b).2.2.2
  exact ⟨h,(card_le_card h).trans_eq (compSz (plusIn a b) j)⟩

theorem prove_claim_9: claim_9 := by
  intro I J j A a
  have h := compSz a j
  exact ⟨h,⟨fun u => eq_of_subset_of_card_le u h.ge,fun e => e.le⟩,
    ⟨fun u => (eq_of_subset_of_card_le u h.le).symm,fun e => e.ge⟩,
    sectionFix (compIn _ _ _) (sectComp _ _ _),fun _ _ u => compMono _ _ u⟩

theorem prove_claim_8: claim_8 := by
  intro I A a B b p q x t y v l
  have z := packedSum a b (Subset.refl I)
    (fun i h j k _ => p i h j k) (fun i h j k _ => q i h j k)
  have u := mem_powerset.mp (plusIn a b t)
  exact z x t y v (by rw [sdiff_eq_empty_iff_subset.mpr v,sdiff_eq_empty_iff_subset.mpr u]) l

theorem prove_claim_12: claim_12 := by
  intro I J j A a _
  rw [doubling,doubling,compSz a j]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (prove_claim_11 I J j A a A a).2) (by positivity)

theorem prove_claim_14: claim_14 := by
  intro A B a b
  ext z
  constructor
  · intro h
    obtain ⟨x,u,y,v,rfl⟩ := plusMem.mp h
    exact mem_image.mpr ⟨(x \ y,y \ x),mem_product.mpr
      ⟨a x u _ sdiff_subset,b y v _ sdiff_subset⟩,(Finset.symmDiff_def x y).symm⟩
  intro h
  obtain ⟨⟨x,y⟩,w,rfl⟩ := mem_image.mp h
  obtain ⟨p,q⟩ := mem_product.mp w
  refine plusMem.mpr ⟨x,p,y \ x,b y q _ sdiff_subset,?_⟩
  ext i
  simp only [mem_symmDiff,mem_sdiff,mem_union]
  tauto

theorem prove_claim_15: claim_15 := by
  intro I A a r _ _
  generalize e: energy A=k
  induction k using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    by_cases h: packed I A r
    · exact ⟨A,a,h,.refl⟩
    unfold packed at h
    push Not at h
    obtain ⟨J,t,l,n⟩ := h
    have lt := (minimize I J t A A a a).2.2.1 n
    obtain ⟨B,b,u,m⟩ := ih _ (lt.trans_eq e) _ (compIn _ _ _) rfl
    exact ⟨B,b,u,Relation.ReflTransGen.head ⟨J,t,l,rfl⟩ m⟩

theorem differentBit (e: y \ J=x \ J) {i: ℕ} (p: i ∈ x) (q: i ∉ y) : i ∈ J := by
  by_contra t
  have h: i ∈ y \ J := e.symm ▸ mem_sdiff.mpr ⟨p,t⟩
  exact q (mem_sdiff.mp h).1

theorem packedDown (a: A ⊆ I.powerset) (h: packed I A 1) : down A := by
  have eraseOne (x) (b: x ∈ A) (j) (v: j ∈ x) : x.erase j ∈ A := by
    have g := (fixIff a).mp (h {j} (singleton_subset_iff.mpr (mem_powerset.mp (a b) v)) (by simp))
    apply g x b _ ((erase_subset _ _).trans (mem_powerset.mp (a b)))
    · ext t;simp [mem_sdiff];tauto
    exact Finset.Colex.toColex_lt_toColex_of_ssubset (erase_ssubset v)
  intro x b y v
  suffices ∀ k: ℕ, ∀ z ∈ A, y ⊆ z → z.card ≤ k → y ∈ A from this _ _ b v le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z u t l
    by_cases e: z ⊆ y
    · exact Subset.antisymm e t ▸ u
    obtain ⟨j,p,q⟩ := not_subset.mp e
    exact ih _ ((card_lt_card (erase_ssubset p)).trans_le l) _ (eraseOne z u j p)
      (fun i m => mem_erase.mpr ⟨fun g => q (g ▸ m),t m⟩) le_rfl

theorem downPacked (a: A ⊆ I.powerset) (h: down A) : packed I A 1 := by
  intro J _ c
  apply sectionFix a
  intro x m y _ e l
  obtain ⟨j,p,q,_⟩ := Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mp l
  refine h x m y (fun i v => ?_)
  by_contra n
  have eq := card_le_one.mp c i (differentBit e.symm v n) j (differentBit e p q)
  exact q (eq ▸ v)

theorem packedLeft (a: A ⊆ I.powerset) (h: packed I A 2) : leftStable I A := by
  intro x m j p i q l n
  have u := mem_powerset.mp (a m)
  have g := (fixIff a).mp (h {i,j} (insert_subset q (singleton_subset_iff.mpr (u p))) card_le_two)
  refine g x m _ (insert_subset q ((erase_subset _ _).trans u)) ?_ ?_
  · ext t;simp [mem_sdiff];grind
  apply Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mpr
  refine ⟨j,p,by simp [l.ne.symm],?_⟩
  intro k t v
  rcases mem_insert.mp t with rfl|t
  · exact l
  exact (v (mem_of_mem_erase t)).elim

theorem smdPacked (a: A ⊆ I.powerset) (h: smd I A) : packed I A 2 := by
  intro J t c
  apply sectionFix a
  intro x m y u e l
  by_cases s: y ⊆ x
  · exact h.1 x m y s
  obtain ⟨i,p,b⟩ := not_subset.mp s
  obtain ⟨j,q,d,f⟩ := Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mp l
  have ij := f i p b
  have v : ({i,j} : Word) ⊆ J :=
    insert_subset (differentBit e.symm p b) (singleton_subset_iff.mpr (differentBit e q d))
  have z := eq_of_subset_of_card_le v (by simpa [ij.ne] using c)
  apply h.1 _ (h.2 x m j q i (u p) ij b)
  intro k w
  by_cases kx: k ∈ x
  · exact mem_insert_of_mem (mem_erase.mpr ⟨fun g => d (g ▸ w),kx⟩)
  have kJ := differentBit e.symm w kx
  rw [←z] at kJ
  rcases mem_insert.mp kJ with rfl|h
  · exact mem_insert_self _ _
  exact (d ((mem_singleton.mp h) ▸ w)).elim

theorem prove_claim_10: claim_10 := by
  intro I A a
  refine ⟨?_,⟨packedDown a,downPacked a⟩,⟨fun h =>
    ⟨packedDown a fun J j l => h J j (by omega),packedLeft a h⟩,smdPacked a⟩,?_⟩
  · intro J _ n
    have q := card_eq_zero.mp (Nat.eq_zero_of_le_zero n)
    subst J
    apply sectionFix a
    intro x m y _ e _
    simp at e
    exact e.symm ▸ m
  constructor
  · intro h x m y u l
    exact (fixIff a).mp (h I (Subset.refl _) le_rfl) x m y u (by
      rw [sdiff_eq_empty_iff_subset.mpr u,sdiff_eq_empty_iff_subset.mpr (mem_powerset.mp (a m))]) l
  exact fun t _ _ _ => sectionFix a (fun x b y q _ => t x b y q)

theorem packedAdd (a: A ⊆ I.powerset) (b: B ⊆ I.powerset) (x: packed I A r)
    (y: packed I B r) : packed I (plus A B) r := by
  intro J j l
  exact sectionFix (plusIn a b) (packedSum a b j ((fixIff a).mp (x J j l))
    ((fixIff b).mp (y J j l)))

theorem prove_claim_13: claim_13 := by
  intro I J j A a B b
  refine ⟨fun p q => sectionFix (plusIn a b)
    (packedSum a b j ((fixIff a).mp p) ((fixIff b).mp q)),?_,?_⟩
  · exact fun p q => packedDown (plusIn a b) (packedAdd a b (downPacked a p) (downPacked b q))
  exact fun p q => (prove_claim_10 I _ (plusIn a b)).2.2.1.mp
    (packedAdd a b (smdPacked a p) (smdPacked b q))

theorem ballSub (I: Word) (r: ℕ) : ball I r ⊆ I.powerset := filter_subset _ _
theorem ballPacked (I: Word) (r: ℕ) : packed I (ball I r) 2 := by
  apply smdPacked (ballSub _ _)
  constructor
  · intro x m y p
    obtain ⟨s,t⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_powerset.mpr (p.trans (mem_powerset.mp s)),(card_le_card p).trans t⟩
  intro x m j p i q _ n
  obtain ⟨s,t⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset q ((erase_subset _ _).trans (mem_powerset.mp s))),?_⟩
  have := card_pos.mpr (show x.Nonempty from ⟨j,p⟩)
  rw [card_insert_of_notMem (fun w => n (mem_of_mem_erase w)),card_erase_of_mem p]
  omega

theorem prove_claim_16: claim_16 := by
  intro I r _
  refine ⟨ballPacked _ _,?_⟩
  intro A _ J j l
  have p := ballPacked I r J j l
  exact ⟨fun h => p.symm.trans_subset (compMono _ _ h),fun h => (compMono _ _ h).trans_eq p⟩

-- Proposition 3.2 writes non-containment in a closed ball, then
-- describes a weak inequality. The distinction already matters at r=0.
theorem fullBoundary (I: Word) :
    (2:ℝ)^(3*I.card) ≤ (2+Real.sqrt 5)^0*(I.powerset.card:ℝ)*I.powerset.card*I.powerset.card ∧
    (∀ x ∈ plus (plus I.powerset I.powerset) I.powerset, x.card ≤ I.card) ∧
    I ∈ plus (plus I.powerset I.powerset) I.powerset := by
  refine ⟨?_,fun _ m => card_le_card (mem_powerset.mp
    (plusIn (plusIn (Subset.refl _) (Subset.refl _)) (Subset.refl _) m)),?_⟩
  · rw [mul_comm 3,pow_mul,card_powerset]
    push_cast
    exact le_of_eq (by ring)
  have a : (∅ : Word) ∈ I.powerset := by simp
  exact plusMem.mpr ⟨_,plusMem.mpr ⟨_,a,_,a,rfl⟩,I,by simp,by simp⟩

theorem refute_claim_19 : ¬claim_19 := by
  intro h
  suffices ∀ I: Word, False from this {0,1,2}
  intro I
  have a := fullBoundary I
  obtain ⟨x,m,e⟩ := h I 0 I.powerset (Subset.refl _) I.powerset (Subset.refl _) I.powerset (Subset.refl _) a.1
  exact not_lt.mpr (a.2.1 x m) e

theorem plusComp (j: J ⊆ I) (a: A ⊆ I.powerset) (b: B ⊆ I.powerset) :
    plus (comp I J A) (comp I J B) ⊆ comp I J (plus A B) := (prove_claim_11 I J j A a B b).1

theorem tripleComp {C: Family} (j: J ⊆ I) (a: A ⊆ I.powerset) (b: B ⊆ I.powerset)
    (c: C ⊆ I.powerset) :
    plus (plus (comp I J A) (comp I J B)) (comp I J C) ⊆ comp I J (plus (plus A B) C) := by
  apply Subset.trans _ (plusComp j (plusIn a b) c)
  intro z u
  obtain ⟨x,p,y,t,rfl⟩ := plusMem.mp u
  exact plusMem.mpr ⟨x,plusComp j a b p,y,t,rfl⟩

theorem simpleStep (j: J ⊆ I) (a: A ⊆ I.powerset) :
    energy (comp I J A) ≤ energy A ∧
    (energy (comp I J A) = energy A → comp I J A=A) := by
  have h := minimize _ _ j _ _ a a
  exact ⟨h.2.1,fun e => by_contra fun g => ne_of_lt (h.2.2.1 g) e⟩

theorem reduceThree {C: Family} (a: A ⊆ I.powerset) (b: B ⊆ I.powerset) (c: C ⊆ I.powerset)
    (P: Family → Family → Family → Prop)
    (lift: ∀ A B C, A ⊆ I.powerset → B ⊆ I.powerset → C ⊆ I.powerset →
      ∀ J ⊆ I, J.card ≤ 2 → P (comp I J A) (comp I J B) (comp I J C) → P A B C)
    (base: ∀ A B C, A ⊆ I.powerset → B ⊆ I.powerset → C ⊆ I.powerset →
      smd I A → smd I B → smd I C → P A B C) : P A B C := by
  generalize e: energy A+energy B+energy C=k
  induction k using Nat.strong_induction_on generalizing A B C with
  | ind k ih =>
    by_cases h : ∀ J ⊆ I, J.card ≤ 2 → comp I J A=A ∧ comp I J B=B ∧ comp I J C=C
    · exact base A B C a b c
        ((prove_claim_10 I A a).2.2.1.mp (fun _ j l => (h _ j l).1))
        ((prove_claim_10 I B b).2.2.1.mp (fun _ j l => (h _ j l).2.1))
        ((prove_claim_10 I C c).2.2.1.mp (fun _ j l => (h _ j l).2.2))
    push Not at h
    obtain ⟨J,j,t,n⟩ := h
    have x := simpleStep j a
    have y := simpleStep j b
    have z := simpleStep j c
    apply lift _ _ _ a b c J j t
    refine ih _ ?_ (compIn _ _ _) (compIn _ _ _) (compIn _ _ _) rfl
    by_contra! w
    exact n (x.2 (by omega)) (y.2 (by omega)) (z.2 (by omega))

def mark (p: Word × Word) (i: ℕ) : Fin 3 :=
  if i ∈ p.1 then if i ∈ p.2 then 2 else 1 else 0
theorem markDecodes {p q: Word × Word} (e: p.1 ∪ p.2=z) (f: q.1 ∪ q.2=z)
    (m: ∀ i ∈ z, mark p i=mark q i) : p=q := by
  have eq (i) : (i ∈ p.1 ↔ i ∈ q.1) ∧ (i ∈ p.2 ↔ i ∈ q.2) := by
    have x: i ∈ p.1 ∨ i ∈ p.2 ↔ i ∈ z := by rw [←mem_union,e]
    have y: i ∈ q.1 ∨ i ∈ q.2 ↔ i ∈ z := by rw [←mem_union,f]
    have t := m i
    unfold mark at t
    split_ifs at t <;> simp_all only [Fin.reduceEq] <;> tauto
  exact Prod.ext (Finset.ext fun i => (eq i).1) (Finset.ext fun i => (eq i).2)

theorem countPairs (A B: Family) (z: Word) :
    ((A ×ˢ B).filter fun p => p.1 ∪ p.2=z).card ≤ 3^z.card := by
  let m := fun p: Word × Word => fun i: z => mark p i.val
  have card : (univ: Finset (z → Fin 3)).card=3^z.card := by simp
  rw [←card]
  exact card_le_card_of_injOn m (fun _ _ => mem_univ _)
    (fun _ p _ q e => markDecodes (mem_filter.mp p).2 (mem_filter.mp q).2
      (fun i t => congrFun e ⟨i,t⟩))

theorem joinBound (a: A ⊆ ball I r) (b: B ⊆ ball I r) :
    A.card*B.card ≤ 9^r*(joins A B).card := by
  have h: A.card*B.card=∑ z ∈ joins A B, ((A ×ˢ B).filter fun p => p.1 ∪ p.2=z).card := by
    simpa using (sum_fiberwise_of_maps_to (g:=fun p: Word × Word => p.1 ∪ p.2)
      (s:=A ×ˢ B) (t:=joins A B) (fun _ m => mem_image_of_mem _ m) (fun _ => 1: Word × Word → ℕ)).symm
  rw [h,show 9^r*(joins A B).card=∑ _ ∈ joins A B, (9:ℕ)^r by simp [mul_comm]]
  refine sum_le_sum fun z m => (countPairs _ _ z).trans ?_
  obtain ⟨⟨x,y⟩,k,rfl⟩ := mem_image.mp m
  obtain ⟨p,q⟩ := mem_product.mp k
  have l := (card_union_le x y).trans (Nat.add_le_add (mem_filter.mp (a p)).2 (mem_filter.mp (b q)).2)
  rw [show 9^r=3^(r+r) by rw [←two_mul,pow_mul];rfl]
  exact Nat.pow_le_pow_right (by decide) l

theorem prove_claim_18: claim_18 := by
  intro I r A a B b
  refine reduceThree (a.trans (ballSub _ _)) (b.trans (ballSub _ _)) (empty_subset I.powerset)
    (fun X Y _ => X ⊆ ball I r → Y ⊆ ball I r → X.card*Y.card ≤ 9^r*(plus X Y).card)
    ?_ ?_ a b
  · intro X Y _ h t _ J j c ih p q
    have z := ih ((compMono I J p).trans_eq (ballPacked I r _ j c))
      ((compMono I J q).trans_eq (ballPacked I r _ j c))
    rw [compSz h j,compSz t j] at z
    exact z.trans (Nat.mul_le_mul_left _ (prove_claim_11 _ _ j _ h _ t).2)
  intro X Y _ _ _ _ p q _ u v
  rw [prove_claim_14 X Y p.1 q.1]
  exact joinBound u v

theorem compressedAffine (j: J ⊆ I) (u: H ⊆ I.powerset) (h: affine H) :
    affine (comp I J H) := by
  exact ⟨card_pos.mp (by rw [compSz u j];exact card_pos.mpr h.1),
    (tripleComp j u u u).trans (compMono _ _ h.2)⟩

theorem closureAll (a: affine H) (b: down H) : H=(H.biUnion id).powerset := by
  obtain ⟨x,u⟩ := a.1
  have e := b x u ∅ (empty_subset _)
  have step (i j) (p: i ∈ H) (q: j ∈ H) : i ∪ j ∈ H := by
    have g: i ∪ j ∈ joins H H := mem_image.mpr ⟨(i,j),mem_product.mpr ⟨p,q⟩,rfl⟩
    rw [←prove_claim_14 H H b b] at g
    exact a.2 (plusMem.mpr ⟨_,g,_,e,by simp⟩)
  refine Subset.antisymm (fun z t => mem_powerset.mpr (fun y v =>
    mem_biUnion.mpr ⟨_,t,v⟩)) ?_
  intro z m
  rw [mem_powerset] at m
  induction z using Finset.induction_on with
  | empty => exact e
  | @insert i z _ ih =>
    obtain ⟨y,t,g⟩ := mem_biUnion.mp (m (mem_insert_self i z))
    simpa using step _ _ (b y t _ (singleton_subset_iff.mpr g)) (ih ((subset_insert i z).trans m))

theorem prefixSpace (a: affine H) (u: H ⊆ I.powerset) (s: smd I H) (size: H.card=2^d) :
    H=(firstD I d).powerset := by
  let V := H.biUnion id
  have eq: H=V.powerset := closureAll a s.1
  have inside: V ⊆ I := mem_powerset.mp (u (by rw [eq];simp))
  have vd: V.card=d := by
    rw [eq,card_powerset] at size
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) size
  have earlier (i) (h: i ∈ I) (j) (p: j ∈ V) (l: i < j) : i ∈ V := by
    have t : ({j} : Word) ∈ H := by rw [eq];simpa
    have f := s.2 _ t j (mem_singleton_self _) i h l (by simpa using l.ne)
    rw [eq] at f
    simpa using f
  suffices V=firstD I d by rw [eq,this]
  ext i
  rw [firstD,mem_filter,←vd]
  constructor
  · intro h
    refine ⟨inside h,card_lt_card ⟨?_,fun z => lt_irrefl i (mem_filter.mp (z h)).2⟩⟩
    exact fun j a => earlier j (mem_filter.mp a).1 i h (mem_filter.mp a).2
  rintro ⟨h,p⟩
  by_contra n
  apply not_le.mpr p
  apply card_le_card
  intro j q
  refine mem_filter.mpr ⟨inside q,?_⟩
  rcases lt_trichotomy j i with l|l|l
  · exact l
  · exact (n (l ▸ q)).elim
  exact (n (earlier i h j q l)).elim

theorem firstStable (I: Word) (d: ℕ) : smd I (firstD I d).powerset := by
  constructor
  · exact fun _ h _ t => mem_powerset.mpr (t.trans (mem_powerset.mp h))
  intro x h j a i t l _
  have v := mem_powerset.mp h
  have sub : (I.filter fun z => z < i) ⊆ I.filter (fun z => z < j) :=
    fun _ b => mem_filter.mpr ⟨(mem_filter.mp b).1,(mem_filter.mp b).2.trans l⟩
  exact mem_powerset.mpr (insert_subset (mem_filter.mpr
    ⟨t,(card_le_card sub).trans_lt (mem_filter.mp (v a)).2⟩) ((erase_subset _ _).trans v))

theorem compressFlat (u: H ⊆ I.powerset) (a: affine H) (size: H.card=2^d) :
    Relation.ReflTransGen (moves I 2) H (firstD I d).powerset := by
  generalize e: energy H=k
  induction k using Nat.strong_induction_on generalizing H with
  | ind k ih =>
    by_cases w: packed I H 2
    · rw [←prefixSpace a u ((prove_claim_10 I H u).2.2.1.mp w) size]
    unfold packed at w
    push Not at w
    obtain ⟨J,t,l,n⟩ := w
    have p := ((minimize _ _ t _ _ u u).2.2.1 n).trans_eq e
    exact .head ⟨J,t,l,rfl⟩ (ih _ p (compIn _ _ _) (compressedAffine t u a)
      ((compSz u t).trans size) rfl)

theorem prove_claim_17: claim_17 := by
  intro I A h s H u a d size
  have pair (B: Family) (r: Relation.ReflTransGen (moves I 2) H B) :
      (H ⊆ A → B ⊆ A) ∧ (A ⊆ H → A ⊆ B) := by
    induction r with
    | refl => exact ⟨id,id⟩
    | tail _ t ih =>
      obtain ⟨J,j,l,rfl⟩ := t
      have p := smdPacked h s J j l
      exact ⟨fun v => (compMono I J (ih.1 v)).trans_eq p,
        fun v => p.symm.trans_subset (compMono I J (ih.2 v))⟩
  have b := pair _ (compressFlat u a size)
  exact ⟨fun _ t => ⟨compressedAffine t u a,(compSz u t).trans size⟩,
    ⟨fun z => prefixSpace a u z size,fun e => e.symm ▸ firstStable I d⟩,
    b.1,b.2,fun e => Subset.antisymm (b.2 e.le) (b.1 e.ge)⟩

def standard (I: Word) := insert (∅ : Word) (I.image (fun i => ({i} : Word)))

theorem standardSize (I: Word) : (standard I).card=I.card+1 := by
  have s: Function.Injective (fun i: ℕ => ({i} : Word)) := by intro i j h;simpa using h
  rw [standard,card_insert_of_notMem,card_image_of_injective _ s]
  simp

theorem standardMem: x ∈ standard I ↔ x=∅ ∨ ∃ i ∈ I, x={i} := by
  simp [standard,eq_comm]

theorem standardBall (I: Word) : standard I=ball I 1 := by
  ext x
  rw [standardMem,ball,mem_filter,mem_powerset]
  constructor
  · rintro (rfl|⟨i,t,rfl⟩) <;> simp_all
  rintro ⟨s,h⟩
  rcases Nat.eq_zero_or_pos x.card with k|k
  · exact Or.inl (card_eq_zero.mp k)
  obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm h k)
  exact Or.inr ⟨i,s (mem_singleton_self _),rfl⟩

theorem standardSpan (h: affine H) (u: standard I ⊆ H) : I.powerset ⊆ H := by
  have e := u (standardMem.mpr (Or.inl rfl))
  intro z m
  rw [mem_powerset] at m
  induction z using Finset.induction_on with
  | empty => exact e
  | @insert i z w ih =>
    have l := u (standardMem.mpr (Or.inr ⟨_,m (mem_insert_self i z),rfl⟩))
    have p := ih ((subset_insert i z).trans m)
    refine h.2 (plusMem.mpr ⟨_,plusMem.mpr ⟨_,e,_,l,rfl⟩,_,p,?_⟩)
    ext j
    by_cases v: j=i
    · subst j;simp [mem_symmDiff,w]
    simp [mem_symmDiff,v]

theorem standardSum (I: Word) :
    (plus (standard I) (standard I)).card ≤ I.card+1 + I.card.choose 2 := by
  have sub: plus (standard I) (standard I) ⊆ standard I ∪ I.powersetCard 2 := by
    intro z t
    obtain ⟨x,h,y,m,rfl⟩ := plusMem.mp t
    rcases standardMem.mp h with rfl|⟨i,p,rfl⟩
    · simpa [Finset.symmDiff_def] using (mem_union_left (I.powersetCard 2) m)
    rcases standardMem.mp m with rfl|⟨j,q,rfl⟩
    · simpa [Finset.symmDiff_def] using (mem_union_left (I.powersetCard 2) h)
    by_cases v: i=j
    · subst j;simp [standard]
    have eq : ({i} : Word) ∆ {j}={i,j} := by ext k;simp [mem_symmDiff];grind
    rw [eq]
    exact mem_union_right _ (mem_powersetCard.mpr ⟨insert_subset p (singleton_subset_iff.mpr q),by simp [v]⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans_eq (by rw [standardSize,card_powersetCard]))

theorem admissibleSize (I: Word) (K: ℝ) (l: (I.card:ℝ)+2 ≤ 2*K) :
    doubling (standard I) ≤ K := by
  rw [doubling,standardSize]
  apply (div_le_iff₀ (by positivity)).mpr
  have u : 2*I.card.choose 2 ≤ I.card^2 := by
    rw [Nat.choose_two_right,sq]
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have p : (2:ℝ)*I.card.choose 2 ≤ (I.card:ℝ)^2 := by exact_mod_cast u
  apply le_trans (Nat.cast_le.mpr (standardSum I))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) I.card)]

theorem scaledLog {K: ℝ} (h: 1 ≤ K) (l: (r:ℝ)+2 ≤ 2*K) :
    8*((r:ℝ)+1) ≤ (2:ℝ)^(8*Real.log (1+K)) := by
  have p : 0 < 1+K := by linarith
  have y := Real.log_nonneg (by linarith : 1 ≤ 1+K)
  calc
    _ ≤ 16*(1+K) := by linarith
    _ ≤ (1+K)^4*(1+K) := mul_le_mul_of_nonneg_right
      (by rw [show (16:ℝ)=2^4 by norm_num];exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ 1+K by linarith) 4) p.le
    _ = Real.exp (5*Real.log (1+K)) := by
      rw [←pow_succ,show (5:ℝ)*Real.log (1+K)=Real.log ((1+K)^5) by rw [Real.log_pow];norm_num,
        Real.exp_log (by positivity)]
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9])

theorem prove_claim_1: claim_1 := by
  refine ⟨8,by norm_num,?_⟩
  intro K h c b
  let r := ⌊2*K⌋₊-2
  let I := range r
  have m: I.card=r := card_range _
  have l : (r:ℝ)+2 ≤ 2*K := by
    have p : 2 ≤ ⌊2*K⌋₊ := (Nat.le_floor (by norm_num;linarith))
    unfold r
    rw [Nat.cast_sub p,Nat.cast_ofNat,sub_add_cancel]
    exact Nat.floor_le (by linarith)
  have u : 2*K ≤ (r:ℝ)+3 := by
    have p : ⌊2*K⌋₊ ≤ r+2 := by unfold r;omega
    have t := Nat.cast_le (α:=ℝ) |>.mpr p
    push_cast at t
    linarith [Nat.lt_floor_add_one (2*K)]
  obtain ⟨V,_,f,s,q⟩ := b I (standard I) (by rw [standardBall];exact ballSub _ _)
    ⟨∅,by simp [standard]⟩ trivial (admissibleSize _ K (by rwa [m]))
  have z := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (standardSpan f s))
  rw [card_powerset,m,Nat.cast_pow,Nat.cast_ofNat] at z
  rw [standardSize,m] at q
  push_cast at q
  have pc : 0 ≤ c := by
    by_contra! e
    exact not_lt.mpr (z.trans q) (lt_of_lt_of_le (mul_neg_of_neg_of_pos e (by positivity)) (by positivity))
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (2:ℝ)^((r:ℝ)+3) := Real.rpow_le_rpow_of_exponent_le (by norm_num) u
    _ = (2:ℝ)^r*8 := by rw [Real.rpow_add (by norm_num),Real.rpow_natCast];norm_num
    _ ≤ c*((r:ℝ)+1)*8 := mul_le_mul_of_nonneg_right (z.trans q) (by norm_num)
    _ ≤ _ := by rw [mul_assoc,mul_comm _ (8:ℝ)];exact mul_le_mul_of_nonneg_left (scaledLog h l) pc

-- Affine changes made by translations and invertible binary shears.
structure Move (I: Word) (f: Word → Word) : Prop where
  undo: Function.Involutive f
  maps : ∀ x ⊆ I, f x ⊆ I
  ternary : ∀ x y z, f (x ∆ y ∆ z)=f x ∆ f y ∆ f z

variable {f: Word → Word}
theorem imageIn (m: Move I f) (a: A ⊆ I.powerset) : A.image f ⊆ I.powerset := by
  intro x p
  obtain ⟨y,t,rfl⟩ := mem_image.mp p
  exact mem_powerset.mpr (m.maps _ (mem_powerset.mp (a t)))

theorem imageAffine (m: Move I f) (h: affine H) : affine (H.image f) := by
  refine ⟨h.1.image f,?_⟩
  intro z p
  obtain ⟨v,t,w,q,rfl⟩ := plusMem.mp p
  obtain ⟨x,a,y,b,rfl⟩ := plusMem.mp t
  obtain ⟨i,l,rfl⟩ := mem_image.mp a
  obtain ⟨j,k,rfl⟩ := mem_image.mp b
  obtain ⟨r,s,rfl⟩ := mem_image.mp q
  exact mem_image.mpr ⟨i ∆ j ∆ r,h.2 (plusMem.mpr ⟨_,plusMem.mpr ⟨_,l,_,k,rfl⟩,_,s,rfl⟩),
    m.ternary _ _ _⟩

theorem imageDbl (m: Move I f) (A: Family) : doubling (A.image f) ≤ doubling A := by
  have sub: plus (A.image f) (A.image f) ⊆ (plus A A).image (fun x => f x ∆ f ∅) := by
    intro z t
    obtain ⟨_,p,_,q,rfl⟩ := plusMem.mp t
    obtain ⟨x,a,rfl⟩ := mem_image.mp p
    obtain ⟨y,b,rfl⟩ := mem_image.mp q
    have h := m.ternary x y ∅
    rw [show x ∆ y ∆ ∅ = x ∆ y by simp [Finset.symmDiff_def]] at h
    exact mem_image.mpr ⟨_,plusMem.mpr ⟨_,a,_,b,rfl⟩,
      by rw [h,symmDiff_symmDiff_cancel_right]⟩
  rw [doubling,doubling,card_image_of_injective _ m.undo.injective]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le))
    (by positivity)

theorem translate (s: x ⊆ I) : Move I (fun y => y ∆ x) := by
  refine ⟨fun y => symmDiff_symmDiff_cancel_right _ _,fun _ p => xorIn p s,?_⟩
  intro u v w
  rw [←symmDiff_assoc (u ∆ x) v,symmDiff_right_comm u x v,
    symmDiff_symmDiff_cancel_right,symmDiff_assoc]

def shear (i: ℕ) (D x: Word) := if i ∈ x then x ∆ D else x

theorem invertible (d: D ⊆ I) (p: i ∉ D) : Move I (shear i D) := by
  constructor
  · intro x
    by_cases k: i ∈ x <;> simp [shear,k,Finset.mem_symmDiff,p]
  · intro x t
    unfold shear
    split
    · exact xorIn t d
    exact t
  have f (x y: Word) : shear i D (x ∆ y)=shear i D x ∆ shear i D y := by
    ext j
    simp only [shear,mem_symmDiff]
    split_ifs <;> simp only [mem_symmDiff] <;> tauto
  exact fun x y z => by rw [f,f]

def enclosed (I: Word) (A: Family) (c: ℝ) :=
  ∃ V ⊆ I.powerset, affine V ∧ A ⊆ V ∧ (V.card:ℝ) ≤ c*A.card

theorem inverseMove {c: ℝ} (m: Move I f) (u: enclosed I (A.image f) c) :
    enclosed I A c := by
  obtain ⟨V,b,h,s,t⟩ := u
  refine ⟨V.image f,imageIn m b,imageAffine m h,?_,?_⟩
  · exact fun x p => mem_image.mpr ⟨f x,s (mem_image_of_mem _ p),m.undo x⟩
  rw [card_image_of_injective _ m.undo.injective] at t ⊢
  exact t

theorem spansBall {K c: ℝ} (b: Fbound smd K c) (a: A ⊆ I.powerset)
    (p: doubling A ≤ K) (v: standard I ⊆ A) : enclosed I A c := by
  have good (B: Family) (t: Relation.ReflTransGen (moves I 2) A B) :
      B ⊆ I.powerset ∧ B.card=A.card ∧ doubling B ≤ K ∧ standard I ⊆ B := by
    induction t with
    | refl => exact ⟨a,rfl,p,v⟩
    | @tail X Y _ u ih =>
      obtain ⟨J,j,l,rfl⟩ := u
      have q := ih.2.2.2
      have e: comp I J (standard I)=standard I := by rw [standardBall];exact ballPacked _ _ _ j l
      refine ⟨compIn _ _ _,(compSz ih.1 j).trans ih.2.1,?_,e.symm.trans_subset (compMono _ _ q)⟩
      exact (prove_claim_12 _ _ j _ ih.1 ⟨∅,q (by simp [standard])⟩).trans ih.2.2.1
  have finish (B: Family) (t: Relation.ReflTransGen (moves I 2) A B) (s: smd I B) :
      enclosed I A c := by
    obtain ⟨u,m,h,q⟩ := good B t
    obtain ⟨V,w,g,z,l⟩ := b I B u ⟨∅,q (by simp [standard])⟩ s h
    exact ⟨V,w,g,a.trans (standardSpan g (q.trans z)),by rwa [m] at l⟩
  by_cases l : 2 ≤ I.card
  · obtain ⟨B,_,q,t⟩ := prove_claim_15 I A a 2 (by decide) l
    exact finish _ t ((prove_claim_10 _ _ (good B t).1).2.2.1.mp q)
  have y: A=standard I := by
    refine Subset.antisymm ?_ v
    rw [standardBall]
    exact fun x t => mem_filter.mpr ⟨a t,(card_le_card (mem_powerset.mp (a t))).trans (by omega)⟩
  apply finish A .refl
  rw [y,standardBall]
  exact (prove_claim_10 _ _ (ballSub _ _)).2.2.1.mp (ballPacked _ _)

def absent (I: Word) (A: Family) := I.filter fun i => ({i} : Word) ∉ A
theorem grow {i: ℕ} (h: x ∈ A) (t: i ∈ x) (u: i ∈ I) (n: ({i} : Word) ∉ A) :
    absent I (A.image (shear i (x.erase i))) ⊂ absent I A := by
  have v: shear i (x.erase i) x={i} := by
    rw [shear,ite_eq_left t]
    ext j
    by_cases p: j=i
    · subst j;simp [mem_symmDiff,t]
    simp [mem_symmDiff,p]
  refine ⟨?_,fun w => (mem_filter.mp (w (mem_filter.mpr ⟨u,n⟩))).2 (mem_image.mpr ⟨x,h,v⟩)⟩
  intro j p
  obtain ⟨l,b⟩ := mem_filter.mp p
  refine mem_filter.mpr ⟨l,fun q => b ?_⟩
  have ne: i ≠ j := fun e => n (e.symm ▸ q)
  exact mem_image.mpr ⟨_,q,by simp [shear,ne]⟩

theorem reduction {K c: ℝ} (b: Fbound smd K c) : Fbound anySet K c := by
  intro I A a n _ t
  have main (k: ℕ) : ∀ B ⊆ I.powerset, (∅ : Word) ∈ B → doubling B ≤ K →
      (absent I B).card ≤ k → enclosed I B c := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro B u e p l
      let S := B.biUnion id
      have h: S ⊆ I := by
        intro i j
        obtain ⟨x,v,w⟩ := mem_biUnion.mp j
        exact mem_powerset.mp (u v) w
      by_cases m : ∀ i ∈ S, ({i} : Word) ∈ B
      · have v: B ⊆ S.powerset := fun _ g => mem_powerset.mpr fun _ y => mem_biUnion.mpr ⟨_,g,y⟩
        have q: standard S ⊆ B := by
          intro z f
          rcases standardMem.mp f with rfl|⟨i,t,rfl⟩
          · exact e
          exact m i t
        obtain ⟨V,r,o,q',w⟩ := spansBall b v p q
        exact ⟨V,r.trans (powerset_mono.mpr h),o,q',w⟩
      push Not at m
      obtain ⟨i,v,q⟩ := m
      obtain ⟨x,w,z⟩ := mem_biUnion.mp v
      have f := invertible ((erase_subset i x).trans (mem_powerset.mp (u w))) (notMem_erase i x)
      have lt := (card_lt_card (grow w z (h v) q)).trans_le l
      exact inverseMove f (ih _ lt _ (imageIn f u) (mem_image.mpr ⟨_,e,by simp [shear]⟩)
        ((imageDbl f B).trans p) le_rfl)
  obtain ⟨x,p⟩ := n
  have f := translate (mem_powerset.mp (a p))
  exact inverseMove f (main _ _ (imageIn f a) (mem_image.mpr ⟨_,p,by simp⟩)
    ((imageDbl f A).trans t) le_rfl)

theorem prove_claim_3: claim_3 := by
  intro K _ c
  have a: Fbound anySet K c → Fbound lowerSet K c :=
    fun f I A u n _ p => f I A u n trivial p
  have b: Fbound lowerSet K c → Fbound smd K c :=
    fun f I A u n s p => f I A u n s.1 p
  exact ⟨⟨a,fun f => reduction (b f)⟩,b,fun f => a (reduction f)⟩

abbrev Triple := Word × Word × Word
abbrev Bits := Bool × Bool × Bool
def roof (j: ℕ) (x: Word) := x.filter (j ≤ ·)
def loss (I: Word) (r: ℕ) (x y z: Word) :=
  r=0 ∨ ∃ j ∈ I \ (x ∪ y ∪ z), r+(roof j x).card+(roof j y).card+(roof j z).card ≤ (roof j I).card
noncomputable def bad (I: Word) (r: ℕ) :=
  (I.powerset ×ˢ I.powerset ×ˢ I.powerset).filter fun t => loss I r t.1 t.2.1 t.2.2
def bit (i: ℕ) (x: Word) := decide (i ∈ x)
def bits (i: ℕ) (t: Triple) : Bits := (bit i t.1,bit i t.2.1,bit i t.2.2)
def wt (b: Bits) := b.1.toNat+b.2.1.toNat+b.2.2.toNat

theorem roofTop (l: j ≤ i) (x: Word) :
    (roof j x).card=(roof j (x.erase i)).card+(bit i x).toNat := by
  by_cases t: i ∈ x
  · have e: roof j x=insert i (roof j (x.erase i)) := by ext k;simp [roof];grind
    rw [e,card_insert_of_notMem (by simp [roof])]
    simp [bit,t]
  simp [bit,t]

theorem inherited (top: i ∈ I) (l: ∀ j ∈ I, j ≤ i) (h: loss I (r+1) x y z) :
    loss (I.erase i) (r+wt (bit i x,bit i y,bit i z)) (x.erase i) (y.erase i) (z.erase i) := by
  obtain ⟨j,t,u⟩ := h.resolve_left (by omega)
  obtain ⟨v,m⟩ := mem_sdiff.mp t
  have a := l j v
  rw [roofTop a x,roofTop a y,roofTop a z,roofTop a I] at u
  by_cases b: j=i
  · subst j
    have e: roof i (I.erase i)=∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun k h => by
        obtain ⟨s,p⟩ := mem_filter.mp h
        obtain ⟨n,q⟩ := mem_erase.mp s
        exact n (le_antisymm (l _ q) p)
    left
    rw [e,card_empty] at u
    rw [show bit i I=true by simp [bit,v],Bool.toNat_true] at u
    unfold wt
    dsimp
    omega
  right
  refine ⟨j,mem_sdiff.mpr ⟨mem_erase.mpr ⟨b,v⟩,?_⟩,?_⟩
  · simp [b] at *
    exact m
  simp only [wt]
  rw [show bit i I=true by simp [bit,top],Bool.toNat_true] at u
  omega

def restore (i: ℕ) (b: Bool) (x: Word) := if b then insert i x else x
def unpack (i: ℕ) (b: Bits) (t: Triple) : Triple :=
  (restore i b.1 t.1,restore i b.2.1 t.2.1,restore i b.2.2 t.2.2)
theorem recoverBit (i: ℕ) (x: Word) : restore i (bit i x) (x.erase i)=x := by
  by_cases e: i ∈ x <;> simp [bit,restore,e,erase_eq_of_notMem]

theorem countLoss (h: i ∈ I) (m: ∀ j ∈ I, j ≤ i) (r: ℕ) :
    (bad I (r+1)).card ≤ ∑ b: Bits, (bad (I.erase i) (r+wt b)).card := by
  let S := fun b: Bits => bad (I.erase i) (r+wt b)
  have u: bad I (r+1) ⊆ univ.biUnion (fun b => (S b).image (unpack i b)) := by
    rintro ⟨x,y,z⟩ t
    obtain ⟨a,e⟩ := mem_filter.mp t
    simp only [mem_product,mem_powerset] at a
    refine mem_biUnion.mpr ⟨bits i (x,y,z),mem_univ _,mem_image.mpr
      ⟨(x.erase i,y.erase i,z.erase i),mem_filter.mpr ⟨?_,inherited h m e⟩,?_⟩⟩
    · simp only [mem_product,mem_powerset]
      exact ⟨erase_subset_erase _ a.1,erase_subset_erase _ a.2.1,erase_subset_erase _ a.2.2⟩
    simp only [unpack,bits,recoverBit]
  exact ((card_le_card u).trans card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le)

noncomputable def rate := Real.sqrt 5-2
theorem ratePos : 0 < rate := by
  unfold rate
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
theorem rateEq : (1+rate)^3=8*rate := by
  unfold rate
  linear_combination (Real.sqrt 5-3)*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5))

theorem bitSum (c: ℝ) (r: ℕ) :
    (∑ b: Bits, c*rate^(r+wt b)) = 8*c*rate^(r+1) := by
  simp only [Bits,Fintype.sum_prod_type,Fintype.sum_bool,wt,Bool.toNat_true,Bool.toNat_false,pow_add,
    pow_zero,pow_one]
  linear_combination c*rate^r*rateEq

theorem lossBound (I: Word) (r: ℕ) :
    ((bad I r).card:ℝ) ≤ 8^I.card*rate^r ∧
    (0 < r → ((bad I r).card:ℝ) < 8^I.card*rate^r) := by
  induction I using Finset.strongInductionOn generalizing r with
  | _ I ih =>
    rcases r with _|r
    · have e: bad I 0=I.powerset ×ˢ I.powerset ×ˢ I.powerset := by simp [bad,loss]
      rw [e,card_product,card_product,card_powerset,pow_zero,mul_one]
      push_cast
      rw [show (8:ℝ)=2^3 by norm_num,←pow_mul,mul_comm 3,pow_mul]
      exact ⟨le_of_eq (by ring),fun p => p.elim⟩
    have b : ((bad I (r+1)).card:ℝ) < 8^I.card*rate^(r+1) := by
      rcases I.eq_empty_or_nonempty with rfl|u
      · have z: bad ∅ (r+1)=∅ := by simp [bad,loss]
        rw [z,card_empty,Nat.cast_zero,card_empty,pow_zero,one_mul]
        exact pow_pos ratePos _
      let i := I.max' u
      have m := max'_mem I u
      have l := (Nat.cast_le (α:=ℝ)).mpr (countLoss m (fun _ t => le_max' _ _ t) r)
      rw [Nat.cast_sum] at l
      have f (b: Bits) := ih _ (erase_ssubset m) (r+wt b)
      apply lt_of_le_of_lt l
      have sz: I.card=(I.erase i).card+1 := by rw [card_erase_of_mem m];have := card_pos.mpr u;omega
      rw [sz,pow_succ,mul_comm (8^_),←bitSum]
      exact sum_lt_sum (fun b _ => (f b).1)
        ⟨(true,true,true),mem_univ _,(f _).2 (by simp [wt])⟩
    exact ⟨b.le,fun _ => b⟩

def gaps (I x y z: Word) := I \ (x ∪ y ∪ z)

theorem swapRoof {k: ℕ} (p: i ∈ x) (q: k ∉ x) (l: j ≤ i ↔ j ≤ k) :
    (roof j (insert k (x.erase i))).card=(roof j x).card := by
  by_cases c: j ≤ i
  · have d := l.mp c
    have w: roof j (insert k (x.erase i))=insert k (roof j (x.erase i)) := by
      ext n;simp [roof];grind
    rw [w,card_insert_of_notMem (by simp [roof,q]),roofTop c x]
    simp [bit,p]
  have t : ¬j ≤ k := mt l.mpr c
  congr 1
  ext n
  simp [roof];grind

theorem fill (s: smd I A) (a: x ∈ A) (u: ¬loss I r x y z)
    (p: i ∈ x) (q: i ∈ y ∪ z) (h: j ∈ gaps I x y z) (l: j < i) :
    ∃ t ∈ A, ¬loss I r t y z ∧ (gaps I t y z).card < (gaps I x y z).card := by
  let V := (gaps I x y z).filter (· < i)
  have ne: V.Nonempty := ⟨j,mem_filter.mpr ⟨h,l⟩⟩
  let k := V.max' ne
  obtain ⟨m,b⟩ := mem_filter.mp (show k ∈ V from max'_mem V ne)
  have n: k ∉ x := fun a => (mem_sdiff.mp m).2 (mem_union_left _ (mem_union_left _ a))
  let t := insert k (x.erase i)
  have e: gaps I t y z=(gaps I x y z).erase k := by
    ext w
    simp only [gaps,t,mem_sdiff,mem_union,mem_erase,mem_insert] at *
    grind
  refine ⟨t,s.2 _ a i p k (mem_sdiff.mp m).1 b n,fun v => u ?_,by rw [e];exact card_lt_card (erase_ssubset m)⟩
  rcases v with v|⟨w,g,d⟩
  · exact Or.inl v
  change w ∈ gaps I t y z at g
  rw [e] at g
  obtain ⟨_,a⟩ := mem_erase.mp g
  have hi: w ≠ i := fun e => (mem_sdiff.mp a).2 (mem_union_left _ (mem_union_left _ (e.symm ▸ p)))
  have c: w ≤ i ↔ w ≤ k :=
    ⟨fun z => le_max' V w (mem_filter.mpr ⟨a,lt_of_le_of_ne z hi⟩),fun v => v.trans b.le⟩
  unfold t at d
  rw [swapRoof p n c] at d
  exact Or.inr ⟨w,a,d⟩

theorem noMove (s: smd I A) (p: x ∈ A) (u: ¬loss I r x y z)
    (m: ∀ a ∈ A, ¬loss I r a y z → (gaps I x y z).card ≤ (gaps I a y z).card)
    (w: j ∈ gaps I x y z) :
    Disjoint (roof j x) (roof j y ∪ roof j z) := by
  refine disjoint_left.mpr fun i h t => ?_
  obtain ⟨a,l⟩ := mem_filter.mp h
  have b: i ∈ y ∪ z := (mem_union.mp t).elim
    (fun k => mem_union_left _ (mem_filter.mp k).1)
    (fun k => mem_union_right _ (mem_filter.mp k).1)
  have k := lt_of_le_of_ne l fun e => (mem_sdiff.mp w).2
    (mem_union_left _ (mem_union_left _ (e.symm ▸ a)))
  obtain ⟨v,o,n,d⟩ := fill s p u a b w k
  exact not_lt.mpr (m v o n) d

theorem unionLarge {C: Family} (a: A ⊆ I.powerset) (b: B ⊆ I.powerset) (c: C ⊆ I.powerset)
    (l: smd I A) (k: smd I B) (p: x ∈ A) (q: y ∈ B) (t: z ∈ C) (v: ¬loss I r x y z)
    (m: ∀ a ∈ A, ∀ b ∈ B, ¬loss I r a b z →
      (gaps I x y z).card ≤ (gaps I a b z).card) :
    I.card < (x ∪ y ∪ z).card+r := by
  have sub := union_subset (union_subset (mem_powerset.mp (a p)) (mem_powerset.mp (b q)))
    (mem_powerset.mp (c t))
  have eq : (gaps I x y z).card=I.card-(x ∪ y ∪ z).card := card_sdiff_of_subset sub
  by_contra! h
  have hr: r ≠ 0 := fun e => v (Or.inl e)
  have ne : (gaps I x y z).Nonempty := card_pos.mp (by omega)
  let j := (gaps I x y z).min' ne
  have w: j ∈ gaps I x y z := min'_mem _ ne
  have d := noMove l p v (fun _ g => m _ g _ q) w
  have exch (x y: Word) : loss I r x y z ↔ loss I r y x z := by
    unfold loss
    simp only [union_comm x y]
    constructor <;> rintro (h|⟨e,g,f⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e,g,by omega⟩
    · exact Or.inl h
    exact Or.inr ⟨e,g,by omega⟩
  have dy: Disjoint (roof j y) (roof j z) := by
    have hy : ¬loss I r y x z := mt (exch _ _).mp v
    have my (a) (h: a ∈ B) (r' : ¬loss I r a x z) :
        (gaps I y x z).card ≤ (gaps I a x z).card := by
      unfold gaps
      rw [union_comm y x,union_comm a x]
      exact m _ p _ h (mt (exch _ _).mp r')
    exact (noMove k q hy my (by simpa only [gaps,union_comm y x] using w)).mono_right subset_union_right
  let U := roof j x ∪ (roof j y ∪ roof j z)
  have d' : Disjoint (gaps I x y z) U := by
    unfold gaps U roof
    apply disjoint_left.mpr
    intro i
    simp only [mem_union,mem_filter,mem_sdiff]
    tauto
  have e: gaps I x y z ∪ U ⊆ roof j I := by
    intro i g
    rcases mem_union.mp g with g|g
    · exact mem_filter.mpr ⟨(mem_sdiff.mp g).1,min'_le _ _ g⟩
    unfold U roof at g
    apply mem_filter.mpr
    have a := mem_powerset.mp (a p)
    have b := mem_powerset.mp (b q)
    have c := mem_powerset.mp (c t)
    simp only [mem_filter,mem_union] at g
    grind
  have f := card_le_card e
  unfold U at f
  rw [card_union_of_disjoint d',card_union_of_disjoint d,card_union_of_disjoint dy] at f
  exact v (Or.inr ⟨j,w,by omega⟩)

theorem spread (x: Word) (j: J ⊆ I) (d: J.card ≤ 2) (u: A ⊆ I.powerset)
    (m: x ∈ comp I J A) : ∃ y ∈ A, x.card ≤ y.card := by
  by_contra! h
  have p := card_pos.mpr (show (comp I J A).Nonempty from ⟨x,m⟩)
  rw [compSz u j] at p
  obtain ⟨z,b⟩ := card_pos.mp p
  have sub: A ⊆ ball I (x.card-1) :=
    fun _ t => mem_filter.mpr ⟨u t,Nat.le_sub_one_of_lt (h _ t)⟩
  have l := (compMono I J sub).trans_eq (ballPacked _ _ _ j d)
  have := (mem_filter.mp (l m)).2
  have := h z b
  omega

theorem positiveRadius {C: Family} (a: A ⊆ I.powerset) (b: B ⊆ I.powerset)
    (c: C ⊆ I.powerset) (p: 0 < r)
    (h: 8^I.card*rate^r ≤ (A.card:ℝ)*B.card*C.card) :
    ∃ x ∈ plus (plus A B) C, I.card < x.card+r := by
  refine reduceThree a b c
    (fun A B C => 8^I.card*rate^r ≤ (A.card:ℝ)*B.card*C.card →
      ∃ x ∈ plus (plus A B) C, I.card < x.card+r) ?_ ?_ h
  · intro A B C s t u J j l ih hn
    rw [compSz s j,compSz t j,compSz u j] at ih
    obtain ⟨y,m,q⟩ := ih hn
    obtain ⟨x,v,g⟩ := spread y j l (plusIn (plusIn s t) u) (tripleComp j s t u m)
    exact ⟨x,v,by omega⟩
  intro A B C s t u d e f h
  have l : (bad I r).card < (A ×ˢ B ×ˢ C).card := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [card_product,card_product]
    push_cast
    rw [←mul_assoc]
    exact ((lossBound I r).2 p).trans_le h
  obtain ⟨⟨x,y,z⟩,m,n⟩ := exists_mem_notMem_of_card_lt_card l
  simp only [mem_product] at m
  let L := (A ×ˢ B).filter fun q => ¬loss I r q.1 q.2 z
  have ne: L.Nonempty := ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨m.1,m.2.1⟩,
    fun g => n (mem_filter.mpr ⟨mem_product.mpr
      ⟨s m.1,mem_product.mpr ⟨t m.2.1,u m.2.2⟩⟩,g⟩)⟩⟩
  obtain ⟨⟨i,j⟩,v,q⟩ := exists_min_image L (fun b => (gaps I b.1 b.2 z).card) ne
  simp only [L,mem_filter,mem_product] at v
  have high := unionLarge s t u d e v.1.1 v.1.2 m.2.2 v.2
    (fun _ l _ k w => q (_,_) (mem_filter.mpr ⟨mem_product.mpr ⟨l,k⟩,w⟩))
  have a: i ∪ j ∈ plus A B := by
    rw [prove_claim_14 _ _ d.1 e.1]
    exact mem_image.mpr ⟨(i,j),mem_product.mpr v.1,rfl⟩
  have o := (prove_claim_13 I I (Subset.refl _) _ s _ t).2.1 d.1 e.1
  rw [prove_claim_14 _ _ o f.1]
  exact ⟨_,mem_image.mpr ⟨(i ∪ j,z),mem_product.mpr ⟨a,m.2.2⟩,rfl⟩,high⟩

theorem weakRadius {C: Family} (a: A ⊆ I.powerset) (b: B ⊆ I.powerset)
    (c: C ⊆ I.powerset)
    (h: (2:ℝ)^(3*I.card) ≤ (2+Real.sqrt 5)^r*A.card*B.card*C.card) :
    ∃ x ∈ plus (plus A B) C, I.card ≤ x.card+r := by
  have hp := ratePos
  have q: rate ≤ 1 := by unfold rate;nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have m: rate*(2+Real.sqrt 5)=1 := by unfold rate;nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have e : 8^I.card*rate^r ≤ (A.card:ℝ)*B.card*C.card := by
    have k := mul_le_mul_of_nonneg_left h (pow_pos hp r).le
    rw [pow_mul,show (2:ℝ)^3=8 by norm_num,mul_comm _ ((8:ℝ)^I.card),←mul_assoc,←mul_assoc,
      ←mul_assoc,←mul_pow,m,one_pow,one_mul] at k
    exact k
  obtain ⟨x,u,l⟩ := positiveRadius a b c (Nat.succ_pos r) (le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le q (Nat.le_succ r)) (by positivity)) e)
  exact ⟨x,u,by omega⟩

end Audit.A8402

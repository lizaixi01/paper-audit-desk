import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8081

open Finset Filter
open scoped Classical

-- Split just at the change of parity. The first list starts at the largest
-- part, the second at the smallest. Concatenation with the reversed second
-- list recovers the partition. Either list may be empty.
abbrev Parts := List ℕ
abbrev SplitPair := Parts × Parts

inductive Rule | free | once | repeated
  deriving DecidableEq
open Rule

def stride (u : Rule) := if u = once then 1 else 0
def demand (u : Rule) (a : Parts) := u = repeated → ¬ a.Nodup
def colour (p : ℕ) (a : Parts) := ∀ x ∈ a, 0 < x ∧ x%2 = p
def falling (d : ℕ) (a : Parts) := a.Pairwise fun x y => y+d ≤ x
def rising (d : ℕ) (a : Parts) := a.Pairwise fun x y => x+d ≤ y
def shape (p d e gap : ℕ) (a b : Parts) : Prop :=
  colour p a ∧ colour (1-p) b ∧ falling d a ∧ rising e b ∧
    ∀ x ∈ a, ∀ y ∈ b, y+gap ≤ x

def admissible (n p : ℕ) (u v : Rule) (z : SplitPair) :=
  z.1.sum + z.2.sum = n ∧ shape p (stride u) (stride v) 1 z.1 z.2 ∧
    demand u z.1 ∧ demand v z.2

-- Every list of positive integers of sum ≤ n has length and entries ≤ n.
def boundedLists (n : ℕ) : ℕ → Finset Parts
  | 0 => {[]}
  | m+1 => insert [] ((range (n+1) ×ˢ boundedLists n m).image fun p => p.1::p.2)
noncomputable def familyP (n p : ℕ) (u v : Rule) :=
  (boundedLists n n ×ˢ boundedLists n n).filter (admissible n p u v)

-- p=0 means the larger parts are even, p=1 they are odd. The rules
-- apply to the upper then the lower type, in the order of the indices.
noncomputable def cnt (n p : ℕ) (u v : Rule) := (familyP n p u v).card
def touches (z : SplitPair) := ∃ x ∈ z.1, ∃ y ∈ z.2, x = y+1

def claim_1 : Prop :=
  ∀ n : ℕ, (cnt n 0 once once:ℤ) - (cnt n 1 once once:ℤ) =
    (((familyP n 0 once once).filter touches).card:ℤ)

def claim_2 : Prop :=
  ∀ n : ℕ, cnt n 1 once once ≤ cnt n 0 once once ∧
    (11 ≤ n → cnt n 1 once once < cnt n 0 once once)

def claim_3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → cnt n 1 once once < cnt n 0 once free

def claim_4 : Prop :=
  ∀ n : ℕ, cnt n 1 free free ≤ cnt n 0 free free ∧
    (3 ≤ n → cnt n 1 free free < cnt n 0 free free)

def claim_5 : Prop :=
  ∀ n : ℕ, cnt n 0 free once ≤ cnt n 1 free once ∧
    (5 ≤ n → cnt n 0 free once < cnt n 1 free once)

def claim_6 : Prop :=
  ∀ n : ℕ, cnt n 1 once free ≤ cnt n 0 once free ∧
    (2 ≤ n → cnt n 1 once free < cnt n 0 once free)

def claim_7 : Prop :=
  ∀ n : ℕ, 8 ≤ n → cnt n 0 once once < cnt n 1 once free

def evenCounts (a : Parts) := ∀ j, a.count j % 2 = 0
def exceptional (a : Parts) := ∃ m ∈ a, (∀ j ∈ a, j ≤ m) ∧
    ∀ j, (a.count j % 2 = 1 ↔ j = m)

-- No even parts on the left means that the single virtual 0 has
-- multiplicity one. It is not added to the positive parts.
noncomputable def leftBar (n : ℕ) :=
  ((familyP n 1 free free).filter fun z =>
    evenCounts z.1 ∧ (z.2 = [] ∨ exceptional z.2)).card
noncomputable def rightBar (n : ℕ) :=
  ((familyP n 0 free free).filter fun z =>
    exceptional z.1 ∧ exceptional z.2).card

def claim_8 : Prop :=
  ∀ n : ℕ, 3 ≤ n → leftBar (2*n) < rightBar (2*n+1)

def claim_9 : Prop :=
  ∀ k : ℕ, cnt (2*k) 1 free free = cnt (2*k+1) 1 free free

def claim_10 : Prop :=
  ∀ k : ℕ, 1 ≤ k → cnt (2*k-1) 1 free free < cnt (2*k) 1 free free

def claim_11 : Prop :=
  ∀ᶠ n : ℕ in atTop, cnt n 1 free repeated < cnt n 1 repeated free ∧
    cnt n 1 repeated free < cnt n 0 free repeated

def claim_12 : Prop :=
  ∀ᶠ n : ℕ in atTop, cnt n 0 repeated once < cnt n 1 once repeated ∧
    cnt n 1 once repeated < cnt n 1 repeated once

-- Proposition 6 repeats the inequalities printed in Proposition 4.
def claim_13 : Prop :=
  ∀ᶠ n : ℕ in atTop, cnt n 1 free repeated < cnt n 1 repeated free ∧
    cnt n 1 repeated free < cnt n 0 free repeated

variable {a b x y : Parts} {n k d p e g r i j : ℕ} {u v : Rule} {z : SplitPair}

theorem boundedMem (h : colour p a) (hs : a.sum ≤ n) (ht : a.sum ≤ k) :
    a ∈ boundedLists n k := by
  induction k generalizing a with
  | zero =>
    cases a with
    | nil => simp [boundedLists]
    | cons i a =>
      have := (h i (by simp)).1
      rw [List.sum_cons] at ht
      omega
  | succ k ih =>
    cases a with
    | nil => simp [boundedLists]
    | cons i a =>
      have := (h i (by simp)).1
      rw [List.sum_cons] at hs ht
      have rest := ih (a:=a) (fun j hj => h _ (List.mem_cons_of_mem _ hj)) (by omega) (by omega)
      rw [boundedLists]
      exact mem_insert_of_mem (mem_image.mpr ⟨(i,a),
        mem_product.mpr ⟨mem_range.mpr (by omega),rest⟩,rfl⟩)

theorem famMem : z ∈ familyP n p u v ↔ admissible n p u v z := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,h⟩⟩
  · have h1 : z.1.sum ≤ n := (Nat.le_add_right _ _).trans h.1.le
    exact boundedMem h.2.1.1 h1 h1
  have h2 : z.2.sum ≤ n := (Nat.le_add_left _ _).trans h.1.le
  exact boundedMem h.2.1.2.1 h2 h2

theorem uniform : (a,b) ∈ familyP n p u u ↔
    (a.sum+b.sum=n ∧ shape p (stride u) (stride u) 1 a b ∧ demand u a ∧ demand u b) := famMem

theorem uniformSimple (ne : u ≠ repeated) :
    (a,b) ∈ familyP n p u u ↔ (a.sum+b.sum=n ∧ shape p (stride u) (stride u) 1 a b) := by
  simp [uniform,demand,ne]

theorem colorCons : colour p (i::a) ↔ 0 < i ∧ i%2=p ∧ colour p a := by
  simp [colour,and_assoc]

theorem downCons : falling d (i::a) ↔ (∀ x ∈ a, x+d ≤ i) ∧ falling d a :=
  List.pairwise_cons

theorem upCons : rising d (i::a) ↔ (∀ x ∈ a, i+d ≤ x) ∧ rising d a :=
  List.pairwise_cons

theorem colourRev (p : ℕ) (a : Parts) : colour p a.reverse ↔ colour p a := by
  simp [colour]

theorem fallRev (d : ℕ) (b : Parts) : falling d b.reverse ↔ rising d b :=
  List.pairwise_reverse

theorem riseRev (d : ℕ) (a : Parts) : rising d a.reverse ↔ falling d a :=
  List.pairwise_reverse

theorem restShape (h : shape p d e g (i::a) (j::b)) : shape p d e g a b := by
  obtain ⟨u,v,w,z,sep⟩ := h
  exact ⟨(colorCons.mp u).2.2,(colorCons.mp v).2.2,(downCons.mp w).2,(upCons.mp z).2,
    fun x hx y hy => sep _ (List.mem_cons_of_mem _ hx) _ (List.mem_cons_of_mem _ hy)⟩

-- Pair the outermost parts until one parity is exhausted.
def exchange (f g : ℕ → ℕ) : Parts → Parts → SplitPair
  | [], b => (b.reverse,[])
  | a, [] => ([],a.reverse)
  | i::a,j::b =>
    let z := exchange f g a b
    (f i :: z.1,g j :: z.2)

def forward (z : SplitPair) := exchange (·+1) (·-1) z.1 z.2
def backward (z : SplitPair) := exchange (·-1) (·+1) z.1 z.2

theorem exchangeRight (f g) (a) : exchange f g a [] = ([],a.reverse) := by
  cases a <;> rfl

theorem exchangeMembers (f g : ℕ → ℕ) (a b : Parts) :
    (∀ x ∈ (exchange f g a b).1, (∃ i ∈ a, x = f i) ∨ x ∈ b) ∧
    (∀ x ∈ (exchange f g a b).2, (∃ j ∈ b, x = g j) ∨ x ∈ a) := by
  induction a generalizing b with
  | nil => simp [exchange]
  | cons i a ih =>
    cases b with
    | nil => simp [exchange,or_comm]
    | cons j b =>
      rw [exchange]
      obtain ⟨l,r⟩ := ih b
      constructor
      · intro x hx
        rcases List.mem_cons.mp hx with e|h
        · exact Or.inl ⟨i,List.mem_cons_self,e⟩
        rcases l x h with ⟨u,hu,e⟩|h
        · exact Or.inl ⟨u,List.mem_cons_of_mem _ hu,e⟩
        exact Or.inr (List.mem_cons_of_mem _ h)
      intro x hx
      rcases List.mem_cons.mp hx with e|h
      · exact Or.inl ⟨j,List.mem_cons_self,e⟩
      rcases r x h with ⟨u,hu,e⟩|h
      · exact Or.inl ⟨u,List.mem_cons_of_mem _ hu,e⟩
      exact Or.inr (List.mem_cons_of_mem _ h)

theorem exchangeSum (f g : ℕ → ℕ) (a b : Parts)
    (pres : ∀ i ∈ a, ∀ j ∈ b, f i + g j = i+j) :
    (exchange f g a b).1.sum + (exchange f g a b).2.sum = a.sum+b.sum := by
  induction a generalizing b with
  | nil => simp [exchange]
  | cons i a ih =>
    cases b with
    | nil => simp [exchange,add_comm]
    | cons j b =>
      have prev := ih b fun _ x _ y =>
        pres _ (List.mem_cons_of_mem _ x) _ (List.mem_cons_of_mem _ y)
      have pair := pres i List.mem_cons_self j List.mem_cons_self
      simp only [exchange,List.sum_cons]
      omega

theorem undo (f g F G : ℕ → ℕ) (a b : Parts)
    (left : ∀ i ∈ a, F (f i) = i) (right : ∀ j ∈ b, G (g j) = j) :
    exchange F G (exchange f g a b).1 (exchange f g a b).2 = (a,b) := by
  induction a generalizing b with
  | nil => simp [exchange,exchangeRight]
  | cons i a ih =>
    cases b with
    | nil => simp [exchange]
    | cons j b =>
      have prev := ih b (fun _ h => left _ (List.mem_cons_of_mem _ h))
        (fun _ h => right _ (List.mem_cons_of_mem _ h))
      simp only [exchange,prev,left i List.mem_cons_self,right j List.mem_cons_self]

theorem outsideBounds (h : shape p d d g (i::a) (j::b)) :
    (∀ t ∈ a, t+d ≤ i ∧ j+g ≤ t ∧ t%2=p) ∧
    (∀ t ∈ b, j+d ≤ t ∧ t+g ≤ i ∧ t%2=1-p) := by
  obtain ⟨ca,cb,oa,ob,sep⟩ := h
  constructor
  · intro t ht
    have u := List.mem_cons_of_mem i ht
    exact ⟨(downCons.mp oa).1 t ht,sep _ u j List.mem_cons_self,(ca t u).2⟩
  intro t ht
  have u := List.mem_cons_of_mem j ht
  exact ⟨(upCons.mp ob).1 t ht,sep i List.mem_cons_self _ u,(cb t u).2⟩

theorem addEnds (h : shape p d d g a b)
    (c : 0 < i ∧ i%2=p) (r : 0 < j ∧ j%2=1-p) (ij : j+g ≤ i)
    (left : ∀ t ∈ a, t+d ≤ i ∧ j+g ≤ t)
    (right : ∀ t ∈ b, j+d ≤ t ∧ t+g ≤ i) :
    shape p d d g (i::a) (j::b) := by
  obtain ⟨l,hb,ord,ord',sep⟩ := h
  refine ⟨colorCons.mpr ⟨c.1,c.2,l⟩,colorCons.mpr ⟨r.1,r.2,hb⟩,
    downCons.mpr ⟨fun t ht => (left t ht).1,ord⟩,upCons.mpr ⟨fun t ht => (right t ht).1,ord'⟩,?_⟩
  intro x hx y hy
  rcases List.mem_cons.mp hx with e|e <;> rcases List.mem_cons.mp hy with f|f
  · simpa [e,f] using ij
  · exact e.symm ▸ (right _ f).2
  · exact f.symm ▸ (left _ e).2
  exact sep _ e _ f

theorem moveShape (hd : d ≤ 1) (h : shape 1 d d 1 a b) :
    shape 0 d d (1+d) (forward (a,b)).1 (forward (a,b)).2 := by
  induction a generalizing b with
  | nil =>
    refine ⟨(colourRev _ _).mpr h.2.1,?_,(fallRev _ _).mpr h.2.2.2.1,List.Pairwise.nil,?_⟩
    · intro _ hi
      cases hi
    intro _ _ _ hi
    cases hi
  | cons i a ih =>
    cases b with
    | nil =>
      exact ⟨by simp [forward,exchange,colour],(colourRev _ _).mpr h.1,
        by simp [forward,exchange,falling],(riseRev _ _).mpr h.2.2.1,by simp [forward,exchange]⟩
    | cons j b =>
      obtain ⟨ai,bi⟩ := outsideBounds h
      have ci := h.1 i List.mem_cons_self
      have cj := h.2.1 j List.mem_cons_self
      have sep := h.2.2.2.2 i List.mem_cons_self j List.mem_cons_self
      obtain ⟨memL,memR⟩ := exchangeMembers (·+1) (·-1) a b
      apply addEnds (i:=i+1) (j:=j-1) (ih (restShape h)) (by omega) (by omega) (by omega)
      · intro t ht
        rcases memL t ht with ⟨x,hx,rfl⟩|hb
        · have := ai _ hx;omega
        have := bi _ hb;omega
      intro t ht
      rcases memR t ht with ⟨x,hx,rfl⟩|ha
      · have := bi _ hx;omega
      have := ai _ ha;omega

theorem unmoveShape (h : shape 0 1 1 2 a b) :
    shape 1 1 1 1 (backward (a,b)).1 (backward (a,b)).2 := by
  induction a generalizing b with
  | nil =>
    refine ⟨(colourRev _ _).mpr h.2.1,?_,(fallRev _ _).mpr h.2.2.2.1,List.Pairwise.nil,?_⟩
    · intro _ hi
      cases hi
    intro _ _ _ hi
    cases hi
  | cons i a ih =>
    cases b with
    | nil =>
      exact ⟨by simp [backward,exchange,colour],(colourRev _ _).mpr h.1,
        by simp [backward,exchange,falling],(riseRev _ _).mpr h.2.2.1,by simp [backward,exchange]⟩
    | cons j b =>
      obtain ⟨ai,bi⟩ := outsideBounds h
      have ci := h.1 i List.mem_cons_self
      have cj := h.2.1 j List.mem_cons_self
      have sep := h.2.2.2.2 i List.mem_cons_self j List.mem_cons_self
      obtain ⟨memL,memR⟩ := exchangeMembers (·-1) (·+1) a b
      apply addEnds (i:=i-1) (j:=j+1) (ih (restShape h)) (by omega) (by omega) (by omega)
      · intro t ht
        rcases memL t ht with ⟨x,hx,rfl⟩|hb
        · have := ai _ hx;omega
        have := bi _ hb;omega
      intro t ht
      rcases memR t ht with ⟨x,hx,rfl⟩|ha
      · have := bi _ hx;omega
      have := ai _ ha;omega

theorem memberForward (ne : u ≠ repeated) (h : z ∈ familyP n 1 u u) :
    forward z ∈ familyP n 0 u u ∧
      shape 0 (stride u) (stride u) (1+stride u) (forward z).1 (forward z).2 := by
  obtain ⟨a,b⟩ := z
  obtain ⟨hs,w⟩ := (uniformSimple ne).mp h
  have h1 := moveShape (by unfold stride;split <;> decide : stride u ≤ 1) w
  refine ⟨(uniformSimple ne).mpr ⟨?_,?_⟩,h1⟩
  · refine (exchangeSum (·+1) (·-1) a b ?_).trans hs
    intro i hi j hj
    have := (w.2.1 j hj).1
    omega
  obtain ⟨a₁,a₂,a₃,a₄,gap⟩ := h1
  exact ⟨a₁,a₂,a₃,a₄,fun x hx y hy => by have := gap x hx y hy;omega⟩

theorem undoForward (h : z ∈ familyP n 1 u v) : backward (forward z) = z := by
  obtain ⟨a,b⟩ := z
  have hb : colour 0 b := (famMem.mp h).2.1.2.1
  apply undo (·+1) (·-1) (·-1) (·+1) a b
  · intro i hi;omega
  intro j hj
  exact Nat.sub_add_cancel (hb _ hj).1

theorem forwardInject {t : SplitPair} (h : z ∈ familyP n 1 u v) (g : t ∈ familyP n 1 u v)
    (eq : forward z = forward t) : z = t :=
  (undoForward h).symm.trans ((congrArg backward eq).trans (undoForward g))

theorem imageGap (h : z ∈ familyP n 1 once once) : ¬ touches (forward z) := by
  have g := (memberForward (by decide) h).2.2.2.2.2
  rintro ⟨t,ht,w,hw,e⟩
  have u : w+2 ≤ t := g _ ht _ hw
  omega

theorem preimageGap (h : z ∈ familyP n 0 once once) (nt : ¬ touches z) :
    backward z ∈ familyP n 1 once once ∧ forward (backward z) = z := by
  obtain ⟨a,b⟩ := z
  obtain ⟨hs,c,r,s,t,sep⟩ := (uniformSimple (by decide)).mp h
  have wide : shape 0 1 1 2 a b := by
    refine ⟨c,r,s,t,?_⟩
    intro x hx y hy
    have := sep x hx y hy
    have ne : x ≠ y+1 := fun eq => nt ⟨x,hx,y,hy,eq⟩
    omega
  refine ⟨(uniformSimple (by decide)).mpr ⟨?_,unmoveShape wide⟩,?_⟩
  · refine (exchangeSum (·-1) (·+1) a b ?_).trans hs
    intro i hi j hj
    have := (c _ hi).1
    omega
  apply undo (·-1) (·+1) (·+1) (·-1) a b
  · intro i hi;exact Nat.sub_add_cancel (c _ hi).1
  intro j hj;omega

theorem prove_claim_1 : claim_1 := by
  intro n
  have exactImage : cnt n 1 once once =
      ((familyP n 0 once once).filter fun z => ¬ touches z).card := by
    refine card_bij (fun z _ => forward z)
      (fun _ h => mem_filter.mpr ⟨(memberForward (by decide) h).1,imageGap h⟩)
      (fun _ h _ g => forwardInject h g) ?_
    intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact ⟨backward z,(preimageGap a b).1,(preimageGap a b).2⟩
  rw [exactImage]
  unfold cnt
  have eq := card_filter_add_card_filter_not (s:=familyP n 0 once once) touches
  omega

theorem gapWitness (hn : 11 ≤ n) :
    ∃ z ∈ familyP n 0 once once, touches z := by
  by_cases odd : n%2 = 1
  · refine ⟨([n-3,2],[1]),?_,2,by simp,1,by simp,rfl⟩
    rw [uniformSimple (by decide)]
    simp [stride,shape,colour,falling,rising]
    omega
  by_cases eq : n = 12
  · subst n
    refine ⟨([6],[1,5]),?_,6,by simp,5,by simp,rfl⟩
    rw [uniformSimple (by decide)]
    simp [stride,shape,colour,falling,rising]
  refine ⟨([n-8,4],[1,3]),?_,4,by simp,3,by simp,rfl⟩
  rw [uniformSimple (by decide)]
  simp [stride,shape,colour,falling,rising]
  omega

theorem prove_claim_2 : claim_2 := by
  intro n
  have h := prove_claim_1 n
  refine ⟨by omega,fun hn => ?_⟩
  obtain ⟨z,hz,t⟩ := gapWitness hn
  have := card_pos.mpr (show ((familyP n 0 once once).filter touches).Nonempty from
    ⟨z,mem_filter.mpr ⟨hz,t⟩⟩)
  omega

theorem looseOnes (n : ℕ) : colour 1 (List.replicate n 1) ∧ rising 0 (List.replicate n 1) := by
  constructor
  · intro i hi
    rw [(List.mem_replicate.mp hi).2]
    decide
  rw [rising,List.pairwise_replicate]
  exact Or.inr le_rfl

theorem prove_claim_3 : claim_3 := by
  intro n hn
  refine lt_of_le_of_lt (prove_claim_2 n).1 ?_
  apply card_lt_card
  rw [ssubset_def]
  constructor
  · intro z hz
    obtain ⟨sz,c,r,s,t,sep⟩ := (uniformSimple (by decide)).mp (show (z.1,z.2) ∈ _ from hz)
    have rel : rising 0 z.2 := List.Pairwise.imp
      (fun {x y} (h : x+1 ≤ y) => by omega) t
    exact famMem.mpr ⟨sz,⟨c,r,s,rel,sep⟩,by simp [demand],by simp [demand]⟩
  intro rev
  have good : ([],List.replicate n 1) ∈ familyP n 0 once free := by
    obtain ⟨c,r⟩ := looseOnes n
    exact famMem.mpr ⟨by simp,⟨by simp [colour],c,List.Pairwise.nil,r,by simp⟩,
      by simp [demand],by simp [demand]⟩
  have bad : rising 1 (List.replicate n 1) := (famMem.mp (rev good)).2.1.2.2.2.1
  rw [rising,List.pairwise_replicate] at bad
  omega

theorem strictInjection {s t : Finset SplitPair} (f : SplitPair → SplitPair)
    (ok : ∀ z ∈ s, f z ∈ t) (inj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y)
    (w : SplitPair) (hw : w ∈ t) (miss : ∀ z ∈ s, f z ≠ w) : s.card < t.card := by
  have sub : s.image f ⊆ t := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ok _ hz
  rw [← card_image_of_injOn (f:=f) (s:=s) (fun x hx y hy => inj _ hx _ hy)]
  apply card_lt_card
  refine (ssubset_iff_of_subset sub).mpr ⟨w,hw,?_⟩
  intro mem
  obtain ⟨a,ha,eq⟩ := mem_image.mp mem
  exact miss _ ha eq

theorem prove_claim_4 : claim_4 := by
  intro n
  have ok (z) (h : z ∈ familyP n 1 free free) := (memberForward (by decide) h).1
  refine ⟨card_le_card_of_injOn forward (fun z h => ok _ h)
    (fun x hx y hy => forwardInject hx hy),fun hn => ?_⟩
  apply strictInjection forward ok (fun x hx y hy => forwardInject hx hy)
    ([2],List.replicate (n-2) 1)
  · obtain ⟨c,r⟩ := looseOnes (n-2)
    refine (uniformSimple (by decide)).mpr ⟨by simp;omega,
      by simp [colour],c,by simp [falling],r,?_⟩
    intro i hi j hj
    rw [List.mem_singleton.mp hi,(List.mem_replicate.mp hj).2]
  rintro ⟨a,b⟩ h eq
  cases a with
  | nil =>
    have z := congrArg (fun p : SplitPair => p.2.length) eq
    simp [forward,exchange] at z
    omega
  | cons i a =>
    cases b with
    | nil => simp [forward,exchange] at eq
    | cons j b =>
      have low := (famMem.mp h).2.1.2.1 j List.mem_cons_self
      have big := (famMem.mp h).2.1.2.2.2.2 i List.mem_cons_self j List.mem_cons_self
      have top := (List.cons.inj (congrArg Prod.fst eq)).1
      change i+1=2 at top
      omega

-- At the parity boundary it is convenient to read both lists backwards.
def rim (a b : Parts) : SplitPair := (a.reverse,b.reverse)
def interface (a b : Parts) :=
  colour 1 a ∧ colour 0 b ∧ rising 0 a ∧ falling 0 b ∧ ∀ x ∈ a, ∀ y ∈ b, y < x

theorem rimMem : rim a b ∈ familyP n 1 free free ↔ a.sum+b.sum=n ∧ interface a b := by
  rw [rim,uniformSimple (by decide)]
  simp [shape,interface,colourRev,fallRev,riseRev,stride]

def raisePart (z : SplitPair) : SplitPair :=
  match z.2.reverse with
  | [] => rim (1::z.1.reverse) []
  | i::b => rim ((i+1)::z.1.reverse) b

def lowerPart (z : SplitPair) : SplitPair :=
  match z.1.reverse with
  | [] => z
  | i::a => if i=1 then rim a z.2.reverse else rim a ((i-1)::z.2.reverse)

theorem raiseValid (h : z ∈ familyP n 1 free free) :
    raisePart z ∈ familyP (n+1) 1 free free ∧ (raisePart z).1 ≠ [] ∧ lowerPart (raisePart z) = z := by
  have repr : z = rim z.1.reverse z.2.reverse := by simp [rim]
  obtain ⟨a,b,rfl⟩ : ∃ a b, z = rim a b := ⟨_,_,repr⟩
  obtain ⟨sum,ca,cb,aa,bb,sep⟩ := rimMem.mp h
  cases b with
  | nil =>
    rw [show raisePart (rim a []) = rim (1::a) [] by simp [rim,raisePart]]
    refine ⟨rimMem.mpr ⟨by simp at sum;simp [sum,add_comm],colorCons.mpr ⟨by decide,by decide,ca⟩,
      cb,upCons.mpr ⟨fun x hx => (ca _ hx).1,aa⟩,bb,by simp⟩,?_,?_⟩ <;>
      simp [lowerPart,rim]
  | cons i b =>
    rw [show raisePart (rim a (i::b)) = rim ((i+1)::a) b by simp [rim,raisePart]]
    obtain ⟨ip,par,bc⟩ := colorCons.mp cb
    obtain ⟨ub,bo⟩ := downCons.mp bb
    rw [List.sum_cons] at sum
    refine ⟨rimMem.mpr ⟨by rw [List.sum_cons];omega,
      colorCons.mpr ⟨by omega,by omega,ca⟩,bc,upCons.mpr ⟨?_,aa⟩,bo,?_⟩,?_,?_⟩
    · intro x hx
      exact sep _ hx i List.mem_cons_self
    · intro x hx y hy
      rcases List.mem_cons.mp hx with rfl|u
      · have := ub y hy;omega
      exact sep _ u _ (List.mem_cons_of_mem _ hy)
    · simp [rim]
    simp [rim,lowerPart,ip.ne']

theorem lowerValid (h : z ∈ familyP (n+1) 1 free free) (someOdd : z.1 ≠ []) :
    lowerPart z ∈ familyP n 1 free free ∧ raisePart (lowerPart z) = z := by
  have repr : z = rim z.1.reverse z.2.reverse := by simp [rim]
  obtain ⟨a,b,rfl⟩ : ∃ a b, z = rim a b := ⟨_,_,repr⟩
  obtain ⟨sum,ca,cb,aa,bb,sep⟩ := rimMem.mp h
  cases a with
  | nil => simp [rim] at someOdd
  | cons i a =>
    obtain ⟨ip,par,ac⟩ := colorCons.mp ca
    obtain ⟨lb,ao⟩ := upCons.mp aa
    rw [List.sum_cons] at sum
    by_cases one : i = 1
    · subst i
      have empty : b=[] := by
        cases b with
        | nil => rfl
        | cons j b =>
          have := sep _ List.mem_cons_self j List.mem_cons_self
          have := cb j List.mem_cons_self
          omega
      subst b
      rw [show lowerPart (rim (1::a) []) = rim a [] by simp [rim,lowerPart]]
      exact ⟨rimMem.mpr ⟨by omega,ac,cb,ao,bb,by simp⟩,by simp [rim,raisePart]⟩
    rw [show lowerPart (rim (i::a) b) = rim a ((i-1)::b) by simp [rim,lowerPart,one]]
    refine ⟨rimMem.mpr ⟨by rw [List.sum_cons];omega,ac,
      colorCons.mpr ⟨by omega,by omega,cb⟩,ao,downCons.mpr ⟨?_,bb⟩,?_⟩,?_⟩
    · intro y hy
      have := sep _ List.mem_cons_self y hy
      omega
    · intro x hx y hy
      rcases List.mem_cons.mp hy with rfl|m
      · have := lb x hx;omega
      exact sep _ (List.mem_cons_of_mem _ hx) y m
    simp [rim,raisePart,Nat.sub_add_cancel ip]

theorem raiseCount (n : ℕ) : cnt n 1 free free =
    ((familyP (n+1) 1 free free).filter fun z => z.1 ≠ []).card := by
  refine card_bij (fun z _ => raisePart z) (fun _ h =>
    mem_filter.mpr ⟨(raiseValid h).1,(raiseValid h).2.1⟩) ?_ ?_
  · intro z hz w hw eq
    exact (raiseValid hz).2.2.symm.trans ((congrArg lowerPart eq).trans (raiseValid hw).2.2)
  intro w hw
  obtain ⟨mem,non⟩ := mem_filter.mp hw
  exact ⟨_,(lowerValid mem non).1,(lowerValid mem non).2⟩

theorem sumEven (h : colour 0 a) : a.sum%2=0 := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    obtain ⟨_,hi,ha⟩ := colorCons.mp h
    rw [List.sum_cons]
    have := ih ha
    omega

theorem prove_claim_9 : claim_9 := by
  intro k
  rw [raiseCount]
  unfold cnt
  congr 1
  apply filter_true_of_mem
  intro z hz emp
  have a := (famMem.mp hz).1
  rw [emp,List.sum_nil] at a
  have b := sumEven (a:=z.2) (famMem.mp hz).2.1.2.1
  omega

-- The same map always hits exactly the partitions containing an odd
-- part. At positive even size the single part 2k is therefore missed.
theorem prove_claim_10 : claim_10 := by
  intro k hk
  rw [raiseCount,show 2*k-1+1=2*k by omega]
  apply card_lt_card
  apply (ssubset_iff_of_subset (filter_subset _ _)).mpr
  refine ⟨([],[2*k]),?_,by simp⟩
  rw [uniformSimple (by decide)]
  simp [stride,shape,colour,falling,rising]
  omega

-- For Theorem 3.5 the mixed case and the case of repeated evens
-- use the same operation: lower every part once and add as many ones.
def peel (a : Parts) := a.map (fun i => i-1)
def deposit (a b : Parts) : SplitPair :=
  (peel a,List.replicate (a.length+b.length) 1 ++ peel b)
noncomputable def turn (a b : Parts) : SplitPair :=
  if b = [] then ([],a.reverse)
  else if a = [] ∧ rising 1 b then (b.reverse,[])
  else deposit a b

theorem peelRestore (h : ∀ i ∈ a, 0 < i) : (peel a).map (·+1) = a := by
  rw [peel,List.map_map]
  refine Eq.trans (List.map_congr_left (g:=id) ?_) (List.map_id a)
  intro x hx
  exact Nat.sub_add_cancel (h x hx)

theorem peelMass (h : ∀ i ∈ a, 0 < i) : (peel a).sum+a.length = a.sum := by
  induction a with
  | nil => simp [peel]
  | cons i a ih =>
    have hi := h _ List.mem_cons_self
    have rem := ih (fun j hj => h _ (List.mem_cons_of_mem i hj))
    rw [show peel (i::a) = (i-1)::peel a from rfl,List.sum_cons,List.length_cons,List.sum_cons]
    omega

theorem peelColour (h : colour p a) (two : ∀ i ∈ a, 2 ≤ i) (hp : p ≤ 1) :
    colour (1-p) (peel a) := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  have := h i hi
  have := two i hi
  omega

theorem turnShape (h : shape 1 1 0 1 a b) (some : b ≠ []) :
    shape 0 1 0 1 (deposit a b).1 (deposit a b).2 := by
  obtain ⟨ca,cb,da,db,sep⟩ := h
  have ev (i) (hi : i ∈ b) : 2 ≤ i := by have := cb _ hi;omega
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil b some
  have od (i) (hi : i ∈ a) : 3 ≤ i := by
    have := ev j hj
    have := sep i hi j hj
    omega
  have pb : colour 1 (peel b) := peelColour cb ev (by decide)
  let r := a.length+b.length
  obtain ⟨co,ro⟩ := looseOnes r
  change shape 0 1 0 1 (peel a) (List.replicate r 1 ++ peel b)
  refine ⟨peelColour ca (fun i hi => by have := od i hi;omega) le_rfl,?_,?_,?_,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (co x) (pb x)
  · rw [falling,peel,List.pairwise_map]
    have rel : ∀ i ∈ a, ∀ j ∈ a, j+1 ≤ i → j-1+1 ≤ i-1 := by
      intro i hi j hj le
      have := od j hj
      omega
    exact List.Pairwise.imp_of_mem (fun {i j} hi hj => rel i hi j hj) da
  · rw [rising,List.pairwise_append]
    refine ⟨ro,?_,?_⟩
    · rw [peel,List.pairwise_map]
      exact List.Pairwise.imp (fun {x y} (h : x+0 ≤ y) => by omega) db
    intro x hx y hy
    rw [(List.mem_replicate.mp hx).2]
    exact (pb _ hy).1
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp hy with u|u
  · have := od _ hi
    rw [(List.mem_replicate.mp u).2]
    omega
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp u
  have := ev _ ht
  have := sep i hi t ht
  omega

def withdraw (z : SplitPair) : SplitPair :=
  (z.1.map (·+1), (z.2.drop ((z.1.length+z.2.length)/2)).map (·+1))

noncomputable def identify (z : SplitPair) : SplitPair :=
  if z.2 = [] then ([],z.1.reverse)
  else if z.1 = [] ∧ rising 1 z.2 then (z.2.reverse,[])
  else withdraw z

theorem depositSize (a b) :
    (deposit a b).1.length+(deposit a b).2.length = 2*(a.length+b.length) := by
  simp [deposit,peel];omega

theorem paidTwice (hb : b ≠ []) (h : ¬(a = [] ∧ rising 1 b)) :
    2 ≤ a.length+b.length := by
  by_contra! short
  have lb := List.length_pos_iff.mpr hb
  have na : a=[] := List.eq_nil_of_length_eq_zero (by omega)
  apply h
  refine ⟨na,?_⟩
  match b with
  | [] => exact List.Pairwise.nil
  | [_] => simp [rising]
  | _::_::_ => simp at short;omega

theorem depositIdent (c : colour 1 a) (r : colour 0 b) (two : 2 ≤ a.length+b.length) :
    identify (deposit a b) = (a,b) := by
  let d := a.length+b.length
  have non : (deposit a b).2 ≠ [] := by
    intro e
    have := congrArg List.length e
    simp only [deposit,List.length_append,List.length_replicate,List.length_nil] at this
    omega
  have rep : ¬rising 1 (deposit a b).2 := by
    intro h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le two
    simp only [deposit,hk,show 2+k=k+1+1 by omega,List.replicate_succ,List.cons_append] at h
    have := (upCons.mp h).1 _ List.mem_cons_self
    omega
  rw [identify,ite_eq_right non,ite_eq_right (fun h => rep h.2),withdraw,depositSize,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have back : (deposit a b).2.drop d = peel b := List.drop_left' (List.length_replicate)
  exact Prod.ext (peelRestore (fun _ hi => (c _ hi).1))
    ((congrArg (List.map (·+1)) back).trans (peelRestore (fun _ hi => (r _ hi).1)))

theorem turnValid (h : (a,b) ∈ familyP n 1 once free) :
    turn a b ∈ familyP n 0 once free ∧ identify (turn a b) = (a,b) := by
  obtain ⟨sum,sh,_⟩ := famMem.mp h
  change a.sum+b.sum=n at sum
  change shape 1 1 0 1 a b at sh
  have c := sh.1
  have r := sh.2.1
  unfold turn
  split_ifs with empty ex
  · subst b
    have ord : rising 1 a.reverse := (riseRev _ _).mpr sh.2.2.1
    have weak : rising 0 a.reverse := List.Pairwise.imp
      (fun {x y} (u : x+1 ≤ y) => by omega) ord
    refine ⟨famMem.mpr ⟨by simpa using sum,⟨by simp [colour],(colourRev _ _).mpr c,
      List.Pairwise.nil,weak,by simp⟩,by simp [demand],by simp [demand]⟩,?_⟩
    cases a with
    | nil => simp [identify]
    | cons i a => simp only [identify,show (i::a).reverse ≠ [] by simp,
        ite_false,ord,and_self,ite_true,List.reverse_reverse]
  · obtain ⟨rfl,ord⟩ := ex
    exact ⟨famMem.mpr ⟨by simpa using sum,⟨(colourRev _ _).mpr r,by simp [colour],
      (fallRev _ _).mpr ord,List.Pairwise.nil,by simp⟩,by simp [demand],by simp [demand]⟩,
      by simp [identify]⟩
  refine ⟨famMem.mpr ⟨?_,turnShape sh empty,by simp [demand],by simp [demand]⟩,
    depositIdent c r (paidTwice empty ex)⟩
  have sa := peelMass (fun _ hi => (c _ hi).1)
  have sb := peelMass (fun _ hi => (r _ hi).1)
  simp [deposit]
  omega

theorem exceptionalSmall (h : (a,b) ∈ familyP n 1 once free)
    (few : (turn a b).1.length + (turn a b).2.length ≤ 3) :
    ((turn a b).1=[] ∧ rising 1 (turn a b).2) ∨ (turn a b).2=[] := by
  by_cases empty : b = []
  · have strict : falling 1 a := (famMem.mp h).2.1.2.2.1
    rw [turn,ite_eq_left empty]
    exact Or.inl ⟨rfl,(riseRev _ _).mpr strict⟩
  by_cases other : a = [] ∧ rising 1 b
  · rw [turn,ite_eq_right empty,ite_eq_left other]
    exact Or.inr rfl
  rw [turn,ite_eq_right empty,ite_eq_right other,depositSize] at few
  have := paidTwice empty other
  omega

theorem shortMiss (hn : 2 ≤ n) :
    ∃ z ∈ familyP n 0 once free, z.1.length+z.2.length ≤ 3 ∧
      ¬ ((z.1=[] ∧ rising 1 z.2) ∨ z.2=[]) := by
  by_cases eq : n=2
  · subst n
    refine ⟨([],[1,1]),?_,by decide,?_⟩
    · simp [famMem,admissible,demand,stride,shape,colour,falling,rising]
    simp [rising]
  rcases Nat.mod_two_eq_zero_or_one n with p|p
  · refine ⟨([n-2],[1,1]),?_,le_rfl,by simp⟩
    simp [famMem,admissible,demand,stride,shape,colour,falling,rising]
    omega
  refine ⟨([n-1],[1]),?_,by simp,by simp⟩
  simp [famMem,admissible,demand,stride,shape,colour,falling,rising]
  omega

theorem prove_claim_6 : claim_6 := by
  intro n
  let f : SplitPair → SplitPair := fun z => turn z.1 z.2
  have into (z) (hz : z ∈ familyP n 1 once free) :
      f z ∈ familyP n 0 once free := (turnValid (a:=z.1) (b:=z.2) hz).1
  have inj (z) (hz : z ∈ familyP n 1 once free) (t) (ht : t ∈ familyP n 1 once free)
      (eq : f z = f t) : z = t := by
    have iz : identify (f z) = z := (turnValid (a:=z.1) (b:=z.2) hz).2
    have it : identify (f t) = t := (turnValid (a:=t.1) (b:=t.2) ht).2
    exact iz.symm.trans ((congrArg identify eq).trans it)
  refine ⟨card_le_card_of_injOn f (fun _ x => into _ x) (fun x hx y hy => inj x hx y hy),?_⟩
  intro hn
  obtain ⟨z,hz,small,miss⟩ := shortMiss hn
  apply strictInjection f into inj z hz
  rintro ⟨a,b⟩ h rfl
  exact miss (exceptionalSmall h small)

theorem evenLength (h : evenCounts a) : a.length%2 = 0 := by
  have total : (∑ x ∈ a.toFinset, a.count x) = a.length := by
    simp
  rw [← total,sum_nat_mod]
  unfold evenCounts at h
  simp [h]

theorem exceptionalLength (h : exceptional a) : a.length%2 = 1 := by
  obtain ⟨m,hm,_,odd⟩ := h
  have e : evenCounts (a.erase m) := by
    intro j
    by_cases eq : j=m
    · subst j
      have := (odd m).mpr rfl
      rw [List.count_erase_self]
      omega
    have := mt (odd j).mp eq
    rw [List.count_erase_of_ne eq]
    omega
  have := evenLength e
  rw [List.length_erase_of_mem hm] at this
  have pos := List.length_pos_of_mem hm
  omega

theorem evenPair (h : evenCounts (i::a)) (ord : falling 0 (i::a)) :
    ∃ t, a = i::t ∧ evenCounts t := by
  have pos : 0 < a.count i := by
    have e := h i
    simp at e
    omega
  obtain ⟨upper,sorted⟩ := downCons.mp ord
  have present := List.count_pos_iff.mp pos
  cases a with
  | nil => contradiction
  | cons j t =>
    have hi := upper j List.mem_cons_self
    have eq : i = j := by
      rcases List.mem_cons.mp present with e|e
      · exact e
      have := (downCons.mp sorted).1 i e
      omega
    subst j
    refine ⟨t,rfl,?_⟩
    intro x
    have u := h x
    by_cases e : x=i
    · subst x;simp at u;omega
    simpa [Ne.symm e] using u

theorem uniqueTop (h : evenCounts a) (high : ∀ j ∈ a, j ≤ i) : exceptional (i::a) := by
  refine ⟨i,List.mem_cons_self,?_,?_⟩
  · intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.le) (high x)
  intro j
  have := h j
  by_cases eq : i=j
  · subst j;simp;omega
  simp [eq,Ne.symm eq,this]

theorem exReverse (h : exceptional a) : exceptional a.reverse := by
  obtain ⟨i,hi,top,one⟩ := h
  exact ⟨i,by simpa using hi,fun j hj => top _ (by simpa using hj),by simpa using one⟩

theorem peelCount (h : colour p a) (j : ℕ) : (peel a).count j = a.count (j+1) := by
  have e := List.count_map_of_injective (peel a) (fun k => k+1) (fun _ _ e => Nat.add_right_cancel e) j
  rwa [peelRestore (fun i hi => (h _ hi).1),eq_comm] at e

theorem peelEven (h : colour p a) (ev : evenCounts a) : evenCounts (peel a) :=
  fun j => (peelCount h j ▸ ev (j+1))

theorem peelMax (hs : colour 0 b) (exc : exceptional b) (r : ℕ) (he : r%2=0) :
    exceptional (List.replicate r 1 ++ peel b) := by
  obtain ⟨m,hm,hi,odd⟩ := exc
  have e := hs m hm
  refine ⟨m-1,List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨m,hm,rfl⟩)),?_,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with h|h
    · rw [(List.mem_replicate.mp h).2];omega
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact Nat.sub_le_sub_right (hi _ hx) 1
  intro j
  rw [List.count_append,List.count_replicate,peelCount hs j]
  have := odd (j+1)
  split <;> omega

def mixedImage (i : ℕ) (a b : Parts) : SplitPair :=
  (2*i::peel a,List.replicate (1+a.length+b.length) 1 ++ peel b)

def barMap : SplitPair → SplitPair
  | ([],b) => (b.reverse,[1])
  | (i::a,[]) => ([i+1],a.reverse)
  | (i::_::a,b) => mixedImage i a b
  | _ => ([],[])

def closeHit (z : SplitPair) := ∃ i ∈ z.2, z.1 = [i+1]

noncomputable def barRestore (z : SplitPair) : SplitPair :=
  if z.2 = [1] then ([],z.1.reverse)
  else if closeHit z then ((z.1.headD 0 - 1) :: z.2.reverse,[])
  else let t := z.1.headD 0 / 2
       (t::t::(z.1.tail.map (·+1)),
        (z.2.drop ((z.1.length+z.2.length)/2)).map (·+1))

noncomputable def barA (n : ℕ) := (familyP n 1 free free).filter fun z =>
  evenCounts z.1 ∧ (z.2=[] ∨ exceptional z.2)
noncomputable def barB (n : ℕ) := (familyP n 0 free free).filter fun z =>
  exceptional z.1 ∧ exceptional z.2

theorem lowerImage (mix : shape 1 0 0 1 (i::i::a) b)
    (some : b ≠ []) (ae : evenCounts a) (be : exceptional b)
    (sum : (i::i::a).sum+b.sum=n) :
    mixedImage i a b ∈ barB (n+1) ∧ barRestore (mixedImage i a b) = (i::i::a,b) ∧ 3 ≤ i := by
  obtain ⟨ca,cb,fa,rb,sep⟩ := mix
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil b some
  have ev (x) (hx : x ∈ b) : 2 ≤ x := by have := cb x hx;omega
  have low : ∀ x ∈ b, x+1 ≤ i := sep _ List.mem_cons_self
  have ip : 3 ≤ i := by have := low j hj;have := ev j hj;omega
  have odd : colour 1 a := (colorCons.mp (colorCons.mp ca).2.2).2.2
  have pa (x) (hx : x ∈ a) := List.mem_cons_of_mem i (List.mem_cons_of_mem i hx)
  have bound (x) (hx : x ∈ a) : x ≤ i := (downCons.mp fa).1 _ (List.mem_cons_of_mem _ hx)
  have high (x) (hx : x ∈ a) : 3 ≤ x := by
    have := sep _ (pa x hx) _ hj
    have := ev j hj
    omega
  let k := 1+a.length+b.length
  have long : 2 ≤ k := by have := List.length_pos_iff.mpr some;unfold k;omega
  have ke : k%2=0 := by
    have := evenLength ae
    have := exceptionalLength be
    unfold k;omega
  have pb : colour 1 (peel b) := peelColour cb ev (by decide)
  have upper (x) (hx : x ∈ peel a) : x ≤ 2*i := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have := bound _ hz;omega
  let w := List.replicate k 1 ++ peel b
  have lower (y) (hy : y ∈ w) : y+1 < 2*i := by
    rcases List.mem_append.mp hy with h|h
    · rw [(List.mem_replicate.mp h).2];omega
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have := low _ hx;omega
  have left : colour 0 (peel a) := peelColour odd (fun x hx => le_trans (by decide : 2 ≤ 3) (high x hx)) (by decide)
  have parts : shape 0 0 0 1 (2*i::peel a) w := by
    obtain ⟨one,sorted⟩ := looseOnes k
    refine ⟨colorCons.mpr ⟨by omega,by omega,left⟩,?_,downCons.mpr ⟨upper,?_⟩,?_,?_⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (one x) (pb x)
    · rw [falling,peel,List.pairwise_map]
      exact List.Pairwise.imp (fun {x y} (h : y+0 ≤ x) => by omega)
        (downCons.mp (downCons.mp fa).2).2
    · rw [rising,List.pairwise_append]
      refine ⟨sorted,?_,?_⟩
      · rw [peel,List.pairwise_map]
        exact List.Pairwise.imp (fun {x y} (h : x+0 ≤ y) => by omega) rb
      intro x hx y hy
      rw [(List.mem_replicate.mp hx).2]
      exact (pb _ hy).1
    intro x hx y hy
    rcases List.mem_cons.mp hx with e|h
    · rw [e];exact (lower y hy).le
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have := high _ hz
    rcases List.mem_append.mp hy with h|h
    · rw [(List.mem_replicate.mp h).2];omega
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have := ev _ hv
    have := sep _ (pa _ hz) _ hv
    omega
  refine ⟨mem_filter.mpr ⟨(uniformSimple (by decide)).mpr ⟨?_,parts⟩,
    uniqueTop (peelEven odd ae) upper,peelMax cb be _ ke⟩,?_,ip⟩
  · have := peelMass (fun _ hx => (odd _ hx).1)
    have := peelMass (fun _ hx => (cb _ hx).1)
    simp only [List.sum_cons] at sum
    change (2*i::peel a).sum+w.sum=n+1
    simp [w,k]
    omega
  have notOne : w ≠ [1] := by
    intro h
    have := congrArg List.length h
    simp only [w,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at this
    omega
  have far : ¬ closeHit (mixedImage i a b) := by
    rintro ⟨x,hx,e⟩
    exact (lower x hx).ne (List.cons.inj e).1.symm
  have len : ((mixedImage i a b).1.length+(mixedImage i a b).2.length)/2=k := by
    simp [mixedImage,peel,k];omega
  have tail : w.drop k = peel b := List.drop_left' List.length_replicate
  rw [barRestore,ite_eq_right (show (mixedImage i a b).2 ≠ [1] from notOne),ite_eq_right far,len]
  change ((2*i/2) :: (2*i/2) :: (peel a).map (·+1),(w.drop k).map (·+1)) = _
  rw [tail,peelRestore (fun _ hi => (odd _ hi).1),peelRestore (fun _ hi => (cb _ hi).1),
    Nat.mul_div_cancel_left _ (by decide : 0<2)]

def barLabel (z : SplitPair) :=
  z.2 = [1] ∨ closeHit z ∨ (6 ≤ z.1.headD 0 ∧ 3 ≤ z.2.length)

theorem exceptionalOne (i : ℕ) : exceptional [i] :=
  uniqueTop (by simp [evenCounts]) (by simp)

theorem barValid (hn : 6 ≤ n) (h : z ∈ barA n) :
    barMap z ∈ barB (n+1) ∧ barRestore (barMap z) = z ∧ barLabel (barMap z) := by
  obtain ⟨a,b⟩ := z
  obtain ⟨mem,ea,eb⟩ := mem_filter.mp h
  obtain ⟨sum,sh⟩ := (uniformSimple (by decide)).mp mem
  change evenCounts a at ea
  change b=[] ∨ exceptional b at eb
  change shape 1 0 0 1 a b at sh
  cases a with
  | nil =>
    have some : b ≠ [] := by intro e;subst b;simp at sum;omega
    have c : colour 0 b := sh.2.1
    refine ⟨mem_filter.mpr ⟨(uniformSimple (by decide)).mpr ⟨?_,
      (colourRev _ _).mpr c,by simp [colour],(fallRev _ _).mpr sh.2.2.2.1,
      by simp [rising],?_⟩,exReverse (eb.resolve_left some),exceptionalOne 1⟩,
      by simp [barRestore,barMap],Or.inl rfl⟩
    · simpa [barMap] using sum
    · intro x hx y hy
      have := c x (List.mem_reverse.mp hx)
      rw [List.mem_singleton.mp hy]
      omega
  | cons i a =>
    obtain ⟨a,rfl,ev⟩ := evenPair ea sh.2.2.1
    by_cases empty : b = []
    · subst b
      have upper (j) (hj : j ∈ i::a) : j ≤ i := (downCons.mp sh.2.2.1).1 _ hj
      have tag : closeHit ([i+1],(i::a).reverse) :=
        ⟨i,List.mem_reverse.mpr List.mem_cons_self,rfl⟩
      have notSingle : (i::a).reverse ≠ [1] := by
        intro eq
        have t := congrArg List.reverse eq
        simp at t
        obtain ⟨rfl,rfl⟩ := t
        simp at sum
        omega
      rw [barMap]
      refine ⟨mem_filter.mpr ⟨(uniformSimple (by decide)).mpr ⟨?_,?_,?_,?_,?_,?_⟩,
        exceptionalOne _,exReverse (uniqueTop ev (fun x hx => upper _ (List.mem_cons_of_mem _ hx)))⟩,
        ?_,Or.inr (Or.inl tag)⟩
      · simp at sum ⊢;omega
      · have := sh.1 i List.mem_cons_self
        simp [colour];omega
      · exact (colourRev _ _).mpr (colorCons.mp sh.1).2.2
      · simp [falling]
      · exact (riseRev _ _).mpr (downCons.mp sh.2.2.1).2
      · intro x hx y hy
        rw [List.mem_singleton.mp hx]
        exact Nat.succ_le_succ (upper y (List.mem_reverse.mp hy))
      simp only [barRestore,notSingle,ite_false,tag,ite_true,List.headD_cons,List.reverse_reverse,
        Nat.add_sub_cancel]
    obtain ⟨part,back,lo⟩ := lowerImage sh empty ev (eb.resolve_left empty) sum
    rw [show barMap (i::i::a,b) = mixedImage i a b by cases b <;> simp_all [barMap]]
    have len := List.length_pos_iff.mpr empty
    refine ⟨part,back,Or.inr (Or.inr ?_)⟩
    simp [mixedImage,peel];omega

theorem omittedBar (hn : 3 ≤ n) :
    ∃ w ∈ barB (2*n+1), ¬barLabel w := by
  by_cases e : n=3
  · subst n
    have odd : exceptional [1,1,1] := by
      apply uniqueTop
      · intro x;by_cases h : x=1 <;> simp [h,Ne.symm]
      simp
    refine ⟨([4],[1,1,1]),?_,?_⟩
    · rw [barB,mem_filter]
      refine ⟨?_,exceptionalOne 4,odd⟩
      rw [uniformSimple (by decide)]
      simp [shape,colour,stride,falling,rising]
    simp [barLabel,closeHit]
  refine ⟨([2*n-2],[3]),mem_filter.mpr ⟨?_,exceptionalOne _,exceptionalOne _⟩,?_⟩
  · rw [uniformSimple (by decide)]
    simp [shape,stride,colour,falling,rising]
    omega
  simp [barLabel,closeHit];omega

theorem prove_claim_8 : claim_8 := by
  intro n hn
  obtain ⟨w,hw,out⟩ := omittedBar hn
  have h {z : SplitPair} (hz : z ∈ barA (2*n)) := barValid (by omega) hz
  refine strictInjection (s:=barA (2*n)) (t:=barB (2*n+1)) barMap (fun _ hz => (h hz).1)
    ?_ w hw ?_
  · intro x hx y hy eq
    exact (h hx).2.1.symm.trans ((congrArg barRestore eq).trans (h hy).2.1)
  intro x hx eq
  exact out (eq ▸ (h hx).2.2)

end Audit.A8081

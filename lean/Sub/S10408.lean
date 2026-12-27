import Mathlib
import Audit.A8199

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10408

open Audit.A8199
open scoped Classical

variable {k r p t i j u d v n l : ℕ} {a b : Shape}

theorem noClose (c : C k r a) (hu : (u,d) ∈ a) (ev : u%2=0) : (u+2,d) ∉ a := by
  intro hw
  have := separated c hw hu (by omega)
  omega

theorem forcedMark (c : C k r a) (lo : belowOdd a (u+1)) (ev : u%2=0)
    (f : (u+2,v) ∈ a) (pd : 0 < d) (b : d ≤ v) (no : (u,d) ∉ a) :
    (u+2,d) ∈ a := by
  rcases b.eq_or_lt with e | lt
  · rwa [e]
  obtain ⟨y,hy,m,n⟩ := c.least _ f d pd lt
  change y ≤ u+2 at m
  change u+2 < y+2+(1-(u+2)%2) at n
  have ne : y ≠ u := fun e => no (e ▸ hy)
  have od : y ≠ u+1 := by
    intro e
    have : y < u+1 := lo _ hy (by dsimp; omega)
    omega
  have : y=u+2 := by omega
  rwa [this] at hy

theorem countSplit (u d : ℕ) (a : Shape) :
    (parts a).count u = a.count (u,d) + (parts (a.filter fun z => z.2 != d)).count u := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    obtain ⟨v,m⟩ := x
    by_cases e : v=u <;> by_cases f : m=d <;>
      simp [parts,e,f] at * <;> omega

theorem countRowTwo (c : C k r a) (m : (u,2) ∈ a) :
    (parts a).count u = 1 + (parts (a.filter fun z => z.2 != 2)).count u := by
  have nodup : a.Nodup := c.ordered.imp (by
    intro x y h e
    subst y
    have := h.2.2 rfl
    omega)
  rw [countSplit u 2,List.count_eq_one_of_mem nodup m]

theorem countOther (c : C k r a) (m : (u,2) ∈ a) (v : ℕ) (e : v≠2) (mem : (u,v) ∈ a) :
    2 ≤ (parts a).count u := by
  have w : u ∈ parts (a.filter fun z => z.2 != 2) :=
    inParts.mpr ⟨v,List.mem_filter.mpr ⟨mem,by simpa⟩⟩
  rw [countRowTwo c m]
  have := List.count_pos_iff.mpr w
  omega


theorem eqBelow (h : EqualC k r p t a) (b : 2*t+2 ≤ u) : belowOdd a u :=
  fun x hx f => (h.largest.2 x hx f).trans_le b

theorem zeroAtNext (par : parameters k r) (h : EqualC k r p t a)
    (q : at₂ a (p+1) (2*t+2)) : tag a (p+1)=0 := by
  rcases (prove_claim_8 k r par a h.valid t h.largest).1 _ q with w|w
  · exact w
  have := uniqueAtIndex h.valid (h.two ⟨_,q,w⟩) q
  omega

theorem chainAcross (f : at₂ a p (2*t+6)) (q : at₂ a (p+1) (2*t+2)) (l : i ≤ p) :
    chain a (p+1) i ↔ chain a p i := by
  have := f.2.2
  have := q.2.2
  have := q.2.1
  unfold chain chainAt
  omega

theorem firstLow (par : parameters k r) (h : EqualC k r p t a)
    (q : at₂ a (p+1) (2*t+2)) : ∃ s, chain a (p+1) s ∧ ¬occurs a s ∧
      ∀ i, i < s → chain a (p+1) i → tag a i=3 := by
  let U := {i | chainAt a i (p+1) ∧ low a i}
  have w := zeroAtNext par h q
  have non : U.Nonempty := ⟨p+1,⟨q.1,le_rfl,q.2.1,by simp⟩,Or.inl w⟩
  have least : IsLeast U (sInf U) := ⟨Nat.sInf_mem non,fun _ m => Nat.sInf_le m⟩
  exact ⟨sInf U,least.1.1,prove_claim_9 k r par p t a h q _ least⟩

theorem threeNotOnce (h : EqualC k r p t a) (q : at₂ a (p+1) (2*t+2))
    (ci : chain a (p+1) i) (w : tag a i=3) : ¬singleAt a i := by
  obtain ⟨z,l,b,v⟩ := ci
  have := q.2.2
  have f : at₂ a i (val₂ a i) := ⟨z,l.trans b,rfl⟩
  have m := (selfTag f (eqBelow h (by omega))).mp w
  have := countOther h.valid (atMem f) 1 (by decide) m
  unfold singleAt
  omega


theorem edgeNext (par : parameters k r) (h : EqualC k r p t a) (l : aboveAt a p (2*t+4))
    (m : (2*t+2,2) ∈ a) : at₂ a (p+1) (2*t+2) := by
  obtain ⟨i,fi⟩ := findVal m
  rcases (prove_claim_8 k r par a h.valid t h.largest).1 i fi with z|w
  · exact (h.zero ⟨i,fi,z⟩).1
  have f := h.two ⟨i,fi,w⟩
  have := f.1
  have := f.2.2
  unfold aboveAt at l
  omega

theorem edgeAtSix (par : parameters k r) (h : EqualC k r p t a) (l : aboveAt a p (2*t+6))
    (m : 2*t+2 ∈ parts a) : at₂ a (p+1) (2*t+2) := by
  unfold aboveAt at l
  apply edgeNext par h (by unfold aboveAt; omega)
  by_contra miss
  have f := (h.missing m miss).1
  have := f.1
  have := f.2.2
  omega

theorem edgeSingle (par : parameters k r) (h : EqualC k r p t a)
    (q : at₂ a (p+1) (2*t+2))
    (none : ∀ i, i < p+1 → chain a (p+1) i → occurs a i) :
    (parts a).count (2*t+2) = 1 ∧ 2*t+4 ∉ parts a := by
  obtain ⟨s,cs,no,tags⟩ := firstLow par h q
  have eq : s=p+1 := le_antisymm cs.2.1 (le_of_not_gt fun lt => no (none _ lt cs))
  subst s
  obtain ⟨i,ci,w⟩ := (h.zero ⟨_,q,zeroAtNext par h q⟩).2
  have e : i=p+1 := le_antisymm ci.2.1
    (le_of_not_gt fun lt => threeNotOnce h q ci (tags _ lt ci) w)
  subst i
  unfold occurs at no
  rw [q.2.2] at w no
  exact ⟨w,no⟩

theorem noFour (h : EqualC k r p t a) (l : aboveAt a p (2*t+6)) : (2*t+4,2) ∉ a := by
  intro m
  obtain ⟨i,f⟩ := findVal m
  have z := f.1
  have e := f.2.2
  rcases le_or_gt i p with le|gt
  · have := spanGap h.valid z le h.limit
    unfold aboveAt at l
    omega
  have := spanGap h.valid (show 0 < p+1 by omega) gt f.2.1
  have := h.right
  omega

theorem earlyEqualLaw (par : parameters k r) (h : EqualC k r p t a)
    (l : aboveAt a p (2*t+6)) (early : j ≤ 3)
    (none : at₂ a (p+1) (2*t+2) → ∀ i, i < p+1 → chain a (p+1) i → occurs a i) :
    indexLaw t j (2*t+2) a true := by
  have no : ¬ (2*t+2 ∈ parts a ∧ 2*t+4 ∈ parts a) := by
    rintro ⟨b,c⟩
    have q := edgeAtSix par h l b
    exact (edgeSingle par h q (none q)).2 c
  refine ⟨no,fun _ => ⟨?_,?_,no⟩,fun z => by omega,fun z => by omega⟩
  · intro v m
    have q := edgeAtSix par h l (inParts.mpr ⟨v,m⟩)
    have cnt := (edgeSingle par h q (none q)).1
    change v=2
    by_contra ne
    have := countOther h.valid (atMem q) v ne m
    omega
  intro v m
  have pos : 0 < v := (h.valid.bounds _ m).2.1
  have miss : (2*t+2,2) ∉ a := fun f => no ⟨inParts.mpr ⟨2,f⟩,inParts.mpr ⟨v,m⟩⟩
  by_contra ne
  exact noFour h l (forcedMark h.valid (eqBelow h (by omega)) (by omega) m
    (by decide) (by omega) miss)

theorem earlyEqual (par : parameters k r) (h : EqualC k r p t a) (l : 1 ≤ j)
    (u : j ≤ 3) (s : equalCase p t a j) : indexLaw t j (2*t+2) a true := by
  interval_cases j
  · have large : aboveAt a p (2*t+8) := s
    unfold aboveAt at large
    refine earlyEqualLaw par h (by unfold aboveAt; omega) (by decide) ?_
    intro q i lt ci
    have b := q.2.2
    have lo := eqBelow h b.ge
    have step := chainNext h.valid ci lo lt
    have z := ci.1
    have lower := gapTotal h.valid z (show i ≤ p by omega) h.limit
      (eqBelow h (by omega))
    have := ci.2.2.2
    omega
  · have f : at₂ a p (2*t+6) := s.1
    refine earlyEqualLaw par h (Or.inr f.2.2.ge) (by decide) ?_
    intro q
    have lt : val₂ a (p+1) < 2*t+2 := s.2.2.1
    have := q.2.2
    omega
  have f : at₂ a p (2*t+6) := s.1
  refine earlyEqualLaw par h (Or.inr f.2.2.ge) (by decide) ?_
  intro q i lt ci
  exact s.2.2.2 i ((chainAcross f q (by omega)).mp ci)

theorem midEqual (par : parameters k r) (h : EqualC k r p t a) (l : 4 ≤ j)
    (u : j ≤ 5) (s : equalCase p t a j) : 2*t+2 ∉ parts a := by
  intro seen
  interval_cases j
  · have f : at₂ a p (2*t+6) := s.1
    have lt : val₂ a (p+1) < 2*t+2 := s.2.2.1
    have := (edgeAtSix par h (Or.inr f.2.2.ge) seen).2.2
    omega
  have f : at₂ a p (2*t+4) := s.1
  have miss : (2*t+2,2) ∉ a := by
    intro m
    exact noClose h.valid m (by omega) (atMem f)
  obtain ⟨i,ci,no⟩ := (h.missing seen miss).2.2
  exact no (s.2.2 i ci)


theorem splitTop (n : ℕ) (ord : a.Pairwise before) :
    ∃ x y : Shape, a = x ++ y ∧ (∀ z ∈ x, n < z.1) ∧ ∀ z ∈ y, z.1 ≤ n := by
  induction a with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons z a ih =>
    obtain ⟨hd,tl⟩ := List.pairwise_cons.mp ord
    by_cases e : n < z.1
    · obtain ⟨x,y,eq,hx,hy⟩ := ih tl
      exact ⟨z::x,y,by simp [eq],by simpa using And.intro e hx,hy⟩
    refine ⟨[],z::a,rfl,by simp,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · omega
    exact (hd w hw).1.trans (by omega)


-- At the boundary, 2t+2 can only have mark 2 and cannot coexist with 2t+4.
structure Window (p t : ℕ) (a : Shape) : Prop where
  left : aboveAt a p (2*t+4)
  only : ∀ v, (2*t+2,v) ∈ a → v=2
  gap : 2*t+2 ∈ parts a → 2*t+4 ∉ parts a

theorem window (par : parameters k r) (h : EqualC k r p t a) (lo : 1 ≤ j) (hi : j ≤ 5)
    (s : equalCase p t a j) : Window p t a := by
  have big : aboveAt a p (2*t+4) := by
    have inc : at₂ a p (2*t+6) → aboveAt a p (2*t+4) :=
      fun f => Or.inr (by have := f.2.2; omega)
    interval_cases j
    · change aboveAt a p (2*t+8) at s
      unfold aboveAt at *
      omega
    · exact inc s.1
    · exact inc s.1
    · exact inc s.1
    exact Or.inr s.1.2.2.ge
  by_cases le : j ≤ 3
  · have g := earlyEqual par h lo le s
    exact ⟨big,(g.2.1 le).1,fun m n => g.1 ⟨m,n⟩⟩
  have no := midEqual par h (by omega) hi s
  exact ⟨big,fun v m => (no (inParts.mpr ⟨v,m⟩)).elim,fun m => (no m).elim⟩

theorem takeSingle (ord : a.Pairwise before)
    (m : (u,v) ∈ a) (only : ∀ n, (u,n) ∈ a → n=v) :
    ∃ x y : Shape, a=x++((u,v)::y) ∧ (∀ z ∈ x, u<z.1) ∧ (∀ z ∈ y, z.1<u) := by
  obtain ⟨x,y,eq⟩ := List.append_of_mem m
  rw [eq] at ord
  obtain ⟨_,tl,lt⟩ := List.pairwise_append.mp ord
  refine ⟨x,y,eq,?_,?_⟩
  · rintro ⟨w,i⟩ hz
    have z := lt _ hz (u,v) (by simp)
    have le : u ≤ w := z.1
    by_contra bad
    have e : w=u := by dsimp at bad; omega
    subst w
    have vi : v < i := (z.2.1 rfl).2
    have := only i (by rw [eq]; simp [hz])
    omega
  rintro ⟨w,i⟩ hz
  have z := (List.pairwise_cons.mp tl).1 _ hz
  have le : w ≤ u := z.1
  by_contra bad
  have e : w=u := by dsimp at bad; omega
  subst w
  have vi : i < v := (z.2.1 rfl).2
  have := only i (by rw [eq]; simp [hz])
  omega

theorem openWindow (h : EqualC k r p t a) (w : Window p t a) :
    ∃ (x y : Shape) (d : ℕ),
      a=x++((if 2*t+2 ∈ parts a then [(2*t+2,2)] else []) ++ ((2*t+1,d)::y)) ∧
      (∀ z ∈ x, 2*t+4 ≤ z.1) ∧ (∀ z ∈ y, z.1 ≤ 2*t) := by
  obtain ⟨d,md⟩ := inParts.mp h.largest.1
  have top : ∃ x z : Shape, a=x++((if 2*t+2 ∈ parts a then [(2*t+2,2)] else []) ++ z)
      ∧ (∀ v ∈ x, 2*t+2 < v.1) ∧ (∀ v ∈ z, v.1 < 2*t+2) := by
    by_cases m : 2*t+2 ∈ parts a
    · obtain ⟨v,hv⟩ := inParts.mp m
      have := w.only v hv
      subst v
      obtain ⟨x,y,eq,hi,lo⟩ := takeSingle h.valid.ordered hv w.only
      exact ⟨x,y,by rw [ite_eq_left m]; exact eq,hi,lo⟩
    obtain ⟨x,y,eq,hi,lo⟩ := splitTop (2*t+2) h.valid.ordered
    refine ⟨x,y,by rw [ite_eq_right m]; exact eq,hi,?_⟩
    rintro ⟨u,v⟩ mem
    have le : u ≤ 2*t+2 := lo _ mem
    change u < 2*t+2
    by_contra bad
    have e : u=2*t+2 := by omega
    subst u
    exact m (inParts.mpr ⟨v,by rw [eq];simp [mem]⟩)
  obtain ⟨x,z,eq,hx,hz⟩ := top
  have high (v) (m : v ∈ x) : 2*t+4 ≤ v.1 := by
    have := hx v m
    by_contra! bad
    have := h.largest.2 v (by rw [eq];simp [m]) (by omega)
    omega
  have mz : (2*t+1,d) ∈ z := by
    have ne : (2*t+1,d) ∉ x := by
      intro f
      have : 2*t+2 < 2*t+1 := hx _ f
      omega
    rw [eq] at md
    by_cases seen : 2*t+2 ∈ parts a <;> simpa [seen,ne] using md
  cases z with
  | nil => simp at mz
  | cons v y =>
    have ord := h.valid.ordered
    rw [eq] at ord
    have first := (List.pairwise_cons.mp
      (List.pairwise_append.mp (List.pairwise_append.mp ord).2.1).2.1).1
    have e : v=(2*t+1,d) := by
      rcases List.mem_cons.mp mz with e|m
      · exact e.symm
      have cmp := first _ m
      have le : 2*t+1 ≤ v.1 := cmp.1
      have := hz v (by simp)
      have : v.1%2=0 := (cmp.2.1 (show 2*t+1=v.1 by omega)).1
      omega
    subst v
    refine ⟨x,y,d,eq,high,?_⟩
    intro v mv
    have cmp := first v mv
    have le : v.1 ≤ 2*t+1 := cmp.1
    have ne : v.1 ≠ 2*t+1 := by
      intro e
      have : (2*t+1)%2=0 := (cmp.2.1 e).1
      omega
    omega


-- Remove the unique largest odd part, restoring the mark on 2t+2 if present.
structure Back (t d : ℕ) (a b : Shape) : Prop where
  perm : (parts a).Perm ((2*t+1) :: parts b)
  ord : b.Pairwise before
  odd : (2*t+1,d) ∈ a
  mem : ∀ v n, (v,n) ∈ b ↔
    (v=2*t+2 ∧ n=1 ∧ 2*t+2 ∈ parts a) ∨ ((v,n) ∈ a ∧ v≠2*t+1 ∧ v≠2*t+2)
  rows : ∃ X Y Z : List ℕ, row a 2=X++Z ∧ row b 2=X++Y ∧
    (∀ z ∈ X, 2*t+4 ≤ z) ∧ (∀ z ∈ Y, z ≤ 2*t) ∧ (∀ z ∈ Z, z ≤ 2*t+2)

theorem makeBack (par : parameters k r) (h : EqualC k r p t a) (w : Window p t a) :
    ∃ d b, Back t d a b := by
  obtain ⟨x,y,d,eq,hx,hy⟩ := openWindow h w
  let b := x ++ ((if 2*t+2 ∈ parts a then [(2*t+2,1)] else []) ++ y)
  let z := (if 2*t+2 ∈ parts a then [(2*t+2,2)] else []) ++ ((2*t+1,d)::y)
  have form : a=x++z := eq
  have odd : (2*t+1,d) ∈ a := by rw [eq];simp
  have xin (v) (m : v ∈ x) : v ∈ a := by rw [eq];simp [m]
  have yin (v) (m : v ∈ y) : v ∈ a := by rw [eq];simp [m]
  have ox := h.valid.ordered
  rw [eq] at ox
  obtain ⟨ox,ot,_⟩ := List.pairwise_append.mp ox
  have oy := (List.pairwise_cons.mp (List.pairwise_append.mp ot).2.1).2
  refine ⟨d,b,?_,?_,odd,?_,?_⟩
  · rw [eq]
    by_cases e : 2*t+2 ∈ parts a
    · simp only [b,e,ite_true]; simp [parts]
      exact (List.Perm.append_left _ (List.Perm.swap _ _ _)).trans List.perm_middle
    simp only [b,e,ite_false]; simp [parts]
  · apply List.pairwise_append.mpr
    refine ⟨ox,?_,?_⟩
    · by_cases e : 2*t+2 ∈ parts a
      · simp only [e,ite_true,List.cons_append,List.nil_append]
        refine List.pairwise_cons.mpr ⟨?_,oy⟩
        obtain ⟨n,m⟩ := inParts.mp e
        have := w.only n m
        have := prove_claim_7 k r par a h.valid t d n odd m
        have : 0 < d := (h.valid.bounds _ odd).2.1
        have ed : d=1 := by omega
        subst d
        rintro ⟨v,i⟩ mv
        have le : v ≤ 2*t := hy _ mv
        dsimp [before]
        refine ⟨by omega,by omega,?_⟩
        intro ei
        subst i
        have := separated h.valid odd (yin _ mv) (by omega)
        omega
      simpa [e] using oy
    intro g mg v mv
    have ge := hx g mg
    rcases List.mem_append.mp mv with mv|mv
    · by_cases e : 2*t+2 ∈ parts a
      · simp [e] at mv
        subst v
        have ne : g.1 ≠ 2*t+4 := by
          intro eg
          apply w.gap e
          rw [←eg]
          exact List.mem_map_of_mem (xin g mg)
        dsimp [before]
        omega
      simp [e] at mv
    have := hy v mv
    unfold before
    omega
  · intro v n
    have above (f : (v,n) ∈ x) : 2*t+4 ≤ v := hx _ f
    have below (f : (v,n) ∈ y) : v ≤ 2*t := hy _ f
    have old : (v,n) ∈ a ∧ v≠2*t+1 ∧ v≠2*t+2 ↔ (v,n) ∈ x ∨ (v,n) ∈ y := by
      constructor
      · rintro ⟨hv,ne,ne'⟩
        rw [eq] at hv
        by_cases e : 2*t+2 ∈ parts a <;> simpa [e,ne,ne'] using hv
      rintro (hv|hv)
      · exact ⟨xin _ hv,by have := above hv; omega⟩
      exact ⟨yin _ hv,by have := below hv; omega⟩
    rw [old]
    by_cases e : 2*t+2 ∈ parts a <;> simp [b,e,or_left_comm]
  refine ⟨row x 2,row y 2,row z 2,?_,?_,fun v m => hx (v,2) (inRow.mp m),
    fun v m => hy (v,2) (inRow.mp m),?_⟩
  · rw [form];simp [row]
  · by_cases e : 2*t+2 ∈ parts a <;> simp [b,e,row]
  intro v m
  have m' := inRow.mp m
  rcases List.mem_append.mp m' with mo|mo
  · by_cases e : 2*t+2 ∈ parts a
    · simp [e] at mo
      omega
    simp [e] at mo
  rcases List.mem_cons.mp mo with eqv|mem
  · have : v=2*t+1 := congrArg Prod.fst eqv
    omega
  have : v ≤ 2*t := hy _ mem
  omega


theorem Back.keep (e : Back t d a b) (m : (v,n) ∈ a) (f : v≠2*t+1) (g : v≠2*t+2) :
    (v,n) ∈ b := (e.mem _ _).mpr (Or.inr ⟨m,f,g⟩)

theorem Back.valid (par : parameters k r) (h : EqualC k r p t a) (w : Window p t a)
    (e : Back t d a b) : C k r b := by
  refine ⟨e.ord,?_,?_⟩
  · rintro ⟨v,n⟩ m
    rcases (e.mem _ _).mp m with ⟨rfl,rfl,_⟩|⟨m,_⟩
    · obtain ⟨_,_⟩ := par
      dsimp
      omega
    exact h.valid.bounds _ m
  rintro ⟨v,n⟩ m i pi li
  change i < n at li
  rcases (e.mem _ _).mp m with ⟨rfl,rfl,_⟩|⟨m,no,ne⟩
  · omega
  obtain ⟨u,mu,l,g⟩ := h.valid.least _ m i pi li
  change u ≤ v at l
  change v < u+2+(1-v%2) at g
  have ev (ge : 2*t+2 ≤ v) : v%2=0 := by
    by_contra ng
    have : v < 2*t+2 := h.largest.2 _ m (by dsimp;omega)
    omega
  refine ⟨u,e.keep mu ?_ ?_,l,g⟩
  · intro eu
    have := ev (by omega)
    omega
  intro eu
  subst u
  have := ev l
  have eq : v=2*t+4 := by omega
  exact w.gap (inParts.mpr ⟨i,mu⟩) (inParts.mpr ⟨n,eq ▸ m⟩)

theorem Back.below (h : EqualC k r p t a) (e : Back t d a b) : belowOdd b (2*t+1) := by
  rintro ⟨v,n⟩ m odd
  change v%2=1 at odd
  change v < 2*t+1
  rcases (e.mem _ _).mp m with ⟨rfl,_⟩|⟨m,ne,_⟩
  · omega
  have : v < 2*t+2 := h.largest.2 _ m odd
  omega

theorem Back.lower (h : EqualC k r p t a) (w : Window p t a) (e : Back t d a b)
    (f : at₂ b (p+1) (2*t)) : low b (p+1) := by
  have m : (2*t,2) ∈ a := by
    rcases (e.mem _ _).mp (atMem f) with ⟨bad,_⟩|⟨m,_⟩
    · omega
    exact m
  have no : (2*t,1) ∉ b := by
    intro seen
    have one : (2*t,1) ∈ a := by
      rcases (e.mem _ _).mp seen with ⟨bad,_⟩|⟨m,_⟩
      · omega
      exact m
    have pos : 0 < d := (h.valid.bounds _ e.odd).2.1
    have := h.mark d e.odd
    have l : d=1 ∨ d=2 := by omega
    rcases l with rfl|rfl
    · have := separated h.valid e.odd one (by omega)
      omega
    have := separated h.valid e.odd m (by omega)
    omega
  have up : (2*t+2,1) ∉ b := by
    intro seen
    rcases (e.mem _ _).mp seen with ⟨_,_,f⟩|⟨_,_,bad⟩
    · obtain ⟨n,mn⟩ := inParts.mp f
      have := w.only n mn
      subst n
      exact noClose h.valid m (by omega) mn
    contradiction
  have lo : belowOdd b (2*t) := by
    intro v mv odd
    have := e.below h v mv odd
    omega
  simp only [low,tag,start,f.2.2,lo,no,up,not_true_eq_false,ite_false,false_and]
  split <;> norm_num

structure Prefix (p t : ℕ) (a b : Shape) : Prop where
  front : ∀ i, 0 < i → i ≤ p → val₂ b i = val₂ a i
  size : height b (2*t+2) = p

structure Ready (p t : ℕ) (a : Shape) : Prop where
  left : aboveAt a p (2*t+4)

theorem frontGet {X Y : List ℕ} (eq : row a 2=X++Y) (z : 0 < i) (le : i ≤ X.length) :
    val₂ a i = X[i-1]'(by omega) := by
  rw [val₂,eq,List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
  rfl

theorem Back.small (par : parameters k r) (h : EqualC k r p t a) (w : Window p t a)
    (e : Back t d a b) : Small k r p t b ∧ Ready p t b ∧ Prefix p t a b := by
  obtain ⟨X,Y,Z,ra,rb,hx,hy,hz⟩ := e.rows
  have l : X.length = p := by
    have ll : p ≤ X.length := by
      by_contra! bad
      have big : 2*t+4 ≤ val₂ a p := w.left.resolve_left (by omega)
      have low : val₂ a p ∈ Z := by
        rw [valGet (by omega) h.limit]
        simp only [ra,List.getElem_append_right (show X.length ≤ p-1 by omega)]
        exact List.getElem_mem _
      have := hz _ low
      omega
    by_contra ne
    have big := hx _ (show val₂ a (p+1) ∈ X by
      rw [frontGet ra (by omega) (by omega)]
      exact List.getElem_mem _)
    have := h.right
    omega
  have size : height b (2*t+2) = p := by
    have h₁ : X.filter (2*t+2 < ·) = X := List.filter_eq_self.mpr (by
      intro v m
      simpa using (show 2*t+2 < v by have := hx _ m; omega))
    have h₂ : Y.filter (2*t+2 < ·) = [] := List.filter_eq_nil_iff.mpr (by
      intro v m
      have := hy v m
      simp; omega)
    simp [height,rb,h₁,h₂,l]
  have eq (i) (z : 0 < i) (le : i ≤ p) : val₂ b i = val₂ a i := by
    rw [frontGet ra z (by omega),frontGet rb z (by omega)]
  have big (z : 0 < p) : 2*t+4 ≤ val₂ b p := by
    rw [eq _ z le_rfl]
    exact w.left.resolve_left (by omega)
  refine ⟨⟨e.valid par h w,e.below h,by rw [n₂,rb,List.length_append,l];omega,?_,?_,?_,
    e.lower h w⟩,⟨Or.imp_right big (Nat.eq_zero_or_pos p)⟩,eq,size⟩
  · exact Or.imp_right (fun z => le_trans (by omega) (big z)) (Nat.eq_zero_or_pos p)
  · rw [val₂,rb,List.getElem?_append_right (by omega)]
    rw [Nat.add_sub_cancel,←l,Nat.sub_self]
    cases Y with
    | nil => simp
    | cons y Y =>
      have := hy y (by simp)
      simpa using (show y < 2*t+1 by omega)
  intro f
  have := big f.1
  have := f.2.2
  omega


theorem Ready.big (h : Small k r p t a) (rdy : Ready p t a)
    (z : 0 < i) (l : i ≤ p) : 2*t+4 ≤ val₂ a i := by
  have := spanGap h.valid z l h.limit
  have := rdy.left.resolve_left (show p≠0 by omega)
  omega


theorem chainTag (h : Small k r p t a) (rdy : Ready p t a)
    (top : high a p) (ci : chain a p i) : tag a i = tag a p := by
  have pos := ci.1
  have le := ci.2.1
  have bound := rdy.big h (by omega) (le_refl p)
  have lo (v) (ge : 2*t+1 ≤ v) : belowOdd a v := fun z hz o => (h.odd z hz o).trans_le ge
  have aux (m n : ℕ) (eq : p=n+m) (cn : chain a p n) : tag a n=tag a p := by
    induction m generalizing n with
    | zero => rw [show n=p by omega]
    | succ m ih =>
      obtain ⟨nxt,v⟩ := chainNext h.valid cn (lo _ (by omega)) (by omega)
      have w := ih (n+1) (by omega) nxt
      obtain ⟨z,l,lim,r⟩ := nxt
      have f : at₂ a (n+1) (val₂ a (n+1)) := ⟨z,l.trans lim,rfl⟩
      have g : at₂ a n (val₂ a (n+1)+4) := ⟨cn.1,by omega,v⟩
      have ev : val₂ a (n+1)%2=0 := by
        by_contra bad
        have : val₂ a (n+1)<2*t+1 := h.odd _ (atMem f) (by dsimp;omega)
        omega
      rcases top with two|three
      · rw [two] at w ⊢
        have wt : (val₂ a (n+1)+2,1) ∈ a ∧ (start a n).2 ≠ val₂ a (n+1)+2 := by
          simp only [tag,start,lo (val₂ a (n+1)) (by omega),not_true_eq_false,ite_false] at w
          split_ifs at w with _ eq <;> norm_num at w
          exact eq
        have absent : (val₂ a (n+1)+4,1) ∉ a := by
          intro zz
          have := separated h.valid zz wt.1 (by omega)
          omega
        have no : (val₂ a (n+1)+4-1,1) ∉ a := by
          intro zz
          have : val₂ a (n+1)+4-1 < 2*t+1 := h.odd _ zz (by dsimp;omega)
          omega
        cases n with
        | zero => exact (Nat.lt_irrefl _ g.1).elim
        | succ n =>
          have nm := wt.2
          simp only [tag,start,g.2.2,lo (val₂ a (n+1+1)+4) (by omega),not_true_eq_false,ite_false,absent,no] at nm ⊢
          split_ifs at nm ⊢ <;> norm_num at nm
          omega
      rw [three] at w ⊢
      have x1 := (selfTag f (lo _ (by omega))).mp w
      have absent : (val₂ a (n+1)+2,1) ∉ a := by
        intro zz
        have := separated h.valid zz x1 (by omega)
        omega
      apply (selfTag g (lo _ (by omega))).mpr
      exact blockFour h.valid (lo _ (by omega)) ev absent (atMem g) (by decide) (by decide)
  exact aux (p-i) i (by omega) ci


def Good (a : Shape) (i : ℕ) : Prop :=
  tag a i = 3 ∧ occurs a i ∨ tag a i = 2 ∧ 2 ≤ (parts a).count (val₂ a i + 2)

theorem intervalStep {P : ℕ → Prop} (h : intervalAll i j P) (last : P (j+1)) :
    intervalAll i (j+1) P := by
  intro q z le
  rcases le.eq_or_lt with eq|lt
  · rwa [eq]
  exact h q z (by omega)

theorem extendBlock (f : blockKind false a i j d) (c : chainAt a i (j+1))
    (same : tag a j=tag a (j+1)) (g : Good a (j+1)) :
    ∃ v, blockKind false a i (j+1) v := by
  have le := f.1.2.1
  have ran : 1 ≤ d ∧ d ≤ 5 := by
    have w := f.2
    simp only [Bool.false_eq_true,ite_false] at w
    split at w <;> first | contradiction | omega
  obtain ⟨l,r⟩ := ran
  interval_cases d
  · have old : intervalAll i j (fun h => tag a h=3 ∧ occurs a h) := f.2
    have := (old j le le_rfl).1
    exact ⟨1,c,intervalStep old (g.resolve_right (fun x => by have := x.1; omega))⟩
  · have old : intervalAll i j (fun h => tag a h=3) ∧ ¬occurs a i ∧
        (val₂ a j-4,1) ∉ a := f.2
    have all := intervalStep old.1 (same.symm.trans (old.1 j le le_rfl))
    by_cases m : (val₂ a (j+1)-4,1) ∈ a
    · exact ⟨3,c,all,old.2.1,m⟩
    exact ⟨2,c,all,old.2.1,m⟩
  · have old : intervalAll i j (fun h => tag a h=3) ∧ ¬occurs a i ∧
        (val₂ a j-4,1) ∈ a := f.2
    have all := intervalStep old.1 (same.symm.trans (old.1 j le le_rfl))
    by_cases m : (val₂ a (j+1)-4,1) ∈ a
    · exact ⟨3,c,all,old.2.1,m⟩
    exact ⟨2,c,all,old.2.1,m⟩
  · have old : intervalAll i j (fun h => tag a h=2 ∧ 2 ≤ (parts a).count (val₂ a h + 2)) := f.2
    have := (old j le le_rfl).1
    exact ⟨4,c,intervalStep old (g.resolve_left (fun x => by have := x.1; omega))⟩
  have old : intervalAll i j (fun h => tag a h=1 ∨ tag a h=2) ∧
      (parts a).count (val₂ a i+2) ≤ 1 := f.2
  exact ⟨5,c,intervalStep old.1 (by rw [←same];exact old.1 j le le_rfl),old.2⟩

theorem blockProp {B : Blocks} (lay : layout false a l B)
    (z : 0 < p) (le : p ≤ l) (e : (B p).2.2=d) :
    (d=1 → tag a p=3 ∧ occurs a p) ∧ (d=2 → tag a p=3) ∧
    (d=4 → tag a p=2 ∧ 2 ≤ (parts a).count (val₂ a p+2)) := by
  obtain ⟨i,j,v,eq,lo,hi,_,f,_⟩ := lay p z le
  rw [eq] at e
  change v=d at e
  subst v
  refine ⟨?_,?_,?_⟩ <;> intro hd <;> subst d
  · have all : intervalAll i j (fun h => tag a h=3 ∧ occurs a h) := f.2
    exact all p lo hi
  · have all : intervalAll i j (fun h => tag a h=3) := f.2.1
    exact all p lo hi
  have all : intervalAll i j (fun h => tag a h=2 ∧ 2 ≤ (parts a).count (val₂ a h+2)) := f.2
  exact all p lo hi

-- A cut inside this four-step chain would contradict greedy maximality.
theorem blockChain (h : Small k r p t a) (rdy : Ready p t a)
    (kind : kindAt false a l p d) (pick : d=1 ∨ d=4) (ci : chain a p i) :
    (d=1 → tag a i=3 ∧ occurs a i) ∧
    (d=4 → tag a i=2 ∧ 2 ≤ (parts a).count (val₂ a i+2)) := by
  obtain ⟨z,lim,B,lay,eq⟩ := kind
  have top := blockProp lay z lim eq
  have hi : high a p := pick.elim (fun e => Or.inr (top.1 e).1) (fun e => Or.inl (top.2.2 e).1)
  have bound := rdy.big h z le_rfl
  have lo : belowOdd a (val₂ a p) := fun w m o => (h.odd w m o).trans_le (by omega)
  have aux (m n : ℕ) (e : p=n+m) (cn : chain a p n) : (B n).2.2=d := by
    induction m generalizing n with
    | zero => rwa [show n=p by omega]
    | succ m ih =>
      obtain ⟨nxt,v⟩ := chainNext h.valid cn lo (by omega)
      have ne := ih (n+1) (by omega) nxt
      have atn := blockProp lay (show 0 < n+1 by omega) (by omega) ne
      have good : Good a (n+1) := pick.elim (fun e => Or.inl (atn.1 e)) (fun e => Or.inr (atn.2.2 e))
      have same := (chainTag h rdy hi cn).trans (chainTag h rdy hi nxt).symm
      obtain ⟨u,j,w,defn,le,bj,_,f,all,best⟩ := lay n cn.1 (by omega)
      rcases bj.eq_or_lt with eqj|lt
      · subst j
        have extend : chainAt a u (n+1) := by
          obtain ⟨pos,_,_,rel⟩ := f.1
          exact ⟨pos,by omega,nxt.2.1.trans h.limit,by omega⟩
        obtain ⟨j',f'⟩ := extendBlock f extend same good
        have bound : n+1 ≤ n := best (n+1) j' (by omega) f'
        omega
      rw [defn]
      rwa [all (n+1) (by omega) lt] at ne
  have here := blockProp lay ci.1 (ci.2.1.trans lim) (aux (p-i) i (by have := ci.2.1;omega) ci)
  exact ⟨here.1,here.2.2⟩



theorem Back.same (e : Back t d a b) (l : 2*t+2 < v) : (v,n) ∈ b ↔ (v,n) ∈ a := by
  rw [e.mem]
  simp [show v≠2*t+1 by omega,show v≠2*t+2 by omega]

theorem Back.fixStart (h : Small k r p t b) (rdy : Ready p t b) (e : Back t d a b)
    (w : EqualC k r p t a) (q : Prefix p t a b) (le : i ≤ p) : start b i = start a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have g := rdy.big h (by omega) le
    rw [q.front _ (by omega) le] at g
    have top : belowOdd a (val₂ a (i+1)) := fun z hz o => (w.largest.2 z hz o).trans_le (by omega)
    have newTop : belowOdd b (val₂ a (i+1)) :=
      fun z hz o => (h.odd z hz o).trans_le (by omega)
    rw [start,start,q.front _ (by omega) le,ih (by omega)]
    simp only [newTop,top,e.same (n:=1) (v:=val₂ a (i+1)) (by omega),
      e.same (n:=1) (v:=val₂ a (i+1)+2) (by omega),
      e.same (n:=1) (v:=val₂ a (i+1)-1) (by omega)]

theorem Prefix.chainOld (h : EqualC k r p t a) (q : Prefix p t a b)
    (ci : chain b p i) : chain a p i := by
  obtain ⟨z,l,_,e⟩ := ci
  rw [q.front _ z l,q.front _ (by omega) le_rfl] at e
  exact ⟨z,l,h.limit,e⟩

theorem Prefix.chainNew (h : Small k r p t b) (q : Prefix p t a b)
    (ci : chain a p i) : chain b p i := by
  obtain ⟨z,l,_,e⟩ := ci
  exact ⟨z,l,h.limit,by rwa [q.front _ z l,q.front _ (by omega) le_rfl]⟩

theorem Back.count (e : Back t d a b) (q : Prefix p t a b) (h : Small k r p t b)
    (rdy : Ready p t b) (ci : chain b p i) :
    (parts b).count (val₂ b i + 2) = (parts a).count (val₂ a i + 2) := by
  obtain ⟨z,l,_⟩ := ci
  have ge := rdy.big h z l
  rw [q.front _ z l] at ge ⊢
  rw [e.perm.count_eq]
  simp only [List.count_cons,beq_iff_eq,show 2*t+1 ≠ val₂ a i + 2 by omega,ite_false,Nat.add_zero]



-- A new block may start with a singleton unless the previous block must extend.
theorem blockOne (h : Small k r p t a) (w : Ready p t a) (pos : 0 < i) (le : i ≤ p)
    (fresh : 0 < i-1 → tag a (i-1)=1 → val₂ a (i-1)=val₂ a i+4 → tag a i=1 → False) :
    ∃ d, blockKind false a i i d := by
  have ci : chainAt a i i := ⟨pos,le_rfl,le.trans h.limit,by simp⟩
  have ge := w.big h pos le
  have ev : val₂ a i % 2=0 := by
    by_contra bad
    have : val₂ a i < 2*t+1 := h.odd _ (valMem pos (le.trans h.limit)) (by dsimp;omega)
    omega
  have lo : belowOdd a (val₂ a i) := fun z m e => (h.odd z m e).trans_le (by omega)
  have no : (val₂ a i-1,1) ∉ a := by
    intro m
    have : val₂ a i-1 < 2*t+1 := h.odd _ m (by dsimp;omega)
    omega
  have all {P : ℕ → Prop} (q : P i) : intervalAll i i P := by
    intro j l u
    rwa [le_antisymm u l]
  have g : tag a i = 3 ∨ tag a i = 2 ∨
      tag a i=1 := by
    cases i with
    | zero => omega
    | succ i =>
      simp only [tag,start,lo,no,not_true_eq_false,ite_false]
      split_ifs <;> norm_num
  rcases g with z|z|z
  · by_cases m : occurs a i
    · exact ⟨1,ci,all ⟨z,m⟩⟩
    by_cases y : (val₂ a i-4,1) ∈ a
    · exact ⟨3,ci,all z,m,y⟩
    exact ⟨2,ci,all z,m,y⟩
  · by_cases big : 2 ≤ (parts a).count (val₂ a i+2)
    · exact ⟨4,ci,all ⟨z,big⟩⟩
    exact ⟨5,ci,all (Or.inr z),by omega⟩


  have gap : val₂ a i+2 ∉ parts a := by
    intro seen
    obtain ⟨d,m⟩ := inParts.mp seen
    have pos' : 0 < d := (h.valid.bounds _ m).2.1
    have up := forcedMark h.valid (u:=val₂ a i)
      (fun y my o => (h.odd y my o).trans_le (by omega)) ev m (d:=1) (by decide) pos' (by
        intro u
        have := (selfTag (show at₂ a i (val₂ a i) from ⟨pos,le.trans h.limit,rfl⟩) lo).mpr u
        omega)
    have prev : (start a (i-1)).2 = val₂ a i+2 := by
      by_contra free
      have succ : i-1+1=i := by omega
      have g : high a (i-1+1) := upTag (by rwa [succ]) (by rwa [succ]) (by rwa [succ])
      rw [succ] at g
      exact disjointTags (Or.inr z) g
    have pi : 0 < i-1 := by
      by_contra bad
      rw [show i-1=0 by omega,start] at prev
      dsimp at prev
      omega
    have dist := strideFour h.valid pi (show i-1 < i by omega) (le.trans h.limit) lo
    have bound := matchRange (a:=a) pi (fun y my o => (h.odd y my o).trans_le (by omega))
    exact fresh pi (bound.2 (by omega)) (by omega) z
  exact ⟨5,ci,all (Or.inl z),by simp [List.count_eq_zero_of_not_mem gap]⟩


-- An index matched two steps below itself can be forced to continue the previous block.
theorem layoutDown (h : Small k r p t a) (w : Ready p t a) : ∃ B, layout false a p B := by
  let fresh := fun x : ℕ =>
    0 < x → tag a x=1 → val₂ a x=val₂ a (x+1)+4 → tag a (x+1)=1 → False
  have aux (n x) (b : p ≤ x+n) (ok : fresh x) :
      ∃ B : Blocks, ∀ m, x < m → m ≤ p →
        ∃ i j d, B m=(i,j,d) ∧ x < i ∧ i ≤ m ∧ m ≤ j ∧ j ≤ p ∧ blockKind false a i j d ∧
          (intervalAll i j fun r => B r = (i,j,d)) ∧
          ∀ u v, u ≤ p → blockKind false a i u v → u ≤ j := by
    induction n generalizing x with
    | zero => exact ⟨fun _ => (0,0,0),fun m z l => by omega⟩
    | succ n ih =>
      by_cases endp : p ≤ x
      · exact ⟨fun _ => (0,0,0),fun m z l => by omega⟩
      let P := fun j => ∃ d, blockKind false a (x+1) j d
      let j := Nat.findGreatest P p
      have first : P (x+1) := blockOne h w (by omega) (by omega) (by simpa [fresh] using ok)
      have hj : x+1 ≤ j := Nat.le_findGreatest (by omega) first
      have jp : j ≤ p := Nat.findGreatest_le _
      obtain ⟨d,blk⟩ := show P j from Nat.findGreatest_spec (by omega) first
      have best (u v) (up : u ≤ p) (f : blockKind false a (x+1) u v) : u ≤ j :=
        Nat.le_findGreatest up (show P u from ⟨v,f⟩)
      by_cases last : j=p
      · exact ⟨fun _ => (x+1,j,d),fun m z l =>
          ⟨x+1,j,d,rfl,by omega,z,by omega,jp,blk,fun _ _ _ => rfl,best⟩⟩
      have next : fresh j := by
        intro pos one val two
        have dc : d=5 := by
          have info := blk.2
          simp only [Bool.false_eq_true,ite_false] at info
          split at info
          · have := (info j hj le_rfl).1
            omega
          · have := info.1 j hj le_rfl
            omega
          · have := info.1 j hj le_rfl
            omega
          · have := (info j hj le_rfl).1
            omega
          · rfl
          contradiction
        subst d
        have old : intervalAll (x+1) j (fun h => tag a h=1 ∨ tag a h=2) ∧
            (parts a).count (val₂ a (x+1)+2) ≤ 1 := blk.2
        have ch : chainAt a (x+1) (j+1) := by
          have rel := blk.1.2.2.2
          have := h.limit
          exact ⟨by omega,by omega,by omega,by omega⟩
        have absurd := best (j+1) 5 (by omega)
          ⟨ch,intervalStep old.1 (Or.inl two),old.2⟩
        omega
      obtain ⟨B,hb⟩ := ih j (by omega) next
      refine ⟨fun m => if m ≤ j then (x+1,j,d) else B m,?_⟩
      intro m z l
      by_cases up : m ≤ j
      · exact ⟨x+1,j,d,ite_eq_left up,by omega,z,up,jp,blk,fun _ _ le => ite_eq_left le,best⟩
      obtain ⟨u,v,g,eq,ju,um,mv,vp,f,all,maxi⟩ := hb m (by omega) l
      refine ⟨u,v,g,(ite_eq_right up).trans eq,by omega,um,mv,vp,f,?_,maxi⟩
      intro i lo hi
      exact (ite_eq_right (show ¬i ≤ j by omega)).trans (all i lo hi)
  obtain ⟨B,hb⟩ := aux p 0 (by omega) (fun hz => by omega)
  refine ⟨B,?_⟩
  intro m z l
  obtain ⟨i,j,d,eq,_,im,mj,jp,f,all,best⟩ := hb m z l
  exact ⟨i,j,d,eq,im,mj,jp,f,all,best⟩


def K (p t : ℕ) (a : Shape) := kindAt false a (cutI p t a) p

theorem cutTop (q : Prefix p t a b) (early : ∃ j, j ≤ 5 ∧ smallCase p t b j) :
    cutI p t b = p := by
  obtain ⟨j,l,m⟩ := early
  have le : sInf {j | smallCase p t b j} ≤ 5 :=
    (Nat.sInf_le (s:={j | smallCase p t b j}) (m:=j) m).trans l
  rw [cutI,I,insIdx,ite_eq_left le]
  exact q.size

theorem cutSix (q : Prefix p t a b) (f : at₂ b p (2*t+6))
    (seen : 2*t+2 ∈ parts b → tag b p=3) : cutI p t b = p := by
  apply cutTop q
  by_cases first : high b p ∧ ¬many b (2*t+6)
  · exact ⟨1,by decide,Or.inr f.2.2.ge,fun _ => first⟩
  have large (hi : high b p) : many b (2*t+6) := by
    by_contra no
    exact first ⟨hi,no⟩
  by_cases m : 2*t+2 ∈ parts b
  · exact ⟨3,by decide,f,seen m,m,large (Or.inr (seen m))⟩
  exact ⟨2,by decide,f,m,large⟩

-- Read the type of the last block in the greedy layout.
theorem classify (h : Small k r p t a) (w : Ready p t a) (pos : 0 < p) (cut : cutI p t a=p) :
    (K p t a 1 ∧ tag a p=3) ∨
    (K p t a 2 ∧ tag a p=3 ∧ ∃ i, chain a p i ∧ ¬occurs a i) ∨
    (K p t a 3 ∧ tag a p=3 ∧ (val₂ a p-4,1) ∈ a ∧ ∃ i, chain a p i ∧ ¬occurs a i) ∨
    (K p t a 4 ∧ tag a p=2) ∨
    (K p t a 5 ∧ (tag a p=1 ∨ tag a p=2) ∧
      ∃ i, chain a p i ∧ (parts a).count (val₂ a i+2) ≤ 1) := by
  obtain ⟨B,lay⟩ := layoutDown h w
  obtain ⟨i,j,d,eq,l,u,m,f,_⟩ := lay p pos le_rfl
  have ej := le_antisymm m u
  subst j
  have known : K p t a d := by
    unfold K
    rw [cut]
    exact ⟨pos,le_rfl,B,lay,by rw [eq]⟩
  have info := f.2
  simp only [Bool.false_eq_true,ite_false] at info
  split at info
  · exact Or.inl ⟨known,(info p l le_rfl).1⟩
  · exact Or.inr (Or.inl ⟨known,info.1 p l le_rfl,i,f.1,info.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨known,info.1 p l le_rfl,info.2.2,i,f.1,info.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨known,(info p l le_rfl).1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨known,info.1 p l le_rfl,i,f.1,info.2⟩)))
  contradiction

theorem specialA (h : Small k r p t a) (w : Ready p t a) (pos : 0 < p)
    (cut : cutI p t a=p) (tag3 : tag a p=3) (all : ∀ i, chain a p i → occurs a i) :
    K p t a 1 := by
  rcases classify h w pos cut with c|⟨_,_,i,f,n⟩|⟨_,_,_,i,f,n⟩|⟨_,g⟩|⟨_,g,_⟩
  · exact c.1
  · exact (n (all i f)).elim
  · exact (n (all i f)).elim
  · omega
  omega

theorem specialTwo (h : Small k r p t a) (w : Ready p t a) (f : at₂ a p (2*t+6))
    (cut : cutI p t a=p) (no : 2*t+2 ∉ parts a) (hi : high a p)
    (all : tag a p=2 → ∀ i, chain a p i → 2 ≤ (parts a).count (val₂ a i+2)) :
    K p t a 1 ∨ K p t a 2 ∨ K p t a 4 := by
  rcases classify h w f.1 cut with c|c|⟨_,_,mem,_⟩|c|⟨_,g,i,ci,u⟩
  · exact Or.inl c.1
  · exact Or.inr (Or.inl c.1)
  · rw [f.2.2,show 2*t+6-4=2*t+2 by omega] at mem
    exact (no (inParts.mpr ⟨1,mem⟩)).elim
  · exact Or.inr (Or.inr c.1)
  unfold high at hi
  have := all (by omega) i ci
  omega

theorem specialFour (h : Small k r p t a) (w : Ready p t a) (f : at₂ a p (2*t+6))
    (cut : cutI p t a=p) (low : tag a p=1 ∨ tag a p=2)
    (some : tag a p=2 → ∃ i, chain a p i ∧ (parts a).count (val₂ a i+2)=1) :
    K p t a 5 := by
  rcases classify h w f.1 cut with ⟨_,g⟩|⟨_,g,_⟩|⟨_,g,_⟩|⟨knd,g⟩|c
  · omega
  · omega
  · omega
  · obtain ⟨i,ci,one⟩ := some g
    have := ((blockChain h w knd (Or.inr rfl) ci).2 rfl).2
    omega
  exact c.1


theorem backClass (par : parameters k r) (h : EqualC k r p t a) (e : Back t d a b)
    (s : Small k r p t b) (w : Ready p t b) (q : Prefix p t a b)
    (lo : 1 ≤ j) (hi : j ≤ 5) (old : equalCase p t a j) : midCase p t b j := by
  have same : tag b p = tag a p := congrArg Prod.fst (e.fixStart s w h q (le_refl p))
  have go {u} (f : at₂ a p u) : at₂ b p u :=
    ⟨f.1,s.limit,(q.front p f.1 le_rfl).trans f.2.2⟩
  have carry (all : ∀ i, chain a p i → occurs a i) (i) (ci : chain b p i) : occurs b i := by
    apply List.count_pos_iff.mp
    rw [e.count q s w ci]
    exact List.count_pos_iff.mpr (all i (q.chainOld h ci))
  have absent (f : at₂ a p (2*t+6)) (lt : val₂ a (p+1) < 2*t+2) : 2*t+2 ∉ parts b := by
    intro m
    obtain ⟨v,mv⟩ := inParts.mp m
    rcases (e.mem _ _).mp mv with ⟨_,_,seen⟩|⟨_,_,bad⟩
    · have := (edgeAtSix par h (Or.inr f.2.2.ge) seen).2.2
      omega
    contradiction
  interval_cases j
  · change aboveAt a p (2*t+8) at old
    rcases Nat.eq_zero_or_pos p with zp|zp
    · exact Or.inl zp
    exact Or.inr ((old.resolve_left (by omega)).trans_eq (q.front p zp le_rfl).symm)
  · have f := go old.1
    have no := absent old.1 old.2.2.1
    have cut := cutSix q f (fun m => (no m).elim)
    refine ⟨f,specialTwo s w f cut no ?_ ?_,no⟩
    · rw [high,same]
      exact old.2.1
    intro two i ci
    rw [e.count q s w ci]
    exact old.2.2.2 (same.symm.trans two) i (q.chainOld h ci)
  · have f := go old.1
    have tg := same.trans old.2.1
    have cut := cutSix q f (fun _ => tg)
    have m := inParts.mpr ⟨2,atMem old.2.2.1⟩
    exact ⟨f,specialA s w f.1 cut tg (carry old.2.2.2),inParts.mpr
      ⟨1,(e.mem _ _).mpr (Or.inl ⟨rfl,rfl,m⟩)⟩⟩
  · have f := go old.1
    have no := absent old.1 old.2.2.1
    have cut := cutSix q f (fun m => (no m).elim)
    refine ⟨f,specialFour s w f cut ?_ ?_,no⟩
    · rw [same]
      exact old.2.1
    intro two
    obtain ⟨i,ci,one⟩ := old.2.2.2 (same.symm.trans two)
    have cb := q.chainNew s ci
    exact ⟨i,cb,(e.count q s w cb).trans one⟩
  have f := go old.1
  have tg := same.trans old.2.1
  have cut : cutI p t b=p := by
    apply cutTop q
    by_cases m : many b (2*t+4)
    · exact ⟨5,by decide,f,tg,m⟩
    exact ⟨4,by decide,f,tg,m⟩
  exact ⟨f,specialA s w f.1 cut tg (carry old.2.2)⟩

theorem prove_claim_30 : Audit.A8199.claim_30 := by
  intro k r par p t j lo hi a h old
  have win := window par h lo hi old
  obtain ⟨d,b,e⟩ := makeBack par h win
  obtain ⟨s,w,q⟩ := e.small par h win
  refine ⟨b,?_,s,backClass par h e s w q lo hi old,?_,?_⟩
  · simp only [separateOdd,sepTargets,hi,ite_true,List.map_nil]
    exact ⟨parts b,e.perm,List.Perm.refl _⟩
  · rw [weight,weight,e.perm.sum_eq,List.sum_cons]
    omega
  have len := e.perm.length_eq
  simpa [parts] using len.symm

end Sub.S10408

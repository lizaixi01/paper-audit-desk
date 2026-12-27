import Mathlib
import Audit.A8199

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10404

open Audit.A8199
open scoped Classical

variable {k r p t i j u d v n l : ℕ} {a b : Shape}

-- If 2t+2 occurs, the only changed old mark will be its 1.
structure Ready (p t : ℕ) (a : Shape) : Prop where
  left : aboveAt a p (2*t+4)
  only : ∀ v, (2*t+2,v) ∈ a → v=1
  gap : 2*t+2 ∈ parts a → 2*t+4 ∉ parts a
  clear : 2*t+2 ∈ parts a → (2*t,1) ∉ a ∧ (2*t,2) ∉ a

theorem prep (par : parameters k r) (h : Small k r p t a) (lo : 1 ≤ j) (hi : j ≤ 5)
    (s : midCase p t a j) : Ready p t a := by
  have m : Mid k r p t a := ⟨h,j,⟨lo,by omega⟩,s⟩
  have large : aboveAt a p (2*t+6) ∨
      at₂ a p (2*t+4) ∧ tag a p=3 := by
    interval_cases j
    · change aboveAt a p (2*t+8) at s
      unfold aboveAt at *
      omega
    · exact Or.inl (Or.inr s.1.2.2.ge)
    · exact Or.inl (Or.inr s.1.2.2.ge)
    · exact Or.inl (Or.inr s.1.2.2.ge)
    exact Or.inr ⟨s.1,taggedA s.2⟩
  rcases large with f|⟨f,tag3⟩
  · have only (v) (w : (2*t+2,v) ∈ a) : v=1 := by
      have := (prove_claim_4 k r par p t a h f).1 v w
      have : 0 < v := (h.valid.bounds _ w).2.1
      omega
    refine ⟨by unfold aboveAt at *; omega,only,
      fun z w => prove_claim_5 k r par p t a h f ⟨z,w⟩,?_⟩
    intro seen
    obtain ⟨v,w⟩ := inParts.mp seen
    have ev := only v w
    subst v
    constructor
    · intro g
      have := separated h.valid w g (by omega)
      omega
    intro two
    have e := atNext h f two
    have bl : belowOdd a (val₂ a (p+1)) := by
      rw [e.2.2]
      intro z hz o
      have := h.odd z hz o
      omega
    apply disjointTags (h.down e)
    apply upTag bl
    · rwa [e.2.2]
    rw [e.2.2]
    rcases Nat.eq_zero_or_pos p with z|z
    · simp [z,start]
    have b : 2*t+6 ≤ val₂ a p := f.resolve_left (by omega)
    have := (matchRange (a:=a) z (fun v hv e => (h.odd v hv e).trans_le (by omega))).1
    omega
  have x1 := (selfTag f (fun z hz e => (h.odd z hz e).trans_le (by omega))).mp tag3
  have absent : 2*t+2 ∉ parts a := by
    intro seen
    obtain ⟨v,w⟩ := inParts.mp seen
    have pos : 0 < v := (h.valid.bounds _ w).2.1
    have ne (i) (z : (2*t+4,i) ∈ a) : (2*t+2,i) ∉ a := by
      intro u
      have := separated h.valid z u (by omega)
      omega
    have nv : v ≠ 1 := fun e => ne 1 x1 (e ▸ w)
    have haveLower (i) (pi : 0 < i) (le : i ≤ v) (z : (2*t+4,i) ∈ a) : (2*t,i) ∈ a := by
      rcases le.eq_or_lt with eq|lt
      · exact False.elim (ne i z (eq.symm ▸ w))
      obtain ⟨q,mq,l,g⟩ := h.valid.least _ w i pi lt
      change q ≤ 2*t+2 at l
      change 2*t+2 < q+2+(1-(2*t+2)%2) at g
      have nz : q ≠ 2*t+2 := fun e => ne i z (e ▸ mq)
      have no : q ≠ 2*t+1 := by
        intro e
        have : q < 2*t+1 := h.odd _ mq (by dsimp; omega)
        omega
      rwa [show q=2*t by omega] at mq
    exact prove_claim_26 k r par p t a m (haveLower 1 (by decide) pos x1)
      (haveLower 2 (by decide) (by omega) (atMem f))
  exact ⟨Or.inr f.2.2.ge,fun v w => (absent (inParts.mpr ⟨v,w⟩)).elim,
    fun g => (absent g).elim,fun g => (absent g).elim⟩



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

theorem splitShape (h : Small k r p t a) (rdy : Ready p t a) :
    ∃ x y : Shape, a = x ++ ((if 2*t+2 ∈ parts a then [(2*t+2,1)] else []) ++ y) ∧
      (∀ z ∈ x, 2*t+4 ≤ z.1) ∧ (∀ z ∈ y, z.1 ≤ 2*t) := by
  obtain ⟨x,y,eq,hx,hy⟩ := splitTop (2*t+2) h.valid.ordered
  have big (z) (hz : z ∈ x) : 2*t+4 ≤ z.1 := by
    have hz' : z ∈ a := by rw [eq]; simp [hz]
    have := hx z hz
    by_contra! bad
    have := h.odd z hz' (by omega)
    omega
  have sml (z) (hz : z ∈ y) (ne : z.1 ≠ 2*t+2) : z.1 ≤ 2*t := by
    have hz' : z ∈ a := by rw [eq]; simp [hz]
    have := hy z hz
    by_contra! bad
    have := h.odd z hz' (by omega)
    omega
  by_cases e : 2*t+2 ∈ parts a
  · obtain ⟨v,w⟩ := inParts.mp e
    have := rdy.only v w
    subst v
    have wy : (2*t+2,1) ∈ y := by
      rw [eq] at w
      refine (List.mem_append.mp w).resolve_left ?_
      intro m
      have : 2*t+4 ≤ 2*t+2 := big _ m
      omega
    obtain ⟨q,s,defy⟩ := List.append_of_mem wy
    have ord := h.valid.ordered
    rw [eq,defy] at ord
    obtain ⟨_,os,cross⟩ := List.pairwise_append.mp (List.pairwise_append.mp ord).2.1
    have nq : q=[] := by
      by_contra non
      obtain ⟨⟨u,v⟩,m⟩ := List.exists_mem_of_ne_nil _ non
      have lt := cross (u,v) m (2*t+2,1) (by simp)
      have ge : 2*t+2 ≤ u := lt.1
      have le : u ≤ 2*t+2 := hy _ (show (u,v) ∈ y by rw [defy]; simp [m])
      have eu := le_antisymm le ge
      subst u
      have lt' : 1 < v := (lt.2.1 rfl).2
      have := rdy.only v (by rw [eq,defy]; simp [m])
      omega
    subst q
    refine ⟨x,s,by rw [ite_eq_left e,eq,defy]; simp,big,?_⟩
    intro z hz
    apply sml z (by rw [defy]; simp [hz])
    intro ez
    have lt : z.2 < 1 := ((List.pairwise_cons.mp os).1 z hz).2.1 ez |>.2
    have := (h.valid.bounds z (by rw [eq,defy]; simp [hz])).2.1
    omega
  refine ⟨x,y,by rw [ite_eq_right e]; exact eq,big,?_⟩
  rintro ⟨v,i⟩ hz
  apply sml _ hz
  change v ≠ 2*t+2
  intro g
  subst v
  exact e (inParts.mpr ⟨i,by rw [eq]; simp [hz]⟩)

-- The two lists share their high and low parts, in their original order.
structure Edit (t d : ℕ) (a b : Shape) : Prop where
  perm : (parts b).Perm ((2*t+1) :: parts a)
  ord : b.Pairwise before
  mem : ∀ v n, (v,n) ∈ b ↔
    (v=2*t+1 ∧ n=d) ∨ (v=2*t+2 ∧ n=2 ∧ 2*t+2 ∈ parts a) ∨ ((v,n) ∈ a ∧ v≠2*t+2)
  rows : ∃ X Y : List ℕ, row a 2=X++Y ∧
    row b 2=X++((if 2*t+2 ∈ parts a then [2*t+2] else if d=2 then [2*t+1] else []) ++ Y) ∧
    (∀ z ∈ X, 2*t+4 ≤ z) ∧ (∀ z ∈ Y, z ≤ 2*t)


structure ChoiceMark (t d : ℕ) (a : Shape) : Prop where
  range : d=1 ∨ d=2
  free : (2*t,d) ∉ a
  prev : d=2 → (2*t,1) ∈ a

theorem makeEdit (h : Small k r p t a) (rdy : Ready p t a) (c : ChoiceMark t d a) :
    ∃ b, Edit t d a b := by
  obtain ⟨x,y,eq,hx,hy⟩ := splitShape h rdy
  let w : Entry := (2*t+1,d)
  let z : Entry := (2*t+2,2)
  let b := x ++ ((if 2*t+2 ∈ parts a then [z] else []) ++ (w::y))
  have ox : x.Pairwise before ∧ y.Pairwise before := by
    have ord := h.valid.ordered
    rw [eq] at ord
    have o := List.pairwise_append.mp ord
    exact ⟨o.1,(List.pairwise_append.mp o.2.1).2.1⟩
  have yin (g) (m : g ∈ y) : g ∈ a := by rw [eq]; simp [m]
  have xin (g) (m : g ∈ x) : g ∈ a := by rw [eq]; simp [m]
  have one (e : 2*t+2 ∈ parts a) : d=1 := c.range.resolve_right (fun hd => (rdy.clear e).1 (c.prev hd))
  have ow : (w::y).Pairwise before := by
    refine List.pairwise_cons.mpr ⟨?_,ox.2⟩
    rintro ⟨g,i⟩ m
    have le : g ≤ 2*t := hy _ m
    have bad : g=2*t → i=d → False := fun e f => c.free (by rw [←e,←f]; exact yin _ m)
    unfold before
    dsimp [w]
    refine ⟨by omega,by omega,?_⟩
    intro e
    have : g ≠ 2*t := fun eq => bad eq e.symm
    omega
  refine ⟨b,?_,?_,?_,?_⟩
  · rw [eq]
    by_cases e : 2*t+2 ∈ parts a
    · simp only [b,e,ite_true]; simp [parts,z,w]
      exact (List.Perm.append_left _ (List.Perm.swap _ _ _)).trans List.perm_middle
    simp only [b,e,ite_false]; simp [parts,w]
  · apply List.pairwise_append.mpr
    refine ⟨ox.1,?_,?_⟩
    · by_cases e : 2*t+2 ∈ parts a
      · simp only [e,ite_true,List.cons_append,List.nil_append]
        refine List.pairwise_cons.mpr ⟨?_,ow⟩
        intro g mg
        rcases List.mem_cons.mp mg with rfl|mg
        · have := one e
          dsimp [before,z,w]
          exact ⟨by omega,by omega,by omega⟩
        obtain ⟨g,i⟩ := g
        have le : g ≤ 2*t := hy _ mg
        have bad : g=2*t → i=2 → False := fun u v =>
          (rdy.clear e).2 (by rw [←u,←v]; exact yin _ mg)
        dsimp [before,z]
        refine ⟨by omega,by omega,?_⟩
        intro eq
        have : g ≠ 2*t := fun f => bad f eq.symm
        omega
      simpa [e] using ow
    intro g mg v mv
    have ge := hx g mg
    rcases List.mem_append.mp mv with mv|mv
    · by_cases e : 2*t+2 ∈ parts a
      · simp [e] at mv
        subst v
        have ne : g.1 ≠ 2*t+4 := by
          intro eg
          apply rdy.gap e
          rw [←eg]
          exact List.mem_map_of_mem (xin g mg)
        dsimp [before,z]
        omega
      simp [e] at mv
    rcases List.mem_cons.mp mv with rfl|mv
    · dsimp [before,w]
      omega
    have := hy v mv
    unfold before
    omega
  · intro v n
    have above (f : (v,n) ∈ x) : 2*t+4 ≤ v := hx _ f
    have below (f : (v,n) ∈ y) : v ≤ 2*t := hy _ f
    have old : (v,n) ∈ a ∧ v≠2*t+2 ↔ (v,n) ∈ x ∨ (v,n) ∈ y := by
      constructor
      · rintro ⟨hv,ne⟩
        rw [eq] at hv
        by_cases e : 2*t+2 ∈ parts a <;> simpa [e,ne] using hv
      rintro (hv|hv)
      · exact ⟨xin _ hv,by have := above hv; omega⟩
      exact ⟨yin _ hv,by have := below hv; omega⟩
    rw [old]
    by_cases e : 2*t+2 ∈ parts a <;> simp [b,e,z,w,or_left_comm]
  refine ⟨row x 2,row y 2,?_,?_,fun v m => hx (v,2) (inRow.mp m),fun v m => hy (v,2) (inRow.mp m)⟩
  · rw [eq]
    by_cases e : 2*t+2 ∈ parts a <;> simp [row,e]
  by_cases e : 2*t+2 ∈ parts a
  · simp [row,b,z,w,e,one e]
  rcases c.range with g|g <;> simp [row,b,w,e,g]


theorem Edit.keep (e : Edit t d a b) (h : (v,n) ∈ a) (ne : v≠2*t+2) : (v,n) ∈ b :=
  (e.mem v n).mpr (Or.inr (Or.inr ⟨h,ne⟩))

theorem Edit.new (e : Edit t d a b) : (2*t+1,d) ∈ b :=
  (e.mem _ _).mpr (Or.inl ⟨rfl,rfl⟩)

theorem Edit.valid (par : parameters k r) (h : Small k r p t a) (rdy : Ready p t a)
    (c : ChoiceMark t d a) (e : Edit t d a b) : C k r b := by
  refine ⟨e.ord,?_,?_⟩
  · rintro ⟨v,n⟩ m
    rcases (e.mem _ _).mp m with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩|⟨m,_⟩
    · have := c.range
      obtain ⟨_,_⟩ := par
      dsimp
      omega
    · obtain ⟨_,_⟩ := par
      dsimp
      omega
    exact h.valid.bounds _ m
  rintro ⟨v,n⟩ m j pj lj
  change j<n at lj
  rcases (e.mem _ _).mp m with ⟨rfl,rfl⟩|⟨rfl,rfl,seen⟩|⟨m,ne⟩
  · have := c.range
    have eq : j=1 := by omega
    subst j
    exact ⟨2*t,e.keep (c.prev (by omega)) (by omega),by dsimp;omega,by dsimp;omega⟩
  · have one := c.range.resolve_right (fun hd => (rdy.clear seen).1 (c.prev hd))
    have eq : j=d := by omega
    subst j
    exact ⟨2*t+1,e.new,by dsimp;omega,by dsimp;omega⟩
  obtain ⟨u,mu,l,g⟩ := h.valid.least _ m j pj lj
  refine ⟨u,e.keep mu ?_,l,g⟩
  intro eu
  subst u
  change 2*t+2 ≤ v at l
  change v < 2*t+2+2+(1-v%2) at g
  have ev : v%2 = 0 := by
    by_contra ng
    have : v < 2*t+1 := h.odd _ m (by dsimp;omega)
    omega
  have eq : v=2*t+4 := by omega
  exact rdy.gap (inParts.mpr ⟨j,mu⟩) (inParts.mpr ⟨n,eq ▸ m⟩)


structure Prefix (p t : ℕ) (a b : Shape) : Prop where
  limit : p ≤ n₂ b
  front : ∀ i, 0 < i → i ≤ p → val₂ b i = val₂ a i
  seen : 2*t+2 ∈ parts a → at₂ b (p+1) (2*t+2)
  absent : 2*t+2 ∉ parts a → val₂ b (p+1) < 2*t+2
  size : height a (2*t+2) = p

theorem frontGet {X Y : List ℕ} (eq : row a 2=X++Y) (z : 0 < i) (le : i ≤ X.length) :
    val₂ a i = X[i-1]'(by omega) := by
  rw [val₂,eq,List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
  rfl

theorem Edit.prefixRows (h : Small k r p t a) (rdy : Ready p t a) (e : Edit t d a b) :
    Prefix p t a b := by
  obtain ⟨X,Y,ra,rb,hx,hy⟩ := e.rows
  have l : X.length = p := by
    have ll : p ≤ X.length := by
      by_contra! bad
      have big : 2*t+4 ≤ val₂ a p := rdy.left.resolve_left (by omega)
      have low : val₂ a p ∈ Y := by
        rw [valGet (by omega) h.limit]
        simp only [ra,List.getElem_append_right (show X.length ≤ p-1 by omega)]
        exact List.getElem_mem _
      have := hy _ low
      omega
    by_contra ne
    have big := hx _ (show val₂ a (p+1) ∈ X by
      rw [frontGet ra (by omega) (by omega)]
      exact List.getElem_mem _)
    have := h.right
    omega
  have size : height a (2*t+2) = p := by
    have h₁ : X.filter (2*t+2 < ·) = X := List.filter_eq_self.mpr (by
      intro v m
      simpa using (show 2*t+2 < v by have := hx _ m; omega))
    have h₂ : Y.filter (2*t+2 < ·) = [] := List.filter_eq_nil_iff.mpr (by
      intro v m
      have := hy v m
      simp; omega)
    simp [height,ra,h₁,h₂,l]
  refine ⟨by rw [n₂,rb,List.length_append,l];omega,?_,?_,?_,size⟩
  · intro i z le
    rw [frontGet ra z (by omega),frontGet rb z (by omega)]
  · intro m
    refine ⟨by omega,by simp [n₂,rb,m,l],?_⟩
    rw [val₂,rb,List.getElem?_append_right (by omega)]
    simp [l,m]
  intro no
  rw [val₂,rb,List.getElem?_append_right (by omega)]
  rw [ite_eq_right no,Nat.add_sub_cancel,←l,Nat.sub_self]
  split
  · simp
  cases Y with
  | nil => simp
  | cons y Y =>
    have := hy y (by simp)
    simpa using (show y < 2*t+2 by omega)

theorem Edit.largest (h : Small k r p t a) (e : Edit t d a b) : lastOdd b t := by
  refine ⟨inParts.mpr ⟨d,e.new⟩,?_⟩
  rintro ⟨v,n⟩ m odd
  change v%2=1 at odd
  change v<2*t+2
  rcases (e.mem _ _).mp m with ⟨rfl,_⟩|⟨rfl,_⟩|⟨m,_⟩
  · omega
  · omega
  exact (h.odd _ m odd).trans (by omega)

theorem Edit.equal (par : parameters k r) (h : Small k r p t a) (rdy : Ready p t a)
    (c : ChoiceMark t d a) (e : Edit t d a b) (q : Prefix p t a b) : EqualC k r p t b := by
  have v := e.valid par h rdy c
  have old (n) (m : (2*t+2,n) ∈ b) : n=2 ∧ 2*t+2 ∈ parts a := by
    rcases (e.mem _ _).mp m with ⟨bad,_⟩|⟨_,eq,seen⟩|⟨_,bad⟩
    · omega
    · exact ⟨eq,seen⟩
    contradiction
  have idx (i) (f : at₂ b i (2*t+2)) : i=p+1 ∧ 2*t+2 ∈ parts a := by
    have yes := (old _ (atMem f)).2
    exact ⟨uniqueAtIndex v f (q.seen yes),yes⟩
  refine ⟨v,e.largest h,?_,q.limit,?_,?_,?_,?_,?_⟩
  · intro n m
    rcases (e.mem _ _).mp m with ⟨_,rfl⟩|⟨bad,_⟩|⟨m,_⟩
    · have := c.range
      omega
    · omega
    have : 2*t+1 < 2*t+1 := h.odd _ m (by dsimp;omega)
    omega
  · rcases Nat.eq_zero_or_pos p with z|z
    · exact Or.inl z
    right
    rw [q.front p z le_rfl]
    exact le_trans (by omega) (rdy.left.resolve_left (by omega))
  · by_cases yes : 2*t+2 ∈ parts a
    · exact (q.seen yes).2.2.le
    exact (q.absent yes).le
  · rintro ⟨i,f,_⟩
    obtain ⟨rfl,yes⟩ := idx i f
    refine ⟨f,_,⟨f.1,le_rfl,f.2.1,by simp⟩,?_⟩
    rw [f.2.2]
    have le := oneCopy v.ordered (fun n m => (old n m).1)
    have pos := List.count_pos_iff.mpr (inParts.mpr ⟨2,atMem f⟩)
    omega
  · rintro ⟨i,f,w⟩
    obtain ⟨eq,yes⟩ := idx i f
    have no : (2*t+2+2,1) ∉ b := by
      intro m
      rcases (e.mem _ _).mp m with ⟨bad,_⟩|⟨bad,_⟩|⟨m,_⟩
      · omega
      · omega
      exact rdy.gap yes (inParts.mpr ⟨1,m⟩)
    subst i
    simp only [tag,start,f.2.2,no,false_and,ite_false] at w
    split_ifs at w <;> norm_num at w
  intro seen no
  obtain ⟨n,m⟩ := inParts.mp seen
  have eq := (old n m).1
  exact False.elim (no (eq ▸ m))


theorem Ready.big (h : Small k r p t a) (rdy : Ready p t a)
    (z : 0 < i) (l : i ≤ p) : 2*t+4 ≤ val₂ a i := by
  have := spanGap h.valid z l h.limit
  have := rdy.left.resolve_left (show p≠0 by omega)
  omega

theorem Edit.same (e : Edit t d a b) (l : 2*t+2 < v) : (v,n) ∈ b ↔ (v,n) ∈ a := by
  rw [e.mem]
  simp [show v≠2*t+1 by omega,show v≠2*t+2 by omega]

-- Above 2t+2, the recursion sees the same values and the same possible matches.
theorem Edit.fixStart (h : Small k r p t a) (rdy : Ready p t a) (e : Edit t d a b)
    (q : Prefix p t a b) (le : i ≤ p) : start b i = start a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have g := rdy.big h (by omega) le
    have top : belowOdd a (val₂ a (i+1)) := fun z hz o => (h.odd z hz o).trans_le (by omega)
    have newTop : belowOdd b (val₂ a (i+1)) :=
      fun z hz o => ((e.largest h).2 z hz o).trans_le (by omega)
    rw [start,start,q.front _ (by omega) le,ih (by omega)]
    simp only [newTop,top,e.same (n:=1) (v:=val₂ a (i+1)) (by omega),
      e.same (n:=1) (v:=val₂ a (i+1)+2) (by omega),
      e.same (n:=1) (v:=val₂ a (i+1)-1) (by omega)]

theorem Prefix.chainBack (h : Small k r p t a) (q : Prefix p t a b)
    (ci : chain b p i) : chain a p i := by
  obtain ⟨z,l,_,e⟩ := ci
  rw [q.front _ z l,q.front _ (by omega) le_rfl] at e
  exact ⟨z,l,h.limit,e⟩

theorem Prefix.chainFwd (q : Prefix p t a b) (ci : chain a p i) : chain b p i := by
  obtain ⟨z,l,_,e⟩ := ci
  exact ⟨z,l,q.limit,by rwa [q.front _ z l,q.front _ (by omega) le_rfl]⟩

theorem Edit.count (e : Edit t d a b) (q : Prefix p t a b) (h : Small k r p t a)
    (rdy : Ready p t a) (ci : chain a p i) :
    (parts b).count (val₂ b i + 2) = (parts a).count (val₂ a i + 2) := by
  obtain ⟨z,l,_⟩ := ci
  have := rdy.big h z l
  rw [q.front _ z l,e.perm.count_eq]
  simp only [List.count_cons,beq_iff_eq,show 2*t+1 ≠ val₂ a i + 2 by omega,ite_false,Nat.add_zero]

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


-- For type C, the first position in the block gives the required singleton.
theorem caseFour (par : parameters k r) (h : Small k r p t a) (rdy : Ready p t a)
    (q : Prefix p t a b) (s : midCase p t a 4) :
    (tag a p=1 ∨ tag a p=2) ∧
      (tag a p=2 → ∃ i, chain a p i ∧ (parts a).count (val₂ a i+2)=1) := by
  have cut : cutI p t a = p := by
    have sub := (prove_claim_20 k r par p t a h).2.2.2.2.1 s
    have le : sInf {j | smallCase p t a j} ≤ 5 := by
      rcases sub with w|w
      · exact (Nat.sInf_le (s:={j | smallCase p t a j}) (m:=1) w).trans (by decide)
      exact (Nat.sInf_le (s:={j | smallCase p t a j}) (m:=2) w).trans (by decide)
    rw [cutI,I,insIdx,ite_eq_left le]
    exact q.size
  have kind : kindAt false a p p 5 := by
    have w := s.2.1
    rwa [cut] at w
  obtain ⟨z,_,B,lay,eq⟩ := kind
  obtain ⟨u,j,d,defn,le,bj,ub,f,_⟩ := lay p z le_rfl
  have eqj := le_antisymm ub bj
  subst j
  rw [defn] at eq
  change d=5 at eq
  subst d
  have w : intervalAll u p (fun i => tag a i=1 ∨ tag a i=2) ∧
      (parts a).count (val₂ a u+2) ≤ 1 := f.2
  refine ⟨w.1 p le le_rfl,?_⟩
  intro two
  have tt := (chainTag h rdy (Or.inl two) f.1).trans two
  have big := rdy.big h f.1.1 le
  have plus : (val₂ a u+2,1) ∈ a := by
    have lo : belowOdd a (val₂ a u) := fun v m o => (h.odd v m o).trans_le (by omega)
    have pos := f.1.1
    cases u with
    | zero => omega
    | succ u =>
      simp only [tag,start,lo,not_true_eq_false,ite_false] at tt
      split_ifs at tt with _ eq <;> norm_num at tt
      exact eq.1
  have := List.count_pos_iff.mpr (inParts.mpr ⟨1,plus⟩)
  exact ⟨u,f.1,by have := w.2;omega⟩

theorem transfer (par : parameters k r) (h : Small k r p t a) (rdy : Ready p t a)
    (e : Edit t d a b) (q : Prefix p t a b) (lo : 1 ≤ j) (hi : j ≤ 5)
    (s : midCase p t a j) : equalCase p t b j := by
  have same : tag b p = tag a p := congrArg Prod.fst (e.fixStart h rdy q (le_refl p))
  have go {u} (f : at₂ a p u) : at₂ b p u :=
    ⟨f.1,q.limit,(q.front p f.1 le_rfl).trans f.2.2⟩
  have carry (w : kindAt false a (cutI p t a) p 1) :
      tag b p=3 ∧ ∀ i, chain b p i → occurs b i := by
    refine ⟨same.trans (taggedA w),?_⟩
    intro i ci
    have ca := q.chainBack h ci
    have seen := ((blockChain h rdy w (Or.inl rfl) ca).1 rfl).2
    apply List.count_pos_iff.mp
    rw [e.count q h rdy ca]
    exact List.count_pos_iff.mpr seen
  interval_cases j
  · change aboveAt a p (2*t+8) at s
    rcases Nat.eq_zero_or_pos p with zp|zp
    · exact Or.inl zp
    exact Or.inr ((s.resolve_left (by omega)).trans_eq (q.front p zp le_rfl).symm)
  · refine ⟨go s.1,?_,q.absent s.2.2,?_⟩
    · rw [high,same]
      rcases s.2.1 with w|w|w
      · exact Or.inr (taggedA w)
      · obtain ⟨z,l,B,lay,eq⟩ := w
        exact Or.inr ((blockProp lay z l eq).2.1 rfl)
      obtain ⟨z,l,B,lay,eq⟩ := w
      exact Or.inl (((blockProp lay z l eq).2.2 rfl).1)
    intro two i ci
    rw [same] at two
    rcases s.2.1 with w|w|w
    · have := taggedA w
      omega
    · obtain ⟨z,l,B,lay,eq⟩ := w
      have := (blockProp lay z l eq).2.1 rfl
      omega
    have ca := q.chainBack h ci
    rw [e.count q h rdy ca]
    exact ((blockChain h rdy w (Or.inr rfl) ca).2 rfl).2
  · have res := carry s.2.1
    exact ⟨go s.1,res.1,q.seen s.2.2,res.2⟩
  · have res := caseFour par h rdy q s
    refine ⟨go s.1,by rw [same];exact res.1,q.absent s.2.2,?_⟩
    intro two
    obtain ⟨i,ca,one⟩ := res.2 (same.symm.trans two)
    exact ⟨i,q.chainFwd ca,(e.count q h rdy ca).trans one⟩
  exact ⟨go s.1,carry s.2⟩

theorem prove_claim_27 : Audit.A8199.claim_27 := by
  intro k r par p t j lo hi a h s
  have rdy := prep par h lo hi s
  have pick : ∃ d, ChoiceMark t d a := by
    by_cases present : (2*t,1) ∈ a
    · have m : Mid k r p t a := ⟨h,j,⟨lo,by omega⟩,s⟩
      exact ⟨2,Or.inr rfl,prove_claim_26 k r par p t a m present,fun _ => present⟩
    exact ⟨1,Or.inl rfl,present,by omega⟩
  obtain ⟨d,c⟩ := pick
  obtain ⟨b,e⟩ := makeEdit h rdy c
  have q := e.prefixRows h rdy
  refine ⟨b,?_,e.equal par h rdy c q,transfer par h rdy e q lo hi s,?_,?_⟩
  · simp only [insertOdd,insertSources,hi,ite_true,List.map_nil]
    exact ⟨parts a,List.Perm.refl _,e.perm⟩
  · rw [weight,weight,e.perm.sum_eq,List.sum_cons]
    omega
  have len := e.perm.length_eq
  simpa [parts] using len

end Sub.S10404

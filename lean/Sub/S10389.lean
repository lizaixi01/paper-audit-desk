import Mathlib
import Audit.A8255

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10389

open Audit.A8255 Finset PowerSeries Filter
open scoped Classical


-- The floor is at height zero. A tree admitted at height h has
-- h + abscissa strictly positive at every node. In particular the
-- series for left ternary trees is the one at height one.
variable {n m h : ℕ} {T U : Tree} {u v : Word} {i : Slot}

theorem trailBound25 (c : closed T) (hu : u ∈ T) : u.length < T.card := by
  suffices (range (u.length+1)).card ≤ T.card by simpa using this
  apply card_le_card_of_injOn (fun j => u.take j)
  · intro j _
    exact c (u.take j) (u.drop j) (by simpa using hu)
  intro i hi j hj e
  have ai := Nat.le_of_lt_succ (mem_range.mp hi)
  have aj := Nat.le_of_lt_succ (mem_range.mp hj)
  simpa [List.length_take, min_eq_left ai,min_eq_left aj] using congrArg List.length e

theorem alphaBound25 (u : Word) : -(u.length:ℤ) ≤ αx u := by
  induction u with
  | nil => simp [αx]
  | cons i u ih =>
    change -(u.length:ℤ) ≤ (List.map inc u).sum at ih
    cases i <;> simp [αx,inc] <;> omega

noncomputable def forest25 (n : ℕ) : Finset Tree := by
  letI : Fintype Slot := ⟨{.L,.M,.R},by intro x; cases x <;> simp⟩
  exact (List.finite_length_lt Slot n).toFinset.powerset.filter (fun T => T ∈ trees n)

theorem inForest25 : T ∈ forest25 n ↔ T ∈ trees n := by
  unfold forest25
  rw [mem_filter,and_iff_right_iff_imp]
  intro ht
  apply mem_powerset.mpr
  intro u hu
  rw [Set.Finite.mem_toFinset]
  change u.length < n
  rw [← ht.2]
  exact trailBound25 ht.1 hu

def high25 (h : ℕ) (T : Tree) := ∀ w ∈ T, 0 < (h:ℤ) + αx w
noncomputable def row25 (h n : ℕ) := (forest25 n).filter (high25 h)
theorem inRow25 : T ∈ row25 h n ↔ T ∈ trees n ∧ high25 h T := by
  rw [row25,mem_filter,inForest25]

theorem root25 (c : closed T) (k : 0 < T.card) : [] ∈ T := by
  obtain ⟨x,hx⟩ := card_pos.mp k
  exact c [] x hx

theorem emptyRow25 (h : ℕ) : row25 h 0 = {∅} := by
  ext T
  simp [inRow25,trees,closed,high25]
  aesop

theorem wall25 (n : ℕ) : row25 0 (n+1) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro T j
  obtain ⟨⟨ct,sz⟩,hi⟩ := inRow25.mp j
  have := hi [] (root25 ct (by omega))
  simp [αx] at this

theorem leftRow25 (n : ℕ) : (↑(row25 1 n) : Set Tree) = leftTrees n := by
  ext T
  change T ∈ row25 1 n ↔ T ∈ trees n ∧ noRight T
  rw [inRow25]
  apply and_congr_right
  intro _
  unfold high25 noRight
  simp only [Nat.cast_one]
  exact forall_congr' fun _ => forall_congr' fun _ => by omega

theorem stableRow25 (k : n ≤ h) : row25 h n = forest25 n := by
  ext T
  rw [inRow25,inForest25,and_iff_left_iff_imp]
  intro ht u hu
  have := trailBound25 ht.1 hu
  have := ht.2
  have := alphaBound25 u
  omega


-- Split just below the root. Tuples are in the order right, middle, left.
abbrev Three25 := Tree × Tree × Tree
def node25 (p : Three25) : Tree :=
  insert [] (p.1.image (List.cons .R) ∪
    (p.2.1.image (List.cons .M) ∪ p.2.2.image (List.cons .L)))
def child25 (p : Three25) : Slot → Tree
  | .R => p.1
  | .M => p.2.1
  | .L => p.2.2

theorem childMem25 (p : Three25) : i::u ∈ node25 p ↔ u ∈ child25 p i := by
  cases i <;> simp [node25,child25]

theorem inSub25 : u ∈ subT T i ↔ i::u ∈ T := by
  rw [subT,mem_image]
  constructor
  · rintro ⟨w,m,rfl⟩
    obtain ⟨h,k⟩ := mem_filter.mp m
    cases w with
    | nil => simp at k
    | cons j v =>
      simp at k
      subst i
      exact h
  exact fun j => ⟨_,mem_filter.mpr ⟨j,rfl⟩,rfl⟩

theorem rebuild25 (m : [] ∈ T) :
    node25 (subT T .R,subT T .M,subT T .L) = T := by
  ext w
  cases w with
  | nil => simp [node25,m]
  | cons i u => cases i <;> simp [childMem25,child25,inSub25]

theorem nodeInj25 : Function.Injective node25 := by
  have atChild (p : Three25) (i : Slot) : subT (node25 p) i = child25 p i := by
    ext w; rw [inSub25,childMem25]
  intro p t e
  have r (i : Slot) : child25 p i = child25 t i := by
    rw [← atChild,← atChild,e]
  exact Prod.ext (r .R) (Prod.ext (r .M) (r .L))

theorem sumNode25 (p : Three25) (f : Word → ℚ) :
    ∑ w ∈ node25 p, f w =
       f [] + ((∑ w ∈ p.1, f (.R::w)) +
         ((∑ w ∈ p.2.1, f (.M::w)) + ∑ w ∈ p.2.2, f (.L::w))) := by
  have dis (A B : Tree) (a b : Slot) (ne : a ≠ b) :
      Disjoint (A.image (List.cons a)) (B.image (List.cons b)) := by
    rw [disjoint_left]
    intro w x y
    obtain ⟨u,_,rfl⟩ := mem_image.mp x
    obtain ⟨v,_,h⟩ := mem_image.mp y
    exact ne (List.cons.inj h).1.symm
  have inj (a : Slot) : Function.Injective (List.cons (α:=Slot) a) :=
    fun _ _ t => (List.cons.inj t).2
  unfold node25
  rw [sum_insert (by simp),sum_union (disjoint_union_right.mpr
    ⟨dis _ _ _ _ (by decide),dis _ _ _ _ (by decide)⟩),sum_union (dis _ _ _ _ (by decide)),
    sum_image (inj _).injOn,sum_image (inj _).injOn,sum_image (inj _).injOn]

theorem nodeCard25 (p : Three25) : (node25 p).card = 1 + (p.1.card+(p.2.1.card+p.2.2.card)) := by
  have h := sumNode25 p (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

def qualified25 (h : ℕ) (T : Tree) := closed T ∧ high25 h T

theorem childQual25 (p : Three25) :
    qualified25 (h+1) (node25 p) ↔
      qualified25 h p.1 ∧ qualified25 (h+1) p.2.1 ∧ qualified25 (h+2) p.2.2 := by
  have dec : qualified25 (h+1) (node25 p) ↔
      ∀ i : Slot, ∀ u ∈ child25 p i,
        (∀ v w, u=v++w → v ∈ child25 p i) ∧ 0 < (h+1:ℕ) + αx (i::u) := by
    constructor
    · rintro ⟨c,b⟩ i u t
      have j := (childMem25 p).mpr t
      refine ⟨?_,b _ j⟩
      rintro v w rfl
      exact (childMem25 p).mp (c (i::v) w j)
    intro z
    constructor
    · intro v w j
      cases v with
      | nil => simp [node25]
      | cons i v =>
        exact (childMem25 p).mpr ((z i _ ((childMem25 p).mp j)).1 v w rfl)
    intro u j
    cases u with
    | nil => simp [αx]
    | cons i v => exact (z i _ ((childMem25 p).mp j)).2
  rw [dec]
  have step (a : ℕ) (j : Slot) (eq : (h:ℤ)+1+inc j = a) (W : Tree) :
      (∀ u ∈ W, (∀ v w, u=v++w → v ∈ W) ∧ 0 < (h+1:ℕ) + αx (j::u)) ↔ qualified25 a W := by
    have same (v : Word) : (h+1:ℕ) + αx (j::v) = (a:ℤ) + αx v := by
      simp only [αx,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      omega
    simp only [same]
    constructor
    · intro q
      exact ⟨fun u v k => (q _ k).1 u v rfl,fun u k => (q _ k).2⟩
    rintro ⟨c,b⟩ u m
    exact ⟨fun v w d => c v w (d ▸ m),b u m⟩
  have R := step h .R (by simp [inc]) p.1
  have M := step (h+1) .M (by simp [inc]) p.2.1
  have L := step (h+2) .L (by simp [inc]; omega) p.2.2
  exact ⟨fun o => ⟨R.mp (o .R),M.mp (o .M),L.mp (o .L)⟩,fun t i =>
    by cases i; exact L.mpr t.2.2; exact M.mpr t.2.1; exact R.mpr t.1⟩


-- Sum weights over ordered pairs, indexed by total size.
noncomputable def cut25 {A B : Type} (a : ℕ → Finset A) (b : ℕ → Finset B)
    (n : ℕ) : Finset (A × B) :=
  (antidiagonal n).biUnion (fun k => a k.1 ×ˢ b k.2)
def exactSize25 {A : Type} (a : ℕ → Finset A) := ∀ i j : ℕ, ∀ u, u ∈ a i → u ∈ a j → i=j
theorem exactRow25 (h : ℕ) : exactSize25 (row25 h) := by
  intro i j u x y
  exact (inRow25.mp x).1.2.symm.trans (inRow25.mp y).1.2


theorem inCut25 {A B : Type} {a : ℕ → Finset A} {b : ℕ → Finset B} {p : A × B} :
    p ∈ cut25 a b n ↔ ∃ i j : ℕ, i+j=n ∧ p.1 ∈ a i ∧ p.2 ∈ b j := by
  simp [cut25,mem_biUnion,Prod.exists,Finset.HasAntidiagonal.mem_antidiagonal]

noncomputable def triple25 (h : ℕ) :=
  cut25 (row25 h) (cut25 (row25 (h+1)) (row25 (h+2)))


theorem nodeMem25 (p : Three25) :
    node25 p ∈ row25 (h+1) (n+1) ↔ p ∈ triple25 h n := by
  rw [triple25,inCut25,inRow25]
  constructor
  · rintro ⟨⟨cl,sz⟩,hi⟩
    rw [nodeCard25] at sz
    obtain ⟨⟨cr,hr⟩,⟨cm,hm⟩,⟨cl,hl⟩⟩ := (childQual25 p).mp ⟨cl,hi⟩
    exact ⟨p.1.card,p.2.1.card+p.2.2.card,by omega,inRow25.mpr ⟨⟨cr,rfl⟩,hr⟩,
      inCut25.mpr ⟨_,_,rfl,inRow25.mpr ⟨⟨cm,rfl⟩,hm⟩,inRow25.mpr ⟨⟨cl,rfl⟩,hl⟩⟩⟩
  rintro ⟨i,j,e,w,y⟩
  obtain ⟨k,l,eq,t,u⟩ := inCut25.mp y
  obtain ⟨⟨cr,sr⟩,hr⟩ := inRow25.mp w
  obtain ⟨⟨cm,sm⟩,hm⟩ := inRow25.mp t
  obtain ⟨⟨cl,sl⟩,hl⟩ := inRow25.mp u
  obtain ⟨c,h⟩ := (childQual25 p).mpr ⟨⟨cr,hr⟩,⟨cm,hm⟩,⟨cl,hl⟩⟩
  exact ⟨⟨c,by rw [nodeCard25]; omega⟩,h⟩

theorem rowSucc25 (h n : ℕ) : row25 (h+1) (n+1) = (triple25 h n).image node25 := by
  ext T
  rw [mem_image]
  constructor
  · intro t
    obtain ⟨⟨c,s⟩,_⟩ := inRow25.mp t
    have b := rebuild25 (root25 c (by omega))
    exact ⟨_,(nodeMem25 _).mp (by rw [b]; exact t),b⟩
  rintro ⟨p,g,rfl⟩
  exact (nodeMem25 _).mpr g


-- Weights +1 and -1 on even and odd abscissas. Both outer child
-- subtrees reverse signs. Middle edges keep the weight unchanged.
def weight25 (w : Word) : ℚ := if αx w % 2 = 0 then 1 else -1
def balance25 (T : Tree) := ∑ w ∈ T, weight25 w

theorem balanceNode25 (p : Three25) :
    balance25 (node25 p) = 1 - balance25 p.1 + balance25 p.2.1 - balance25 p.2.2 := by
  have outer (d : Slot) (nd : d ≠ .M) (w : Word) :
      weight25 (d::w) = -weight25 w := by
    have h : αx (d::w) = inc d + αx w := by simp [αx]
    have ne : inc d = 1 ∨ inc d = -1 := by cases d <;> simp_all [inc]
    unfold weight25
    split_ifs <;> first | omega | norm_num
  have middle (w : Word) : weight25 (.M::w) = weight25 w := by simp [weight25,αx,inc]
  have root : weight25 [] = 1 := by simp [weight25,αx]
  unfold balance25
  rw [sumNode25]
  simp only [root,outer .L (by decide),outer .R (by decide),middle,sum_neg_distrib]
  ring



noncomputable def color25 (p : ℕ) (T : Tree) := T.filter (fun w => αx w % 2 = (p:ℤ))

theorem colors25 (T : Tree) :
    (color25 0 T).card + (color25 1 T).card = T.card ∧
    balance25 T = ((color25 0 T).card:ℚ) - (color25 1 T).card := by
  constructor
  · have same : color25 1 T = T.filter (fun w => ¬ αx w % 2 = (↑(0:ℕ):ℤ)) := by
      ext w
      simp only [color25,mem_filter,Nat.cast_zero,Nat.cast_one]
      apply and_congr_right
      intro _
      omega
    rw [same]
    exact card_filter_add_card_filter_not _
  unfold color25 balance25
  rw [card_filter,card_filter]
  push_cast
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  unfold weight25
  split_ifs <;> first | omega | norm_num



def white25 (T : Tree) := (evens T).card
def black25 (T : Tree) := (odds T).card

theorem shades25 (T : Tree) :
    white25 T + black25 T = T.card ∧ balance25 T = (white25 T:ℚ) - black25 T := by
  simpa [color25,white25,black25,odds,evens] using colors25 T

theorem shadeNode25 (p : Three25) :
    white25 (node25 p) = 1 + (black25 p.1 + (white25 p.2.1 + black25 p.2.2)) ∧
    black25 (node25 p) = white25 p.1 + (black25 p.2.1 + white25 p.2.2) := by
  have sum : white25 (node25 p) + black25 (node25 p) = 1 +
      (white25 p.1 + black25 p.1 + (white25 p.2.1 + black25 p.2.1 +
        (white25 p.2.2 + black25 p.2.2))) := by
    simp only [(shades25 _).1,nodeCard25]
  have diff := balanceNode25 p
  simp only [(shades25 _).2] at diff
  have c := congrArg (Nat.cast (R:=ℚ)) sum
  push_cast at c
  constructor <;> apply Nat.cast_injective (R:=ℚ) <;> push_cast <;> linarith

abbrev Bi25 := PowerSeries (PowerSeries ℚ)
noncomputable def Y25 : Bi25 := C X
noncomputable def bin25 {A : Type} (a : ℕ → Finset A) (f g : A → ℕ) (k l : ℕ) :=
  (a (k+l)).filter fun t => f t = k ∧ g t = l
noncomputable def gen25 {A : Type} (a : ℕ → Finset A) (f g : A → ℕ) : Bi25 :=
  PowerSeries.mk fun k => PowerSeries.mk fun l => (bin25 a f g k l).card
def graded25 {A : Type} (a : ℕ → Finset A) (f g : A → ℕ) : Prop :=
  ∀ i, ∀ x ∈ a i, f x + g x = i

theorem binPair25 {A B : Type} (a : ℕ → Finset A) (b : ℕ → Finset B)
    (f g : A → ℕ) (k l : B → ℕ) (af : graded25 a f g) (bk : graded25 b k l)
    (i j : ℕ) :
    bin25 (cut25 a b) (fun u => f u.1 + k u.2) (fun u => g u.1 + l u.2) i j =
    ((antidiagonal i) ×ˢ (antidiagonal j)).biUnion
      (fun u => bin25 a f g u.1.1 u.2.1 ×ˢ bin25 b k l u.1.2 u.2.2) := by
  ext ⟨x,y⟩
  simp only [bin25,mem_filter,mem_biUnion,mem_product,Finset.HasAntidiagonal.mem_antidiagonal,inCut25]
  constructor
  · rintro ⟨⟨p,q,_,hx,hy⟩,rfl,rfl⟩
    exact ⟨((f x,k y),(g x,l y)),⟨rfl,rfl⟩,
      ⟨by rw [af _ _ hx]; exact hx,rfl,rfl⟩,by rw [bk _ _ hy]; exact hy,rfl,rfl⟩
  rintro ⟨⟨⟨r,s⟩,⟨v,w⟩⟩,⟨eq,d⟩,⟨hx,hf,hg⟩,hy,hk,hl⟩
  exact ⟨⟨_,_,by dsimp at *; omega,hx,hy⟩,by rw [hf,hk]; exact eq,by rw [hg,hl]; exact d⟩

theorem pairGen25 {A B : Type} (a : ℕ → Finset A) (b : ℕ → Finset B)
    (f g : A → ℕ) (k l : B → ℕ) (af : graded25 a f g) (bk : graded25 b k l) :
    gen25 (cut25 a b) (fun u => f u.1 + k u.2) (fun u => g u.1 + l u.2) =
      gen25 a f g * gen25 b k l := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  have dis : (↑((antidiagonal i) ×ˢ (antidiagonal j)) : Set ((ℕ × ℕ) × (ℕ × ℕ))).PairwiseDisjoint
      (fun u => bin25 a f g u.1.1 u.2.1 ×ˢ bin25 b k l u.1.2 u.2.2) := by
    intro u _ v _ ne
    apply disjoint_left.mpr
    intro p hu hv
    obtain ⟨⟨_,hx,hy⟩,_,hz,ht⟩ := (show _ ∧ _ from
      And.intro (mem_filter.mp (mem_product.mp hu).1) (mem_filter.mp (mem_product.mp hu).2))
    obtain ⟨⟨_,jx,jy⟩,_,jz,jt⟩ := (show _ ∧ _ from
      And.intro (mem_filter.mp (mem_product.mp hv).1) (mem_filter.mp (mem_product.mp hv).2))
    exact ne (Prod.ext (Prod.ext (hx.symm.trans jx) (hz.symm.trans jz))
      (Prod.ext (hy.symm.trans jy) (ht.symm.trans jt)))
  simp only [gen25,coeff_mk,coeff_mul,map_sum,binPair25 a b f g k l af bk,card_biUnion dis,
    card_product,sum_product,Nat.cast_sum,Nat.cast_mul]


theorem rowDegree25 (h : ℕ) : graded25 (row25 h) white25 black25 :=
  fun _ x m => (shades25 x).1.trans (inRow25.mp m).1.2

theorem graded25.rev {A : Type} {a : ℕ → Finset A} {f g : A → ℕ} (h : graded25 a f g) :
    graded25 a g f := by
  intro i x m
  rw [add_comm,h _ _ m]

def right25 (p : Tree × Tree) := white25 p.1 + black25 p.2
def left25 (p : Tree × Tree) := black25 p.1 + white25 p.2
def evenCount25 (p : Three25) := black25 p.1 + right25 p.2
def oddCount25 (p : Three25) := white25 p.1 + left25 p.2

noncomputable def atA25 (h : ℕ) := gen25 (row25 h) white25 black25
noncomputable def atB25 (h : ℕ) := gen25 (row25 h) black25 white25
noncomputable def largeA25 := gen25 forest25 white25 black25
noncomputable def largeB25 := gen25 forest25 black25 white25

theorem tripleSeries25 (h : ℕ) :
    gen25 (triple25 h) evenCount25 oddCount25 =
      atB25 h * (atA25 (h+1) * atB25 (h+2)) ∧
    gen25 (triple25 h) oddCount25 evenCount25 =
      atA25 h * (atB25 (h+1) * atA25 (h+2)) := by
  have d := rowDegree25 h
  have e := rowDegree25 (h+1)
  have k := (rowDegree25 (h+2)).rev
  have q : graded25 (cut25 (row25 (h+1)) (row25 (h+2))) right25 left25 := by
    intro i p j
    obtain ⟨_,_,sz,u,v⟩ := inCut25.mp j
    have := e _ _ u
    have := k _ _ v
    unfold right25 left25
    omega
  unfold atB25 atA25
  constructor
  · rw [← pairGen25 _ _ _ _ _ _ e k]
    exact pairGen25 _ _ _ _ _ _ d.rev q
  rw [← pairGen25 _ _ _ _ _ _ e.rev k.rev]
  exact pairGen25 _ _ _ _ _ _ d q.rev

theorem positiveBin25 (h i j : ℕ) : bin25 (row25 (h+1)) white25 black25 (i+1) j =
    (bin25 (triple25 h) evenCount25 oddCount25 i j).image node25 := by
  rw [bin25,show i+1+j=i+j+1 by omega,rowSucc25]
  ext T
  simp only [mem_filter,mem_image,bin25]
  constructor
  · rintro ⟨⟨p,w,rfl⟩,x,y⟩
    rw [(shadeNode25 p).1,add_comm] at x
    rw [(shadeNode25 p).2] at y
    exact ⟨p,⟨w,Nat.succ.inj x,y⟩,rfl⟩
  rintro ⟨p,⟨w,x,y⟩,rfl⟩
  rw [(shadeNode25 p).1,add_comm 1,(shadeNode25 p).2]
  exact ⟨⟨p,w,rfl⟩,congrArg Nat.succ x,y⟩

theorem zeroBin25 (h j : ℕ) :
    (bin25 (row25 h) white25 black25 0 j).card = if j=0 then 1 else 0 := by
  by_cases e : j=0
  · subst j
    simp [bin25,emptyRow25,filter_singleton,white25,black25,odds,evens]
  rw [ite_eq_right e,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro T v
  obtain ⟨u,q,_⟩ := mem_filter.mp v
  obtain ⟨⟨c,s⟩,_⟩ := inRow25.mp u
  have k := root25 c (by omega)
  rw [← rebuild25 k,(shadeNode25 _).1] at q
  omega

theorem binSwap25 {A : Type} (a : ℕ → Finset A) (f g : A → ℕ) (i j : ℕ) :
    bin25 a f g i j = bin25 a g f j i := by
  ext T
  rw [bin25,bin25,mem_filter,mem_filter,add_comm]
  tauto

theorem wallB25 : atB25 0 = 1 := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  rw [atB25,gen25,coeff_mk,coeff_mk,binSwap25]
  cases j
  · rw [zeroBin25]
    simp [coeff_one,apply_ite]
  rename_i j
  simp [bin25,wall25,show j.succ+i = j+i+1 by omega,coeff_one,apply_ite]

theorem recA25 (h : ℕ) :
    atA25 (h+1) = 1 + X * (atB25 h * (atA25 (h+1) * atB25 (h+2))) := by
  rw [← (tripleSeries25 h).1]
  apply PowerSeries.ext
  rintro (_|i)
  · apply PowerSeries.ext
    intro j
    simp [atA25,gen25,zeroBin25,coeff_one,apply_ite]
  rw [map_add,coeff_one,ite_eq_right (Nat.succ_ne_zero _),zero_add,coeff_succ_X_mul]
  apply PowerSeries.ext
  intro j
  simp only [atA25,gen25,coeff_mk,positiveBin25,card_image_of_injective _ nodeInj25]

theorem recB25 (h : ℕ) :
    atB25 (h+1) = 1 + Y25 * (atA25 h * (atB25 (h+1) * atA25 (h+2))) := by
  rw [← (tripleSeries25 h).2]
  apply PowerSeries.ext
  intro i
  rw [map_add,Y25,coeff_C_mul]
  apply PowerSeries.ext
  rintro (_|j)
  · rw [atB25,gen25,coeff_mk,coeff_mk,binSwap25,zeroBin25]
    simp [coeff_one,apply_ite]
  rw [map_add,coeff_one,coeff_succ_X_mul]
  rw [atB25,gen25,gen25,coeff_mk,coeff_mk,coeff_mk,coeff_mk,
    binSwap25,positiveBin25,card_image_of_injective _ nodeInj25,binSwap25]
  simp [apply_ite]


-- Coefficients of total degree at most n are already stable at height n.
def agree25 (n : ℕ) (p q : Bi25) :=
  ∀ i j : ℕ, i+j ≤ n → coeff j (coeff i p) = coeff j (coeff i q)
variable {p q r s : Bi25}
theorem keep25 (n : ℕ) (p : Bi25) : agree25 n p p := fun _ _ _ => rfl
theorem agree25.add (d : agree25 n p q) (e : agree25 n r s) : agree25 n (p+r) (q+s) := by
  intro i j h
  simp only [map_add,d i j h,e i j h]
theorem agree25.sub (d : agree25 n p q) (e : agree25 n r s) : agree25 n (p-r) (q-s) := by
  intro i j h
  simp only [map_sub,d i j h,e i j h]
theorem agree25.mul (d : agree25 n p q) (e : agree25 n r s) : agree25 n (p*r) (q*s) := by
  intro i j h
  simp only [coeff_mul,map_sum]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
  rw [d a.1 b.1 (by omega),e a.2 b.2 (by omega)]

theorem agreeA25 (z : n ≤ h) : agree25 n (atA25 h) largeA25 := by
  intro i j d
  simp only [atA25,largeA25,gen25,coeff_mk,bin25,stableRow25 (d.trans z)]
theorem agreeB25 (z : n ≤ h) : agree25 n (atB25 h) largeB25 := by
  intro i j d
  simp only [atB25,largeB25,gen25,coeff_mk,bin25,stableRow25 (d.trans z)]

theorem lawA25 : largeA25 = 1 + X * (largeB25 * (largeA25 * largeB25)) := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  let n := i+j
  have a := agreeB25 (le_refl n)
  have b := agreeA25 (show n ≤ n+1 by omega)
  have c := agreeB25 (show n ≤ n+2 by omega)
  rw [← b i j le_rfl,recA25 n]
  exact ((keep25 n 1).add ((keep25 n X).mul (a.mul (b.mul c)))) i j le_rfl

theorem lawB25 : largeB25 = 1 + Y25 * (largeA25 * (largeB25 * largeA25)) := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  let n := i+j
  have a := agreeA25 (le_refl n)
  have b := agreeB25 (show n ≤ n+1 by omega)
  have c := agreeA25 (show n ≤ n+2 by omega)
  rw [← b i j le_rfl,recB25 n]
  exact ((keep25 n 1).add ((keep25 n Y25).mul (a.mul (b.mul c)))) i j le_rfl

-- The recurrence admits a two-step invariant. Evaluate it first
-- with the floor next to the root and then at a remote floor.
noncomputable def invariant25 (h : ℕ) : Bi25 :=
  Y25 * atA25 (h+1) + X * atB25 h - X * (atB25 h - 1) * atB25 (h+2)

theorem shift25 (h : ℕ) : invariant25 h = invariant25 (h+2) := by
  unfold invariant25
  linear_combination Y25 * atA25 (h+3) * recA25 h +
    (X * atB25 (h+4) - X * atB25 h) * recB25 (h+1) - Y25 * atA25 (h+1) * recA25 (h+2)

theorem constant25 (n : ℕ) : invariant25 0 = invariant25 (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih,Nat.mul_succ]
    exact shift25 _

theorem floorIdentity25 : Y25 * atA25 1 + X =
    Y25 * largeA25 + X * largeB25 - X * (largeB25 - 1) * largeB25 := by
  have base : invariant25 0 = Y25 * atA25 1 + X := by
    simp [invariant25,wallB25]
  rw [← base]
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  let n := i+j
  rw [constant25 n]
  have a := agreeB25 (show n ≤ 2*n by omega)
  have b := agreeA25 (show n ≤ 2*n+1 by omega)
  have c := agreeB25 (show n ≤ 2*n+2 by omega)
  exact ((((keep25 n Y25).mul b).add ((keep25 n X).mul a)).sub
    (((keep25 n X).mul (a.sub (keep25 n 1))).mul c)) i j le_rfl

theorem floorExplicit25 :
    atA25 1 = largeA25 - Y25 * (largeA25 - 1) * largeA25 ^ 3 := by
  have nz : Y25 ≠ 0 := by
    intro z
    exact X_ne_zero (C_injective (z.trans (map_zero C).symm))
  apply mul_left_cancel₀ nz
  have e : X * (largeB25-1)^2 = (Y25 ^ 2) * (largeA25-1) * largeA25 ^ 3 := by
    have q : largeB25-1 = Y25 * (largeA25 * (largeB25 * largeA25)) := by
      linear_combination lawB25
    rw [q]
    linear_combination -Y25^2 * largeA25^3 * lawA25
  linear_combination floorIdentity25 - e


-- Univariate inversion in X, regarding the second variable Y as a
-- coefficient. If T=XW and WV=1, the coefficient of X^i in
-- T^k T' V^(i+1) is the Kronecker delta, by the product rule.
noncomputable def W25 : Bi25 := largeB25 * (largeA25 * largeB25)
noncomputable def V25 : Bi25 :=
  (1-X*largeB25^2) * (1-Y25 * largeA25^2)^2
noncomputable def t25 : Bi25 := largeA25-1
theorem factor25 : t25 = X * W25 := by
  unfold t25 W25
  linear_combination lawA25
theorem unit25 : W25 * V25 = 1 := by
  have a : largeA25 * (1-X*largeB25^2) = 1 := by linear_combination lawA25
  have b : largeB25 * (1-Y25*largeA25^2) = 1 := by linear_combination lawB25
  calc
    _ = (largeA25 * (1-X*largeB25^2)) * (largeB25 * (1-Y25*largeA25^2))^2 := by
      unfold W25 V25; ring
    _ = 1 := by rw [a,b]; simp

noncomputable def functional25 (i : ℕ) (p : Bi25) : PowerSeries ℚ :=
  coeff i (p * (PowerSeries.derivative t25 * V25^(i+1)))

theorem inverseDeriv25 :
    PowerSeries.derivative t25 * V25 = 1 + X * PowerSeries.derivative W25 * V25 := by
  simp only [factor25,Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_X]
  linear_combination unit25

theorem vanish25 (i : ℕ) :
    coeff (i+1) (PowerSeries.derivative t25 * V25^((i+1)+1)) = 0 := by
  have d := congrArg PowerSeries.derivative unit25
  simp only [Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_one] at d
  have inv : PowerSeries.derivative W25 * V25 ^ 2 = - PowerSeries.derivative V25 := by
    linear_combination V25 * d - PowerSeries.derivative V25 * unit25
  have eq : PowerSeries.derivative t25 * V25^((i+1)+1) =
      V25^(i+1) - X * (V25^i * PowerSeries.derivative V25) := by
    linear_combination V25^(i+1) * inverseDeriv25 + X * V25^i * inv
  rw [eq,map_sub,coeff_succ_X_mul,sub_eq_zero]
  have dd := PowerSeries.coeff_derivative (V25^(i+1)) i
  simp only [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,coeff_natCast_mul] at dd
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at dd
  apply mul_left_cancel₀ (show (i:PowerSeries ℚ)+1 ≠ 0 from by
    intro h
    have c := congrArg constantCoeff h
    simp at c
    linarith)
  rw [dd,mul_comm]

theorem functionalMonomial25 (i k : ℕ) :
    functional25 i (t25^k) = if i=k then 1 else 0 := by
  unfold functional25
  have pk : t25^k = X^k * W25^k := by rw [factor25,mul_pow]
  rw [pk,mul_assoc]
  by_cases h : k ≤ i
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : W25 ^ k * (PowerSeries.derivative t25 * V25^(k+d+1)) =
        PowerSeries.derivative t25 * V25^(d+1) := by
      rw [add_assoc,pow_add]
      calc
        _ = (W25 * V25)^k * (PowerSeries.derivative t25 * V25^(d+1)) := by rw [mul_pow]; ring
        _ = _ := by rw [unit25,one_pow,one_mul]
    rw [e,coeff_X_pow_mul',ite_eq_left h,Nat.add_sub_cancel_left]
    cases d
    · rw [zero_add,pow_one,inverseDeriv25]
      simp [mul_assoc]
    simp [vanish25]
  rw [coeff_X_pow_mul',ite_eq_right h,ite_eq_right (by omega : i≠k)]

theorem functionalPower25 (i k : ℕ) :
    functional25 i (largeA25^k) = (k.choose i : PowerSeries ℚ) := by
  rw [show largeA25 = t25+1 from (sub_add_cancel largeA25 1).symm,add_pow]
  unfold functional25
  rw [sum_mul,map_sum]
  simp only [one_pow,mul_one]
  have step (j : ℕ) : coeff i (t25^j * (k.choose j : Bi25) *
      (PowerSeries.derivative t25 * V25^(i+1))) =
      (k.choose j : PowerSeries ℚ) * (if i=j then 1 else 0) := by
    rw [mul_comm (t25 ^ j),mul_assoc,coeff_natCast_mul,← functionalMonomial25]
    rfl
  simp only [step,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_range]
  split
  · rfl
  rw [Nat.choose_eq_zero_of_lt (by omega : k < i),Nat.cast_zero]


-- Remove successive factors of the series for an odd root.
theorem geometric25 (i k m : ℕ) :
    functional25 i (largeA25^k * largeB25^(m+1)) =
      functional25 i (largeA25^k * largeB25^m) +
      X * functional25 i (largeA25^(k+2) * largeB25^(m+1)) := by
  have q : largeA25^k * largeB25^(m+1) =
      largeA25^k * largeB25^m + Y25 * (largeA25^(k+2) * largeB25^(m+1)) := by
    linear_combination largeA25^k * largeB25^m * lawB25
  rw [q]
  unfold functional25
  rw [add_mul,map_add,mul_assoc Y25,Y25,coeff_C_mul]

theorem coeffNat25 (j a : ℕ) :
    coeff j (a : PowerSeries ℚ) = if j=0 then (a:ℚ) else 0 := by
  simpa [coeff_one, mul_ite] using
    (coeff_natCast_mul (φ:=(1 : PowerSeries ℚ)) (a:=a) (n:=j))

theorem functionalProduct25 (i j k m : ℕ) :
    coeff j (functional25 i (largeA25^k * largeB25^(m+1))) =
    ((m+j).choose j : ℚ) * (k+2*j).choose i := by
  induction j generalizing k m with
  | zero =>
    induction m with
    | zero =>
      rw [geometric25]
      simp [functionalPower25]
    | succ m ih =>
      rw [geometric25]
      simpa using ih
  | succ j jh =>
    induction m with
    | zero =>
      rw [geometric25,map_add,coeff_succ_X_mul,pow_zero,mul_one,functionalPower25,coeffNat25,
        jh (k+2) 0,show k+2+2*j = k+2*(j+1) by omega]
      simp
    | succ m mh =>
      rw [geometric25,map_add,coeff_succ_X_mul,mh,jh (k+2) (m+1),
        show k+2+2*j = k+2*(j+1) by omega,
        show m+1+j=m+(j+1) by omega,
        show m+1+(j+1)=(m+(j+1))+1 by omega,Nat.choose_succ_succ]
      push_cast
      ring

theorem coeffBin25 (i j : ℕ) :
    coeff j (coeff (i+1) (atA25 1)) =
      ((bin25 (row25 1) white25 black25 (i+1) j).card : ℚ) := by
  simp [atA25,gen25]

theorem differentiated25 :
    PowerSeries.derivative (atA25 1) =
      PowerSeries.derivative t25 * (1-Y25*(4*largeA25^3 - 3*largeA25^2)) := by
  rw [floorExplicit25,t25]
  simp only [Y25,map_sub,PowerSeries.derivative_C,PowerSeries.derivative_one,
    Derivation.leibniz,smul_eq_mul,Derivation.leibniz_pow,nsmul_eq_mul]
  norm_num
  ring

theorem extract25 (i : ℕ) :
    coeff (i+1) (atA25 1) * ((i:PowerSeries ℚ)+1) =
      functional25 i (largeA25^(i+1) * largeB25^(2*i+2)) -
      X * (4 * functional25 i (largeA25^(i+1+3) * largeB25^(2*i+2)) -
        3 * functional25 i (largeA25^(i+1+2) * largeB25^(2*i+2))) := by
  have inv : largeA25^(i+1) * largeB25^(2*i+2) * V25^(i+1) = 1 := by
    have w : W25 = largeA25 * largeB25^2 := by unfold W25;ring
    rw [show 2*i+2=2*(i+1) by omega,pow_mul,← mul_pow,← w,← mul_pow,unit25,one_pow]
  rw [← PowerSeries.coeff_derivative,differentiated25]
  let Z := PowerSeries.derivative t25 * V25^(i+1)
  let K := largeB25^(2*i+2)
  have r : PowerSeries.derivative t25 * (1-Y25*(4*largeA25^3 - 3*largeA25^2)) =
      largeA25^(i+1) * K * Z - Y25 * (4 * (largeA25^(i+1+3) * K * Z) -
        3 * (largeA25^(i+1+2) * K * Z)) := by
    unfold K Z
    linear_combination - PowerSeries.derivative t25 * (1-Y25*(4*largeA25^3 - 3*largeA25^2)) * inv
  rw [r,map_sub,Y25,coeff_C_mul,map_sub,coeff_ofNat_mul,coeff_ofNat_mul]
  rfl


theorem combine25 (i j : ℕ) :
    ((i:ℚ)+1) * ((j:ℚ)+1) * coeff j (coeff (i+1) (atA25 1)) =
      ((2*i+j+1).choose j : ℚ) * (i+2*j+1).choose i := by
  have step := congrArg (coeff (R:=ℚ) j) (extract25 i)
  rw [mul_add,mul_one,map_add,coeff_mul_natCast,map_sub,
    functionalProduct25 i j (i+1) (2*i+1),show 2*i+1+j=2*i+j+1 by omega,
    show i+1+2*j = i+2*j+1 by omega] at step
  cases j with
  | zero =>
    rw [coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,zero_mul,sub_zero] at step
    simp only [Nat.cast_zero,coeff_zero_eq_constantCoeff]
    linear_combination step
  | succ j =>
    rw [coeff_succ_X_mul,map_sub,coeff_ofNat_mul,coeff_ofNat_mul,
      functionalProduct25 i j (i+1+3) (2*i+1),functionalProduct25 i j (i+1+2) (2*i+1),
      show i+1+3+2*j=i+2*(j+1)+1+1 by omega,
      show i+1+2+2*j=i+2*(j+1)+1 by omega,
      show 2*i+1+j=2*i+j+1 by omega,
      show 2*i+(j+1)+1=2*i+j+1+1 by omega] at step
    rw [show 2*i+(j+1)+1=2*i+j+1+1 by omega]
    have a := congrArg (Nat.cast (R:=ℚ)) (Nat.add_one_mul_choose_eq (2*i+j+1) j)
    have b := congrArg (Nat.cast (R:=ℚ)) (Nat.choose_mul_succ_eq (i+2*(j+1)+1) i)
    rw [show i+2*(j+1)+1+1-i = 2*(j+1)+2 by omega] at b
    generalize (2*i+j+1).choose j = c at *
    generalize (i+2*(j+1)+1).choose i = v at *
    push_cast at a b ⊢
    linear_combination ((j:ℚ)+2) * step - (v:ℚ) * a + 2 * (c:ℚ) * b

theorem prove_claim_25 : Audit.A8255.claim_25 := by
  intro i j
  have e : {T : Tree | T ∈ leftTrees (i+1+j) ∧ (evens T).card=i+1 ∧ (odds T).card=j} =
      (↑(bin25 (row25 1) white25 black25 (i+1) j) : Set Tree) := by
    rw [← leftRow25]
    ext T
    simp only [Set.mem_ofPred_eq,mem_coe,bin25]
    constructor
    · intro k; exact mem_filter.mpr k
    intro k; exact mem_filter.mp k
  change (i+1)*(j+1) * Nat.card ↥{T : Tree | T ∈ leftTrees (i+1+j) ∧
    (evens T).card=i+1 ∧ (odds T).card=j} = _
  rw [e,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  have q := combine25 i j
  rw [coeffBin25] at q
  exact_mod_cast q

end Sub.S10389

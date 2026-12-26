import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9800

open Set
open scoped Classical

variable {L : Type} [Lattice L]

def modularLaw (L : Type) [Lattice L] : Prop :=
  ∀ a b c : L, b ≤ a → a ⊓ (b ⊔ c) = b ⊔ (a ⊓ c)

abbrev Bin (L : Type) := L → L → L

def pseudo {X : Type} [Lattice X] [BoundedOrder X] (T : Bin X) : Prop :=
  (∀ x, T ⊤ x = x) ∧ (∀ x, T ⊥ x = ⊥) ∧ (∀ x, Monotone (T x)) ∧ ∀ x y, T x y = T y x

def tnorm {X : Type} [Lattice X] [BoundedOrder X] (T : Bin X) : Prop :=
  (∀ x, T ⊤ x = x) ∧ (∀ x, Monotone (T x)) ∧ (∀ x y, T x y = T y x) ∧
    ∀ x y z, T (T x y) z = T x (T y z)

def joins (T : Bin L) := ∀ x y z, T x (y ⊔ z) = T x y ⊔ T x z

def leftC {X : Type} [CompleteLattice X] (T : Bin X) :=
  ∀ x (S : Set X), S.Nonempty → T x (sSup S) = sSup (T x '' S)

def rightC {X : Type} [CompleteLattice X] (T : Bin X) :=
  ∀ x (S : Set X), S.Nonempty → T x (sInf S) = sInf (T x '' S)

def hasLC (X : Type) [CompleteLattice X] := ∃ T : Bin X, tnorm T ∧ leftC T

def hasCont (X : Type) [CompleteLattice X] := ∃ T : Bin X, tnorm T ∧ leftC T ∧ rightC T

def hasP (X : Type) [CompleteLattice X] := ∃ T : Bin X, pseudo T ∧ leftC T

def hasJoinP (X : Type) [Lattice X] [BoundedOrder X] := ∃ T : Bin X, pseudo T ∧ joins T

theorem toPseudo [BoundedOrder L] {T : Bin L} (h : tnorm T) : pseudo T := by
  refine ⟨h.1,fun x => le_bot_iff.mp ?_,h.2.1,h.2.2.1⟩
  exact (h.2.1 ⊥ (show x ≤ ⊤ from le_top)).trans
    ((h.2.2.1 _ _).le.trans (h.1 ⊥).le)

theorem pseudo.infBound [BoundedOrder L] {T : Bin L} (h : pseudo T) (x y : L) :
    T x y ≤ x ⊓ y := by
  have le (x y : L) : T x y ≤ x :=
    (h.2.2.1 x (show y ≤ ⊤ from le_top)).trans ((h.2.2.2 _ _).le.trans (h.1 x).le)
  exact le_inf (le _ _) ((h.2.2.2 _ _).le.trans (le _ _))

variable {X : Type} [CompleteLattice X]

def oneDist (L : Type) [Lattice L] [OrderTop L] :=
  ∀ a b : L, a ⊔ b = ⊤ → ∀ c : L, c = (c ⊓ a) ⊔ (c ⊓ b)

def one_of_join_statement : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L], hasJoinP L → oneDist L

theorem one_of_join : one_of_join_statement := by
  rintro L _ _ ⟨T,t,j⟩ a b e c
  apply le_antisymm _ (sup_le inf_le_left inf_le_left)
  have l := sup_le_sup (t.infBound c a) (t.infBound c b)
  rw [← j,e,t.2.2.2,t.1] at l
  exact l

structure Chart (n : ℕ) where
  base : Fin n
  peak : Fin n
  le : Fin n → Fin n → Bool
  j : Bin (Fin n)
  m : Bin (Fin n)
  single : ∀ x, le x x ∧ le base x ∧ le x peak
  pairs : ∀ x y, (le x y → le y x → x = y) ∧
    le x (j x y) ∧ le y (j x y) ∧ le (m x y) x ∧ le (m x y) y
  trans : ∀ x y z, le x y → le y z → le x z
  upper : ∀ x y z, le x z → le y z → le (j x y) z
  lower : ∀ x y z, le x y → le x z → le x (m y z)

variable {N : ℕ}

structure Dot (C : Chart N) where
  id : Fin N
  deriving DecidableEq

variable {C : Chart N}

theorem dot_inj : Function.Injective (Dot.id (C:=C)) := by rintro ⟨x⟩ ⟨y⟩ e;cases e;rfl

instance chartLat : Lattice (Dot C) where
  le x y := C.le x.id y.id
  le_refl x := (C.single _).1
  le_trans _ _ _ := C.trans _ _ _
  le_antisymm _ _ h g := dot_inj ((C.pairs _ _).1 h g)
  sup x y := ⟨C.j x.id y.id⟩
  le_sup_left _ _ := (C.pairs _ _).2.1
  le_sup_right _ _ := (C.pairs _ _).2.2.1
  sup_le _ _ _ := C.upper _ _ _
  inf x y := ⟨C.m x.id y.id⟩
  inf_le_left _ _ := (C.pairs _ _).2.2.2.1
  inf_le_right _ _ := (C.pairs _ _).2.2.2.2
  le_inf _ _ _ := C.lower _ _ _

instance chartBounds : BoundedOrder (Dot C) where
  top := ⟨C.peak⟩
  bot := ⟨C.base⟩
  le_top _ := (C.single _).2.2
  bot_le _ := (C.single _).2.1

instance chartFinite : Finite (Dot C) := Finite.of_injective Dot.id dot_inj

def diamond (m x y c t : L) :=
  m < x ∧ m < y ∧ m < c ∧ x < t ∧ y < t ∧ c < t ∧
    x ⊓ y = m ∧ x ⊓ c = m ∧ y ⊓ c = m ∧ x ⊔ y = t ∧ x ⊔ c = t ∧ y ⊔ c = t

def wing (x t a A : L) := x < a ∧ t < A ∧ a ⊓ t = x ∧ a ⊔ t = A

def hasM3 (L : Type) [Lattice L] [OrderTop L] :=
  ∃ m x y c : L, diamond m x y c ⊤

def hasM32 (L : Type) [Lattice L] [OrderTop L] :=
  ∃ m x y c t a : L, diamond m x y c t ∧ wing x t a ⊤

def hasM34 (L : Type) [Lattice L] [OrderTop L] :=
  ∃ m x y c t a A b B : L, diamond m x y c t ∧ wing x t a A ∧ wing y t b B ∧
    A ⊓ B = t ∧ A ⊔ B = ⊤

def forbidden (L : Type) [Lattice L] [OrderTop L] := hasM3 L ∨ hasM32 L ∨ hasM34 L

theorem in_wing {x y t a A : L} (w : wing x t a A) (h : y ≤ t) :
    a ⊓ y = x ⊓ y ∧ a ⊔ (x ⊔ y) = a ⊔ y := by
  constructor
  · rw [← w.2.2.1,inf_assoc,inf_eq_right.mpr h]
  · rw [← sup_assoc,sup_eq_left.mpr w.1.le]

theorem one_excludes [OrderTop L] (h : oneDist L) (a b c m : L) (e : a ⊔ b = ⊤)
    (f : a ⊓ c = m) (g : b ⊓ c = m) (l : m < c) : False := by
  have r := h _ _ e c
  rw [inf_comm c,inf_comm c,f,g,sup_idem] at r
  exact l.ne r.symm

theorem no_patterns [OrderTop L] (h : oneDist L) : ¬ forbidden L := by
  rintro (⟨m,x,y,c,d⟩|⟨m,x,y,c,t,a,d,w⟩|⟨m,x,y,c,t,a,A,b,B,d,w,v,_,j⟩)
  · obtain ⟨_,_,l,_,_,_,_,i,k,e,_⟩ := d
    exact one_excludes h x y c m e i k l
  · obtain ⟨_,_,l,_,y',c',_,i,k,e,_⟩ := d
    have ay := (in_wing w y'.le).2.symm.trans ((congrArg (a ⊔ ·) e).trans w.2.2.2)
    exact one_excludes h a y c m ay ((in_wing w c'.le).1.trans i) k l
  · obtain ⟨_,_,l,_,_,c',_,i,k,e,_⟩ := d
    have tl : t ≤ a ⊔ b := e ▸ sup_le_sup w.1.le v.1.le
    have ab : a ⊔ b = ⊤ := by
      apply top_unique
      rw [← j,← w.2.2.2,← v.2.2.2]
      exact sup_le (sup_le le_sup_left tl) (sup_le le_sup_right tl)
    exact one_excludes h a b c m ab ((in_wing w c'.le).1.trans i) ((in_wing v c'.le).1.trans k) l

theorem equal_meets [OrderTop L] (md : modularLaw L) (nd : ¬oneDist L) :
    ∃ a b c m : L, a ⊔ b = ⊤ ∧ a ⊓ b = m ∧ a ⊓ c = m ∧ b ⊓ c = m ∧ m < c := by
  unfold oneDist at nd
  push Not at nd
  obtain ⟨x,y,j,z,n⟩ := nd
  let d := (z ⊓ x) ⊔ (z ⊓ y)
  let a := (z ⊓ y) ⊔ x
  let b := (z ⊓ x) ⊔ y
  let m := a ⊓ b
  have za : z ⊓ a = d := (md _ _ _ inf_le_left).trans (sup_comm _ _)
  have zb : z ⊓ b = d := md _ _ _ inf_le_left
  have dl : d ≤ m := le_inf (za.ge.trans inf_le_right) (zb.ge.trans inf_le_right)
  have bad : ¬ z ≤ m := fun p =>
    n ((inf_eq_left.mpr (p.trans inf_le_left)).symm.trans za)
  refine ⟨a,b,m ⊔ z,m,?_,rfl,?_,?_,lt_of_le_not_ge le_sup_left (fun l => bad (le_sup_right.trans l))⟩
  · exact top_unique (j ▸ (show x ⊔ y ≤ a ⊔ b from sup_le_sup le_sup_right le_sup_right))
  · rw [md a m z inf_le_left,inf_comm a,za,sup_eq_left.mpr dl]
  · rw [md b m z inf_le_right,inf_comm b,zb,sup_eq_left.mpr dl]

theorem make_diamond {m x y c t : L} (h : m < c)
    (xy : x ⊓ y = m) (xc : x ⊓ c = m) (yc : y ⊓ c = m)
    (s : x ⊔ y = t) (u : x ⊔ c = t) (v : y ⊔ c = t) : diamond m x y c t := by
  have mx : m ≤ x := xy.ge.trans inf_le_left
  have my : m ≤ y := xy.ge.trans inf_le_right
  have nx : ¬c ≤ x := fun e => h.not_ge ((inf_eq_right.mpr e).ge.trans xc.le)
  have ny : ¬c ≤ y := fun e => h.not_ge ((inf_eq_right.mpr e).ge.trans yc.le)
  have ct : c ≤ t := le_sup_right.trans u.le
  have xt : x ≤ t := le_sup_left.trans s.le
  have yt : y ≤ t := le_sup_right.trans s.le
  have lx : m < x := lt_of_le_not_ge mx (fun e => ny (ct.trans (s.ge.trans (sup_le (e.trans my) le_rfl))))
  refine ⟨lx,lt_of_le_not_ge my ?_,h,lt_of_le_not_ge xt (fun e => nx (ct.trans e)),
    lt_of_le_not_ge yt (fun e => ny (ct.trans e)),lt_of_le_not_ge ct ?_,xy,xc,yc,s,u,v⟩
  · intro e
    exact nx (ct.trans (s.ge.trans (sup_le le_rfl (e.trans mx))))
  · intro e
    exact lx.not_ge ((inf_eq_left.mpr (xt.trans e)).ge.trans xc.le)

theorem wing_or_eq {x t a A : L} (u : x ≤ t) (i : a ⊓ t = x) (j : a ⊔ t = A) :
    (x = a ∧ t = A) ∨ wing x t a A := by
  by_cases l : a ≤ t
  · exact Or.inl ⟨i.symm.trans (inf_eq_left.mpr l),(sup_eq_right.mpr l).symm.trans j⟩
  exact Or.inr ⟨lt_of_le_not_ge (i.ge.trans inf_le_left) (fun e => l (e.trans u)),
    lt_of_le_not_ge (le_sup_right.trans j.le) (fun e => l (le_sup_left.trans (j.le.trans e))),i,j⟩

theorem get_patterns [OrderTop L] (md : modularLaw L) (nd : ¬oneDist L) : forbidden L := by
  obtain ⟨a,b,c,m,j,ab,ac,bc,mc⟩ := equal_meets md nd
  let A := a ⊔ c
  let B := b ⊔ c
  let x := a ⊓ B
  let y := b ⊓ A
  let t := A ⊓ B
  have ca : c ≤ A := le_sup_right
  have cb : c ≤ B := le_sup_right
  have aa : a ≤ A := le_sup_left
  have bb : b ≤ B := le_sup_left
  have ct : c ≤ t := le_inf ca cb
  have jt : A ⊔ B = ⊤ := top_unique (j ▸ sup_le_sup aa bb)
  have xy : x ⊓ y = m := by
    rw [← ab]
    exact le_antisymm (inf_le_inf inf_le_left inf_le_left)
      (le_inf (le_inf inf_le_left (inf_le_right.trans bb))
        (le_inf inf_le_right (inf_le_left.trans aa)))
  have xc : x ⊓ c = m := by
    unfold x
    rw [inf_assoc,inf_eq_right.mpr cb,ac]
  have yc : y ⊓ c = m := by
    unfold y
    rw [inf_assoc,inf_eq_right.mpr ca,bc]
  have xc' : x ⊔ c = t := by
    unfold x t
    rw [inf_comm a,sup_comm _ c,← md _ c a cb,sup_comm c a,inf_comm B]
  have yc' : y ⊔ c = t := by
    unfold y t
    rw [inf_comm b,sup_comm _ c,← md _ c b ca,sup_comm c b]
  have ay : a ⊔ y = A := by
    unfold y
    rw [inf_comm b,← md _ a b aa,j,inf_top_eq]
  have yb : y ≤ B := inf_le_left.trans bb
  have xy' : x ⊔ y = t := by
    unfold x t
    rw [inf_comm a,sup_comm _ y,← md _ y a yb,sup_comm y a,ay,inf_comm B]
  have d := make_diamond mc xy xc yc xy' xc' yc'
  have i : a ⊓ t = x := by unfold t;rw [← inf_assoc,inf_eq_left.mpr aa]
  have k : b ⊓ t = y := by unfold t;rw [inf_comm A,← inf_assoc,inf_eq_left.mpr bb]
  have u : a ⊔ t = A :=
    le_antisymm (sup_le aa inf_le_left) (sup_le_sup le_rfl ct)
  have v : b ⊔ t = B :=
    le_antisymm (sup_le bb inf_le_right) (sup_le_sup le_rfl ct)
  rcases wing_or_eq (le_sup_left.trans xc'.le) i u with ⟨_,e⟩|wa <;>
    rcases wing_or_eq (le_sup_left.trans yc'.le) k v with ⟨_,f⟩|wb
  · have eq : t = ⊤ := (sup_idem (a:=t)).symm.trans ((congrArg₂ (· ⊔ ·) e f).trans jt)
    exact Or.inl ⟨m,x,y,c,eq ▸ d⟩
  · have eq : B = ⊤ := (sup_eq_right.mpr (e.ge.trans inf_le_right)).symm.trans jt
    have d' := make_diamond mc ((inf_comm _ _).trans xy) yc xc ((sup_comm _ _).trans xy') yc' xc'
    exact Or.inr (Or.inl ⟨m,y,x,c,t,b,d',eq ▸ wb⟩)
  · have eq : A = ⊤ := (sup_eq_left.mpr (f.ge.trans inf_le_left)).symm.trans jt
    exact Or.inr (Or.inl ⟨m,x,y,c,t,a,d,eq ▸ wa⟩)
  · exact Or.inr (Or.inr ⟨m,x,y,c,t,a,A,b,B,d,wa,wb,rfl,jt⟩)

def fig2small : Chart 5 where
  base := 0
  peak := 4
  le x y := Nat.testBit (![31,18,20,24,16] x) y.val
  j := ![![0,1,2,3,4],
    ![1,1,4,4,4],
    ![2,4,2,4,4],
    ![3,4,4,3,4],
    ![4,4,4,4,4]]
  m := ![![0,0,0,0,0],
    ![0,1,0,0,1],
    ![0,0,2,0,2],
    ![0,0,0,3,3],
    ![0,1,2,3,4]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def fig2mid : Chart 7 where
  base := 0
  peak := 6
  le x y := Nat.testBit (![127,114,84,88,80,96,64] x) y.val
  j := ![![0,1,2,3,4,5,6],
    ![1,1,4,4,4,5,6],
    ![2,4,2,4,4,6,6],
    ![3,4,4,3,4,6,6],
    ![4,4,4,4,4,6,6],
    ![5,5,6,6,6,5,6],
    ![6,6,6,6,6,6,6]]
  m := ![![0,0,0,0,0,0,0],
    ![0,1,0,0,1,1,1],
    ![0,0,2,0,2,0,2],
    ![0,0,0,3,3,0,3],
    ![0,1,2,3,4,1,4],
    ![0,1,0,0,1,5,5],
    ![0,1,2,3,4,5,6]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

def fig2large : Chart 10 where
  base := 0
  peak := 9
  le x y := Nat.testBit (![1023,882,980,856,848,608,576,896,768,512] x) y.val
  j := ![![0,1,2,3,4,5,6,7,8,9],
    ![1,1,4,4,4,5,6,8,8,9],
    ![2,4,2,4,4,6,6,7,8,9],
    ![3,4,4,3,4,6,6,8,8,9],
    ![4,4,4,4,4,6,6,8,8,9],
    ![5,5,6,6,6,5,6,9,9,9],
    ![6,6,6,6,6,6,6,9,9,9],
    ![7,8,7,8,8,9,9,7,8,9],
    ![8,8,8,8,8,9,9,8,8,9],
    ![9,9,9,9,9,9,9,9,9,9]]
  m := ![![0,0,0,0,0,0,0,0,0,0],
    ![0,1,0,0,1,1,1,0,1,1],
    ![0,0,2,0,2,0,2,2,2,2],
    ![0,0,0,3,3,0,3,0,3,3],
    ![0,1,2,3,4,1,4,2,4,4],
    ![0,1,0,0,1,5,5,0,1,5],
    ![0,1,2,3,4,5,6,2,4,6],
    ![0,0,2,0,2,0,2,7,7,7],
    ![0,1,2,3,4,1,4,7,8,8],
    ![0,1,2,3,4,5,6,7,8,9]]
  single := by decide +kernel
  pairs := by decide +kernel
  trans := by decide +kernel
  upper := by decide +kernel
  lower := by decide +kernel

theorem chartMod (C : Chart N)
    (h : ∀ a b c, C.le b a → C.m a (C.j b c) = C.j b (C.m a c)) :
    modularLaw (Dot C) := fun _ _ _ e => dot_inj (h _ _ _ e)

theorem chartLT (C : Chart N) (x y : Fin N) (e : C.le x y ∧ ¬C.le y x) :
    (⟨x⟩ : Dot C) < ⟨y⟩ := e

theorem small_pattern : hasM3 (Dot fig2small) := by
  exact ⟨⟨0⟩,⟨1⟩,⟨2⟩,⟨3⟩,make_diamond (chartLT _ 0 3 (by decide +kernel)) rfl rfl rfl rfl rfl rfl⟩

theorem mid_pattern : hasM32 (Dot fig2mid) := by
  exact ⟨⟨0⟩,⟨1⟩,⟨2⟩,⟨3⟩,⟨4⟩,⟨5⟩,
    make_diamond (chartLT _ 0 3 (by decide +kernel)) rfl rfl rfl rfl rfl rfl,
    chartLT _ 1 5 (by decide +kernel),chartLT _ 4 6 (by decide +kernel),rfl,rfl⟩

theorem large_pattern : hasM34 (Dot fig2large) := by
  exact ⟨⟨0⟩,⟨1⟩,⟨2⟩,⟨3⟩,⟨4⟩,⟨5⟩,⟨6⟩,⟨7⟩,⟨8⟩,
    make_diamond (chartLT _ 0 3 (by decide +kernel)) rfl rfl rfl rfl rfl rfl,
    ⟨chartLT _ 1 5 (by decide +kernel),chartLT _ 4 6 (by decide +kernel),rfl,rfl⟩,
    ⟨chartLT _ 2 7 (by decide +kernel),chartLT _ 4 8 (by decide +kernel),rfl,rfl⟩,rfl,rfl⟩

-- The vertices follow the actual cover diagrams of Figure 2. The order of the
-- inner diamond is m, x, y, c, t with the two lateral points x and y.
-- For the middle figure append a, top. For the last append a, A, b, B, top.
-- A copy preserves all joins and meets and the ambient top. Its bottom may
-- be any element, and no preservation of covers in the ambient lattice is assumed.
def Copy (C : Chart N) (X : Type) [Lattice X] [OrderTop X] :=
  ∃ f : Dot C → X, Function.Injective f ∧ f ⊤ = ⊤ ∧
    (∀ i j, f (i ⊓ j) = f i ⊓ f j) ∧ (∀ i j, f (i ⊔ j) = f i ⊔ f j)

def hasFigure (X : Type) [Lattice X] [OrderTop X] :=
  Copy fig2small X ∨ Copy fig2mid X ∨ Copy fig2large X

theorem copyOne [OrderTop L] (h : Copy C L) (d : oneDist L) : oneDist (Dot C) := by
  obtain ⟨f,i,t,m,j⟩ := h
  intro x y p c
  apply i
  rw [j,m,m]
  exact d _ _ ((j x y).symm.trans ((congrArg f p).trans t)) _

def Cell (x y d u : L) := x ≠ y ∧ x ⊓ y = d ∧ x ⊔ y = u

theorem chainCell {x y : L} (h : x < y) : Cell x y x y :=
  ⟨h.ne,inf_eq_left.mpr h.le,sup_eq_right.mpr h.le⟩

theorem splitCell {x y d u : L} (h : d < x) (m : x ⊓ y = d) (j : x ⊔ y = u) :
    Cell x y d u := by
  refine ⟨?_,m,j⟩
  rintro rfl
  rw [inf_idem] at m
  exact h.ne m.symm

theorem pairEmbedding [OrderTop L] (C : Chart N) (F : Fin N → L)
    (peak : F C.peak = ⊤)
    (p : ∀ i j : Fin N, i < j → Cell (F i) (F j) (F (C.m i j)) (F (C.j i j))) : Copy C L := by
  let f : Dot C → L := fun i => F i.id
  have q (i j : Dot C) : (f i = f j → i = j) ∧ f (i ⊓ j) = f i ⊓ f j ∧ f (i ⊔ j) = f i ⊔ f j := by
    rcases lt_trichotomy i.id j.id with h|h|h
    · obtain ⟨a,b,c⟩ := p _ _ h
      exact ⟨fun e => False.elim (a e), b.symm, c.symm⟩
    · obtain rfl := dot_inj h
      simp
    · obtain ⟨a,b,c⟩ := p _ _ h
      rw [inf_comm i j,inf_comm (f i) (f j),sup_comm i j,sup_comm (f i) (f j)]
      exact ⟨fun e => False.elim (a e.symm), b.symm, c.symm⟩
  exact ⟨f,fun _ _ e => (q _ _).1 e,peak,fun i j => (q i j).2.1,fun i j => (q i j).2.2⟩

theorem emptyRow {P : Fin 0 → Prop} : ∀ i, P i := fun i => Fin.elim0 i

theorem nextRow {P : Fin (N+1) → Prop} (p : P 0) (q : ∀ i : Fin N, P i.succ) : ∀ i, P i :=
  Fin.cases p q

theorem emptyTriangle {P : Fin 0 → Fin 0 → Prop} : ∀ i j, i < j → P i j :=
  fun i => Fin.elim0 i

theorem nextTriangle {P : Fin (N+1) → Fin (N+1) → Prop}
    (p : ∀ j : Fin N, P 0 j.succ)
    (q : ∀ i j : Fin N, i < j → P i.succ j.succ) :
    ∀ i j, i < j → P i j := by
  intro i j
  induction j using Fin.cases with
  | zero => exact fun h => False.elim ((Fin.not_lt_zero i) h)
  | succ j =>
    induction i using Fin.cases with
    | zero => exact fun _ => p j
    | succ i => exact fun h => q _ _ (Fin.succ_lt_succ_iff.mp h)

theorem outer_lt {x t a A : L} (w : wing x t a A) (l : x < t) : a < A := by
  have z := w.2.2.2
  refine lt_of_le_of_ne (z ▸ le_sup_left : a ≤ A) ?_
  intro h
  have b : t ≤ a := by rw [h];exact w.2.1.le
  exact l.ne (w.2.2.1.symm.trans (inf_eq_right.mpr b))

theorem across {x y t a A m : L} (w : wing x t a A) (l : y ≤ t)
    (b : m < y) (r : x ⊓ y = m) (s : x ⊔ y = t) : Cell y a m A := by
  obtain ⟨p,q⟩ := in_wing w l
  apply splitCell b
  · exact (inf_comm _ _).trans (p.trans r)
  rw [sup_comm y a,← q,s,w.2.2.2]

theorem topWing {x t a A : L} (w : wing x t a A) (l : x < t) : Cell t a x A :=
  splitCell l ((inf_comm _ _).trans w.2.2.1) ((sup_comm _ _).trans w.2.2.2)

theorem crossover {x t a A B P : L} (w : wing x t a A) (atA : a ≤ A)
    (m : A ⊓ B = t) (j : A ⊔ B = P) : Cell a B x P := by
  have tB : t ≤ B := m ▸ inf_le_right
  apply splitCell w.1
  · rw [← w.2.2.1,← m,← inf_assoc,inf_eq_left.mpr atA]
  rw [← j,← w.2.2.2,sup_assoc,sup_eq_right.mpr tB]

theorem bothSides {x y t a A b B m P : L}
    (w : wing x t a A) (v : wing y t b B) (ab : Cell a B x P)
    (bt : b ≤ B) (xy : x ⊔ y = t) (xb : Cell x b m B)
    (lo : m < a) (hi : A ⊔ B = P) : Cell a b m P := by
  have lead : t ≤ a ⊔ b := xy ▸ sup_le_sup w.1.le v.1.le
  apply splitCell lo
  · rw [← xb.2.1,← ab.2.1,inf_assoc,inf_eq_right.mpr bt]
  apply le_antisymm
  · exact (sup_le_sup (show a ≤ A by rw [← w.2.2.2];exact le_sup_left) bt).trans hi.le
  rw [← hi,← w.2.2.2,← v.2.2.2]
  exact sup_le (sup_le le_sup_left lead) (sup_le le_sup_right lead)

theorem smallCopy [OrderTop L] (h : hasM3 L) : Copy fig2small L := by
  obtain ⟨m,x,y,c,⟨l01,l02,l03,l14,l24,l34,m12,m13,m23,j12,j13,j23⟩⟩ := h
  apply pairEmbedding fig2small ![m,x,y,c,⊤] rfl
  refine nextTriangle ?_ ?_
  · exact (nextRow (chainCell l01) (nextRow (chainCell l02) (nextRow (chainCell l03) (nextRow (chainCell (l03.trans l34)) emptyRow))))
  refine nextTriangle ?_ ?_
  · exact (nextRow (splitCell l01 m12 j12) (nextRow (splitCell l01 m13 j13) (nextRow (chainCell l14) emptyRow)))
  refine nextTriangle ?_ ?_
  · exact (nextRow (splitCell l02 m23 j23) (nextRow (chainCell l24) emptyRow))
  refine nextTriangle ?_ ?_
  · exact (nextRow (chainCell l34) emptyRow)
  refine nextTriangle ?_ ?_
  · exact emptyRow
  exact emptyTriangle

theorem middleCopy [OrderTop L] (h : hasM32 L) : Copy fig2mid L := by
  obtain ⟨m,x,y,c,t,a,⟨l01,l02,l03,l14,l24,l34,m12,m13,m23,j12,j13,j23⟩,w⟩ := h
  have l15 := w.1
  have l46 := w.2.1
  have l56 := outer_lt w l14
  apply pairEmbedding fig2mid ![m,x,y,c,t,a,⊤] rfl
  refine nextTriangle ?_ ?_
  · exact (nextRow (chainCell l01) (nextRow (chainCell l02) (nextRow (chainCell l03) (nextRow (chainCell (l03.trans l34)) (nextRow (chainCell (l01.trans l15)) (nextRow (chainCell (l03.trans (l34.trans l46))) emptyRow))))))
  refine nextTriangle ?_ ?_
  · exact (nextRow (splitCell l01 m12 j12) (nextRow (splitCell l01 m13 j13) (nextRow (chainCell l14) (nextRow (chainCell l15) (nextRow (chainCell (l15.trans l56)) emptyRow)))))
  refine nextTriangle ?_ ?_
  · exact (nextRow (splitCell l02 m23 j23) (nextRow (chainCell l24) (nextRow (across w l24.le l02 m12 j12) (nextRow (chainCell (l24.trans l46)) emptyRow))))
  refine nextTriangle ?_ ?_
  · exact (nextRow (chainCell l34) (nextRow (across w l34.le l03 m13 j13) (nextRow (chainCell (l34.trans l46)) emptyRow)))
  refine nextTriangle ?_ ?_
  · exact (nextRow (topWing w l14) (nextRow (chainCell l46) emptyRow))
  refine nextTriangle ?_ ?_
  · exact (nextRow (chainCell l56) emptyRow)
  refine nextTriangle ?_ ?_
  · exact emptyRow
  exact emptyTriangle

theorem largeCopy [OrderTop L] (h : hasM34 L) : Copy fig2large L := by
  obtain ⟨m,x,y,c,t,a,A,b,B,⟨l01,l02,l03,l14,l24,l34,m12,m13,m23,j12,j13,j23⟩,w,v,ab,hi⟩ := h
  have l15 := w.1
  have l46 := w.2.1
  have l56 := outer_lt w l14

  have l27 := v.1
  have l48 := v.2.1
  have l78 := outer_lt v l24
  have l69 : A < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro z
    rw [z,top_inf_eq] at ab
    exact l48.ne ab.symm
  have l89 : B < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro z
    rw [z,inf_top_eq] at ab
    exact l46.ne ab.symm
  have p17 := across v l14.le l01 ((inf_comm _ _).trans m12) ((sup_comm _ _).trans j12)
  have p58 := crossover w l56.le ab hi
  have p76 := crossover v l78.le ((inf_comm _ _).trans ab) ((sup_comm _ _).trans hi)
  have p67 : Cell A b y ⊤ :=
    ⟨p76.1.symm,(inf_comm _ _).trans p76.2.1,(sup_comm _ _).trans p76.2.2⟩
  apply pairEmbedding fig2large ![m,x,y,c,t,a,A,b,B,⊤] rfl
  refine nextTriangle ?_ ?_
  · exact (nextRow (chainCell l01) (nextRow (chainCell l02) (nextRow (chainCell l03) (nextRow (chainCell (l03.trans l34)) (nextRow (chainCell (l01.trans l15)) (nextRow (chainCell (l03.trans (l34.trans l46))) (nextRow (chainCell (l02.trans l27)) (nextRow (chainCell (l03.trans (l34.trans l48))) (nextRow (chainCell (l03.trans (l34.trans (l48.trans l89)))) emptyRow)))))))))
  refine nextTriangle ?_ ?_
  · exact (nextRow (splitCell l01 m12 j12) (nextRow (splitCell l01 m13 j13) (nextRow (chainCell l14) (nextRow (chainCell l15) (nextRow (chainCell (l15.trans l56)) (nextRow (p17) (nextRow (chainCell (l14.trans l48)) (nextRow (chainCell (l15.trans (l56.trans l69))) emptyRow))))))))
  refine nextTriangle ?_ ?_
  · exact (nextRow (splitCell l02 m23 j23) (nextRow (chainCell l24) (nextRow (across w l24.le l02 m12 j12) (nextRow (chainCell (l24.trans l46)) (nextRow (chainCell l27) (nextRow (chainCell (l27.trans l78)) (nextRow (chainCell (l27.trans (l78.trans l89))) emptyRow)))))))
  refine nextTriangle ?_ ?_
  · exact (nextRow (chainCell l34) (nextRow (across w l34.le l03 m13 j13) (nextRow (chainCell (l34.trans l46)) (nextRow (across v l34.le l03 m23 j23) (nextRow (chainCell (l34.trans l48)) (nextRow (chainCell (l34.trans (l48.trans l89))) emptyRow))))))
  refine nextTriangle ?_ ?_
  · exact (nextRow (topWing w l14) (nextRow (chainCell l46) (nextRow (topWing v l24) (nextRow (chainCell l48) (nextRow (chainCell (l48.trans l89)) emptyRow)))))
  refine nextTriangle ?_ ?_
  · exact (nextRow (chainCell l56) (nextRow (bothSides w v p58 l78.le j12 p17 (l01.trans l15) hi) (nextRow (p58) (nextRow (chainCell (l56.trans l69)) emptyRow))))
  refine nextTriangle ?_ ?_
  · exact (nextRow (p67) (nextRow (splitCell l46 ab hi) (nextRow (chainCell l69) emptyRow)))
  refine nextTriangle ?_ ?_
  · exact (nextRow (chainCell l78) (nextRow (chainCell (l78.trans l89)) emptyRow))
  refine nextTriangle ?_ ?_
  · exact (nextRow (chainCell l89) emptyRow)
  refine nextTriangle ?_ ?_
  · exact emptyRow
  exact emptyTriangle

theorem forbiddenCopies [OrderTop L] : forbidden L → hasFigure L := by
  rintro (s|m|l)
  · exact .inl (smallCopy s)
  · exact .inr (.inl (middleCopy m))
  · exact .inr (.inr (largeCopy l))

theorem copiesNotOne [OrderTop L] (g : oneDist L) : ¬hasFigure L := by
  rintro (s|m|l)
  · exact no_patterns (copyOne s g) (.inl small_pattern)
  · exact no_patterns (copyOne m g) (.inr (.inl mid_pattern))
  · exact no_patterns (copyOne l g) (.inr (.inr large_pattern))

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [OrderTop L] [Nontrivial L] [Finite L],
    modularLaw L → (oneDist L ↔ ¬hasFigure L)

theorem prove_claim_1 : claim_1 :=
  fun _ _ _ _ _ md => ⟨copiesNotOne,fun h => by_contra fun n =>
    h (forbiddenCopies (get_patterns md n))⟩

-- [REPAIR] IMPLICIT_GUARD: BoundedOrder names the existing bottom as well
-- as the top. Every finite nonempty lattice has a bottom, used by T1.
-- No ambient bottom is required to lie in any of the embedded sublattices.
def claim_2 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] [Finite L],
    modularLaw L → (hasJoinP L ∨ ∃ T : Bin L, tnorm T ∧ joins T) → ¬hasFigure L

theorem prove_claim_2 : claim_2 := by
  intro L _ _ _ _ md h
  apply (prove_claim_1 _ md).mp
  apply one_of_join
  rcases h with e|⟨T,t,j⟩
  · exact e
  · exact ⟨T,toPseudo t,j⟩

def claim_3 : Prop :=
  (modularLaw (Dot fig2small) ∧ ¬oneDist (Dot fig2small)) ∧
  (modularLaw (Dot fig2mid) ∧ ¬oneDist (Dot fig2mid)) ∧
  (modularLaw (Dot fig2large) ∧ ¬oneDist (Dot fig2large))

theorem prove_claim_3 : claim_3 :=
  ⟨⟨chartMod _ (by decide +kernel),fun h => no_patterns h (Or.inl small_pattern)⟩,
    ⟨chartMod _ (by decide +kernel),fun h => no_patterns h (Or.inr (Or.inl mid_pattern))⟩,
    ⟨chartMod _ (by decide +kernel),fun h => no_patterns h (Or.inr (Or.inr large_pattern))⟩⟩

end Audit.A9800

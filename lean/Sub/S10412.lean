import Mathlib
import Audit.A8199

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10412

open Audit.A8199
open scoped Classical

-- Index each finite family by the even and odd lengths e and o, the number n
-- of marks 2 after deleting odds, and w, the sum of the integer halves.
-- U starts with no preceding even part. V starts with one carrying mark 1.
abbrev CountFn := ℤ → ℤ → ℤ → ℤ → ℤ

structure Rec (U V : CountFn) : Prop where
  void : ∀ e n o w, (e<0 ∨ n<0 ∨ o<0 ∨ w<0 ∨ (e=0 ∧ n>0)) →
    U e n o w = 0 ∧ V e n o w = 0
  u : ∀ e n o w, U e n o w =
    U e n o (w-e) + V (e-1) n o (w-e) + U (e-2) (n-1) o (w-2*e+2)
  v : ∀ e n o w, V e n o w =
    U e n o (w-e) + U (e-1) (n-1) o (w-2*e+1) + V (e-2) (n-1) o (w-2*e+1)
  oddU : ∀ e n o w, U e n o w = U e n o (w-o) + U e n (o-1) (w-o+1)
  oddV : ∀ e n o w, V e n o w = V e n o (w-o) + V e n (o-1) (w-o+1)

variable {U V : CountFn}

theorem exchangeRec (r : Rec U V) (e n o w : ℤ) :
    U e n o (w-n) = U e n o (w-e) + V (e-1) n o (w-e) ∧
    V e n o (w-n) = U e n o (w-e) + U (e-1) (n-1) o (w-2*e) := by
  induction w using WellFounded.induction (measure (fun x : ℤ => x.toNat)).wf generalizing e n with
  | h w ih =>
    by_cases neg : n < 0 ∨ e < 0 ∨ (e=0 ∧ n>0)
    · rw [(r.void e n o (w-n) (by omega)).1,(r.void e n o (w-n) (by omega)).2,
        (r.void e n o (w-e) (by omega)).1,(r.void (e-1) n o (w-e) (by omega)).2,
        (r.void (e-1) (n-1) o (w-2*e) (by omega)).1]
      omega
    by_cases z : n=0
    · subst n
      rw [sub_zero]
      have u := r.u e 0 o w
      have v := r.v e 0 o w
      rw [(r.void (e-2) (0-1) o (w-2*e+2) (by omega)).1] at u
      rw [(r.void (e-1) (0-1) o (w-2*e+1) (by omega)).1,
        (r.void (e-2) (0-1) o (w-2*e+1) (by omega)).2] at v
      rw [(r.void (e-1) (0-1) o (w-2*e) (by omega)).1]
      omega
    by_cases small : w ≤ 0
    · rw [(r.void e n o (w-n) (by omega)).1,(r.void e n o (w-n) (by omega)).2,
        (r.void e n o (w-e) (by omega)).1,(r.void (e-1) n o (w-e) (by omega)).2,
        (r.void (e-1) (n-1) o (w-2*e) (by omega)).1]
      omega
    have l : 0 < e := by omega
    have first := (ih (w-e) (by change (w-e).toNat < w.toNat;omega) e n).1
    have back := r.u e n o (w-e)
    constructor
    · have uk := r.u e n o (w-n)
      have prev := (ih (w-e) (by change (w-e).toNat < w.toNat;omega) (e-1) n).2
      have old := (ih (w-2*e+1) (by change (w-2*e+1).toNat < w.toNat;omega) (e-2) (n-1)).1
      have vk := r.v (e-1) n o (w-e)
      grind
    have vk := r.v e n o (w-n)
    have prev := (ih (w-2*e) (by change (w-2*e).toNat < w.toNat;omega) (e-2) (n-1)).2
    have old := (ih (w-2*e) (by change (w-2*e).toNat < w.toNat;omega) (e-1) (n-1)).1
    have uk := r.u (e-1) (n-1) o (w-2*e)
    grind

-- Shifting each of o odd parts up by 2n adds n*o to w.
def liftCount (U : CountFn) : CountFn := fun e n o w => U e n o (w-n*o)

structure Mixed (U V : CountFn) : Prop where
  u : ∀ e n o w, U e n o w =
    U e n o (w-e-o) + U e n (o-1) (w-e-o+1) +
    V (e-1) n o (w-e-o) + V (e-1) n (o-1) (w-e-o+1) +
    U (e-2) (n-1) o (w-2*e-2*o+2)
  v : ∀ e n o w, V e n o w =
    U e n o (w-e-o) + U e n (o-1) (w-e-o+1) +
    U (e-1) (n-1) o (w-2*e-2*o+1) + U (e-1) (n-1) (o-1) (w-2*e-2*o+2) +
    V (e-2) (n-1) o (w-2*e-2*o+1)

theorem liftRec (r : Rec U V) : Mixed (liftCount U) (liftCount V) := by
  constructor
  · intro e n o w
    unfold liftCount
    have split := r.oddU e n o (w-n*o)
    have base := r.u e n o (w-n*o-o)
    have step := (exchangeRec r e n (o-1) (w-n*o-o+1+n)).1
    grind
  intro e n o w
  unfold liftCount
  have split := r.oddV e n o (w-n*o)
  have base := r.v e n o (w-n*o-o)
  have step := (exchangeRec r e n (o-1) (w-n*o-o+1+n)).2
  grind

abbrev Tape := List (ℕ × ℕ)
abbrev DoubleTape := Tape × Tape

-- In position m the two entries count 2m+1 and 2m+2 respectively.
-- State 0 denotes no preceding even part, states 1 and 2 are alternating
-- singleton marks in the even-only tape, and 3 denotes a double.
def cap (s : ℕ) := if s=0 then 0 else if s=3 then 2 else 1
def nextState (s y : ℕ) := if y=0 then 0 else if y=2 then 3 else if s=1 then 2 else 1
def pairNum (s y : ℕ) : ℤ := if y=2 ∨ (s=1 ∧ y=1) then 1 else 0

def allowed (pair : Bool) (s x y : ℕ) :=
  x ≤ 1 ∧ cap s+x+y ≤ 2 ∧ (pair=true → x=0)

def fits (pair : Bool) : ℕ → Tape → Prop
  | _, [] => True
  | s,(x,y)::l => (l≠[] ∨ x+y ≠ 0) ∧ allowed pair s x y ∧ fits pair (nextState s y) l

def ec : Tape → ℤ
  | [] => 0
  | (_,y)::l => y + ec l
def oc : Tape → ℤ
  | [] => 0
  | (x,_)::l => x + oc l
def pc : ℕ → Tape → ℤ
  | _,[] => 0
  | s,(_,y)::l => pairNum s y + pc (nextState s y) l
def half : Tape → ℤ
  | [] => 0
  | (_,y)::l => y + ec l + oc l + half l

def digit : Tape → ℕ × ℕ
  | [] => (0,0)
  | c::_ => c

def build (x y : ℕ) (l : Tape) : Tape :=
  if l=[] ∧ x+y=0 then [] else (x,y)::l

variable {s x y : ℕ} {l m : Tape} {pair : Bool} {e n o w : ℤ}

theorem buildDigit (l : Tape) : build (digit l).1 (digit l).2 l.tail = l ↔
    (l=[] ∨ l.tail ≠ [] ∨ (digit l).1 + (digit l).2 ≠ 0) := by
  rcases l with _|⟨x,y⟩
  · simp [build,digit]
  simp [build,digit]
  grind

theorem splitDigit (x y : ℕ) (l : Tape) :
    digit (build x y l) = (x,y) ∧ (build x y l).tail=l := by
  unfold build
  split
  · rename_i g
    obtain ⟨rfl,e⟩ := g
    simp [digit,show x=0 by omega,show y=0 by omega]
  exact ⟨rfl,rfl⟩

theorem fitsBuild (pair : Bool) (s x y : ℕ) (l : Tape) :
    fits pair s (build x y l) ↔ allowed pair s x y ∧ fits pair (nextState s y) l := by
  unfold build
  split
  · rename_i g
    obtain ⟨rfl,e⟩ := g
    simp [fits,allowed,cap,show x=0 by omega,show y=0 by omega]
    split_ifs <;> omega
  rename_i g
  rw [fits]
  exact and_iff_right (by tauto)

theorem fitsDigit (h : fits pair s l) :
    build (digit l).1 (digit l).2 l.tail=l ∧ allowed pair s (digit l).1 (digit l).2 ∧
    fits pair (nextState s (digit l).2) l.tail := by
  have f : build (digit l).1 (digit l).2 l.tail=l := by
    rw [buildDigit]
    rcases l with _|⟨x,y⟩
    · exact Or.inl rfl
    rw [fits] at h
    exact Or.inr h.1
  exact ⟨f,(fitsBuild _ _ _ _ _).mp (by rwa [f])⟩

theorem statsBuild (s x y : ℕ) (l : Tape) :
    ec (build x y l) = y + ec l ∧ oc (build x y l) = x + oc l ∧
    pc s (build x y l) = pairNum s y + pc (nextState s y) l ∧
    half (build x y l) = y + ec l + oc l + half l := by
  unfold build
  split
  · rename_i g
    obtain ⟨rfl,e⟩ := g
    simp [ec,oc,pc,half,pairNum,show x=0 by omega,show y=0 by omega]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem goodStats (h : fits pair s l) :
    0 ≤ ec l ∧ 0 ≤ oc l ∧ 0 ≤ pc s l ∧ pc s l ≤ ec l ∧ 0 ≤ half l ∧
    (l ≠ [] → 0 < ec l + oc l) ∧ (l.length:ℤ) ≤ half l+1 ∧
    (pair=true → oc l = 0) ∧ (∀ c ∈ l, c.1 ≤ 1 ∧ c.2 ≤ 2) := by
  induction l generalizing s with
  | nil => simp [ec,oc,pc,half]
  | cons z l ih =>
    obtain ⟨x,y⟩ := z
    rw [fits] at h
    obtain ⟨g,⟨xu,xy,np⟩,tail⟩ := h
    obtain ⟨a,b,c,d,f,q,m,z,all⟩ := ih tail
    have range : 0 ≤ pairNum s y ∧ pairNum s y ≤ y := by
      unfold pairNum
      split <;> omega
    have delta : (l.length:ℤ) ≤ half l+ec l+oc l := by
      by_cases eq : l=[]
      · simp [eq,half,ec,oc]
      have := q eq
      omega
    simp only [ec,oc,pc,half,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine ⟨by omega,by omega,by omega,by omega,by omega,?_,by omega,?_,?_⟩
    · intro _
      rcases g with g|g
      · have := q g
        omega
      omega
    · intro hp
      rw [np hp,z hp]
      simp
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · dsimp;omega
    exact all _ m

theorem finiteTape (u : ℕ) :
    Set.Finite {l : Tape | l.length ≤ u ∧ ∀ c ∈ l, c.1 ≤ 1 ∧ c.2 ≤ 2} := by
  induction u with
  | zero => exact (Set.finite_singleton ([] : Tape)).subset (by rintro l ⟨le,_⟩;simpa using le)
  | succ u ih =>
    have f := (((Set.finite_Iic 1).prod (Set.finite_Iic 2)).prod ih).image
      (fun x : (ℕ × ℕ) × Tape => x.1::x.2)
    apply (f.insert []).subset
    rintro (_|⟨⟨x,y⟩,l⟩) h
    · exact Set.mem_insert _ _
    obtain ⟨le,all⟩ := h
    have z := all (x,y) (by simp)
    exact Set.mem_insert_of_mem _ ⟨((x,y),l),⟨z,by simpa using le,fun c m =>
      all c (List.mem_cons_of_mem _ m)⟩,rfl⟩

-- The first list encodes even parts only in the paired case and all parts
-- in the mixed case. The second list holds the unshifted odd parts, or is empty.
def pack (pair : Bool) (s : ℕ) (e n o w : ℤ) : Set DoubleTape :=
  {z | fits pair s z.1 ∧ fits false 0 z.2 ∧ ec z.2=0 ∧ (pair=false → z.2=[]) ∧
    ec z.1=e ∧ pc s z.1=n ∧ oc z.1+oc z.2=o ∧ half z.1+half z.2=w}

noncomputable def times (pair : Bool) (s : ℕ) : CountFn := fun e n o w => (pack pair s e n o w).ncard

theorem packFinite : (pack pair s e n o w).Finite := by
  apply ((finiteTape (w+1).toNat).prod (finiteTape (w+1).toNat)).subset
  rintro ⟨l,m⟩ ⟨h,g,_,_,_,_,_,eq⟩
  obtain ⟨_,_,_,_,lo,_,sz,_,all⟩ := goodStats h
  obtain ⟨_,_,_,_,lo',_,sz',_,all'⟩ := goodStats g
  dsimp only at lo lo' sz sz' eq
  exact ⟨⟨by dsimp;omega,all⟩,⟨by dsimp;omega,all'⟩⟩

theorem timesZero (p : Bool) (s : ℕ) (e n o w : ℤ)
    (bad : e<0 ∨ n<0 ∨ o<0 ∨ w<0 ∨ (e=0 ∧ n>0)) : times p s e n o w=0 := by
  have emp : pack p s e n o w=∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨h,g,_,_,ec,pc,oc,eq⟩
    obtain ⟨_,_,_,_,_,_⟩ := goodStats h
    obtain ⟨_,_,_,_,_,_⟩ := goodStats g
    omega
  simp [times,emp]

theorem timesBase (p : Bool) (s : ℕ) (n w : ℤ) :
    times p s 0 n 0 w = if n=0 ∧ w=0 then 1 else 0 := by
  have eq : pack p s 0 n 0 w=if n=0 ∧ w=0 then {([],[])} else ∅ := by
    ext z
    constructor
    · rintro ⟨h,g,ec',_,ee,pp,oo,eq⟩
      obtain ⟨_,_,_,_,_,u,_⟩ := goodStats h
      obtain ⟨_,_,_,_,_,v,_⟩ := goodStats g
      have x : z.1=[] := by by_contra bad;have := u bad;omega
      have y : z.2=[] := by by_contra bad;have := v bad;omega
      simp [x,y,half] at eq
      simp [x,pc] at pp
      simp [←pp,←eq,Prod.ext_iff,x,y]
    split
    · rename_i h
      rintro rfl
      simp [pack,fits,ec,pc,oc,half,h.1,h.2]
    simp
  unfold times
  rw [eq]
  split <;> simp

def selected (P : Set DoubleTape) (f : DoubleTape → Prop) := {z | z ∈ P ∧ f z}

theorem splitCard {P : Set DoubleTape} (hp : P.Finite) (f : DoubleTape → Prop) :
    (P.ncard:ℤ) = (selected P f).ncard + ((selected P (fun z => ¬ f z)).ncard:ℤ) := by
  have eq : P = selected P f ∪ selected P (fun z => ¬ f z) := by ext; simp [selected]; tauto
  have dis : Disjoint (selected P f) (selected P (fun z => ¬ f z)) :=
    Set.disjoint_left.mpr fun _ x y => y.2 x.2
  conv => lhs; rw [eq]
  rw [Set.ncard_union_eq dis (hp.subset (fun _ m => m.1)) (hp.subset (fun _ m => m.1))]
  simp

def pushFirst (x y : ℕ) (z : DoubleTape) : DoubleTape := (build x y z.1,z.2)
def pushLast (x : ℕ) (z : DoubleTape) : DoubleTape := (z.1,build x 0 z.2)
def cut (pair : Bool) (e o : ℤ) (x : ℕ) := if pair then e else e+o-x

theorem pushIff (h : allowed pair s x y) (z : DoubleTape) :
    pushFirst x y z ∈ pack pair s e n o w ↔
    z ∈ pack pair (nextState s y) (e-y) (n-pairNum s y) (o-x) (w-cut pair e o x) := by
  obtain ⟨l,m⟩ := z
  obtain ⟨E,O,N,W⟩ := statsBuild s x y l
  simp only [pushFirst,pack,Set.mem_ofPred_eq,fitsBuild,h,true_and,E,O,N,W]
  unfold cut
  constructor
  · rintro ⟨f,g,c,z,a,b,d,w⟩
    refine ⟨f,g,c,z,by omega,by omega,by omega,?_⟩
    cases pair
    · have := z rfl
      subst m
      simp only [oc,half,Bool.false_eq_true,ite_false] at *
      omega
    have := (goodStats f).2.2.2.2.2.2.2.1 rfl
    simp
    omega
  rintro ⟨f,g,c,z,a,b,d,w⟩
  refine ⟨f,g,c,z,by omega,by omega,by omega,?_⟩
  cases pair
  · have := z rfl
    subst m
    simp only [oc,half,Bool.false_eq_true,ite_false] at *
    omega
  have := (goodStats f).2.2.2.2.2.2.2.1 rfl
  simp at w
  omega

theorem pushLastIff (h : x ≤ 1) (z : DoubleTape) :
    pushLast x z ∈ pack true s e n o w ↔ z ∈ pack true s e n (o-x) (w-o+x) := by
  obtain ⟨l,m⟩ := z
  obtain ⟨E,O,N,W⟩ := statsBuild 0 x 0 m
  have g : allowed false 0 x 0 := by simp [allowed,cap,h];omega
  simp only [pushLast,pack,Set.mem_ofPred_eq,fitsBuild,g,true_and,E,O,W,nextState,ite_true]
  have aux : fits true s l → oc l=0 := fun hl => (goodStats hl).2.2.2.2.2.2.2.1 rfl
  grind

theorem preCount (pair : Bool) (s x y : ℕ) (e n o w : ℤ) :
    ((selected (pack pair s e n o w) (fun z => digit z.1=(x,y))).ncard:ℤ) =
      if allowed pair s x y then
        times pair (nextState s y) (e-y) (n-pairNum s y) (o-x) (w-cut pair e o x)
      else 0 := by
  by_cases h : allowed pair s x y
  · rw [ite_eq_left h,times]
    congr 1
    symm
    apply Set.ncard_congr (fun z _ => pushFirst x y z)
    · exact fun z m => ⟨(pushIff h z).mpr m,(splitDigit x y z.1).1⟩
    · rintro ⟨a,b⟩ ⟨c,d⟩ _ _ eq
      have h1 := congrArg (fun z : DoubleTape => z.1.tail) eq
      have h2 := congrArg Prod.snd eq
      simp only [pushFirst,(splitDigit x y a).2,(splitDigit x y c).2] at h1 h2
      exact Prod.ext h1 h2
    rintro ⟨l,m⟩ ⟨mem,dig⟩
    have g := (fitsDigit mem.1).1
    rw [dig] at g
    have eq : pushFirst x y (l.tail,m)=(l,m) := Prod.ext g rfl
    exact ⟨(l.tail,m),(pushIff h _).mp (by rwa [eq]),eq⟩
  rw [ite_eq_right h]
  have no : selected (pack pair s e n o w) (fun z => digit z.1=(x,y))=∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨m,dg⟩
    have al := (fitsDigit m.1).2.1
    rw [dg] at al
    exact h al
  simp [no]

theorem peel {P : Set DoubleTape} (hp : P.Finite) (f g : DoubleTape → Prop)
    (m : ∀ z ∈ P, g z → f z) :
    ((selected P f).ncard:ℤ) =
      (selected P g).ncard + ((selected P (fun z => f z ∧ ¬g z)).ncard:ℤ) := by
  have h := splitCard (P:=selected P f) (hp.subset (fun _ k => k.1)) g
  have eq : selected (selected P f) g = selected P g := by
    ext
    simp only [selected,Set.mem_ofPred_eq]
    grind
  have eq' : selected (selected P f) (fun z => ¬g z) = selected P (fun z => f z ∧ ¬g z) := by
    ext
    simp only [selected,Set.mem_ofPred_eq,and_assoc]
  rwa [eq,eq'] at h

-- Split by the two smallest multiplicities. Only five choices can occur.
theorem seriesStep (pair : Bool) (s : ℕ) (e n o w : ℤ) :
    let f := fun x y => if allowed pair s x y then
      times pair (nextState s y) (e-y) (n-pairNum s y) (o-x) (w-cut pair e o x)
      else 0
    times pair s e n o w = f 0 0 + f 0 1 + f 0 2 + f 1 0 + f 1 1 := by
  let P := pack pair s e n o w
  have hp : P.Finite := packFinite
  let f (x y : ℕ) := fun z : DoubleTape => digit z.1=(x,y)
  let rest := fun z => ¬ f 0 0 z
  let rest' := fun z => rest z ∧ ¬ f 0 1 z
  let rest'' := fun z => rest' z ∧ ¬ f 0 2 z
  have h0 := splitCard hp (f 0 0)
  have h1 := peel hp rest (f 0 1) (by simp [rest,f];grind)
  have h2 := peel hp rest' (f 0 2) (by simp [rest',rest,f];grind)
  have h3 := peel hp rest'' (f 1 0) (by simp [rest'',rest',rest,f];grind)
  have eq : selected P (fun z => rest'' z ∧ ¬f 1 0 z) = selected P (f 1 1) := by
    ext z
    by_cases hz : z ∈ P
    · obtain ⟨xu,xy,_⟩ := (fitsDigit hz.1).2.1
      simp only [selected,Set.mem_ofPred_eq,hz,true_and,rest'',rest',rest,f]
      generalize digit z.1=c at *
      obtain ⟨x,y⟩ := c
      simp only [Prod.mk.injEq] at *
      omega
    simp [selected,hz]
  rw [eq] at h3
  dsimp only
  rw [←preCount,←preCount,←preCount,←preCount,←preCount]
  change (P.ncard:ℤ) = ((selected P (f 0 0)).ncard:ℤ) + (selected P (f 0 1)).ncard +
    (selected P (f 0 2)).ncard + (selected P (f 1 0)).ncard + (selected P (f 1 1)).ncard
  simp only [rest'',rest',rest] at h1 h2 h3
  omega

theorem seriesOdd (s : ℕ) (e n o w : ℤ) :
    times true s e n o w =
    times true s e n o (w-o) + times true s e n (o-1) (w-o+1) := by
  let P := pack true s e n o w
  have hp : P.Finite := packFinite
  let f (x : ℕ) := fun z : DoubleTape => digit z.2=(x,0)
  have aux (x : ℕ) (le : x ≤ 1) :
      ((selected P (f x)).ncard:ℤ) = times true s e n (o-x) (w-o+x) := by
    unfold times
    congr 1
    symm
    apply Set.ncard_congr (fun z _ => pushLast x z)
    · exact fun z m => ⟨(pushLastIff le z).mpr m,(splitDigit x 0 z.2).1⟩
    · rintro ⟨a,b⟩ ⟨c,d⟩ _ _ eq
      have h1 := congrArg Prod.fst eq
      have h2 := congrArg (fun z : DoubleTape => z.2.tail) eq
      simp only [pushLast,(splitDigit x 0 b).2,(splitDigit x 0 d).2] at h1 h2
      exact Prod.ext h1 h2
    rintro ⟨l,m⟩ ⟨mem,dig⟩
    have g := (fitsDigit mem.2.1).1
    unfold f at dig
    rw [dig] at g
    have eq : pushLast x (l,m.tail)=(l,m) := Prod.ext rfl g
    exact ⟨(l,m.tail),(pushLastIff le _).mp (by rwa [eq]),eq⟩
  have eq : selected P (fun z => ¬f 0 z) = selected P (f 1) := by
    ext z
    by_cases hz : z ∈ P
    · obtain ⟨g,h,tail⟩ := fitsDigit hz.2.1
      have xu := h.1
      have lo := (goodStats tail).1
      have ne := hz.2.2.1
      have E := (statsBuild 0 (digit z.2).1 (digit z.2).2 z.2.tail).1
      rw [g,ne] at E
      simp only [selected,Set.mem_ofPred_eq,hz,true_and,f]
      generalize digit z.2=c at *
      obtain ⟨x,y⟩ := c
      simp only [Prod.mk.injEq] at *
      omega
    simp [selected,hz]
  have hh := splitCard hp (f 0)
  rw [eq,aux 0 (by decide),aux 1 (by decide)] at hh
  simpa [P,times] using hh

theorem pureRec : Rec (times true 0) (times true 1) := by
  refine ⟨fun e n o w h => ⟨timesZero true 0 e n o w h,timesZero true 1 e n o w h⟩,
    ?_,?_,seriesOdd 0,seriesOdd 1⟩
  · intro e n o w
    have u := seriesStep true 0 e n o w
    have d := seriesStep true 3 (e-2) (n-1) o (w-e)
    norm_num [allowed,cap,nextState,pairNum,cut] at u d
    grind
  intro e n o w
  have v := seriesStep true 1 e n o w
  have d := seriesStep true 2 (e-1) (n-1) o (w-e)
  norm_num [allowed,cap,nextState,pairNum,cut] at v d
  grind

theorem mixedRec : Mixed (times false 0) (times false 1) := by
  constructor
  · intro e n o w
    have u := seriesStep false 0 e n o w
    have d := seriesStep false 3 (e-2) (n-1) o (w-e-o)
    norm_num [allowed,cap,nextState,pairNum,cut] at u d
    grind
  intro e n o w
  have v := seriesStep false 1 e n o w
  have d := seriesStep false 2 (e-1) (n-1) o (w-e-o)
  norm_num [allowed,cap,nextState,pairNum,cut] at v d
  grind

-- The shifted and mixed counts satisfy the same recursion and base cases.
theorem tapeEquality (e n o w : ℤ) :
    times false 0 e n o w = liftCount (times true 0) e n o w ∧
    times false 1 e n o w = liftCount (times true 1) e n o w := by
  suffices aux : ∀ k : ℕ, ∀ e n o w : ℤ, e+o+w < k →
      times false 0 e n o w = liftCount (times true 0) e n o w ∧
      times false 1 e n o w = liftCount (times true 1) e n o w by
    exact aux (e+o+w+1).toNat e n o w (by omega)
  have trivial (s : ℕ) (e n o w : ℤ) (bad : e<0 ∨ n<0 ∨ o<0 ∨ w<0) :
      times false s e n o w = liftCount (times true s) e n o w := by
    rw [timesZero _ _ _ _ _ _ (by omega),liftCount,timesZero _ _ _ _ _ _]
    by_cases z : 0 ≤ n ∧ 0 ≤ o
    · have := mul_nonneg z.1 z.2
      omega
    omega
  intro k
  induction k with
  | zero =>
    intro e n o w lt
    exact ⟨trivial _ _ _ _ _ (by omega),trivial _ _ _ _ _ (by omega)⟩
  | succ k ih =>
    intro e n o w lt
    by_cases bad : e<0 ∨ n<0 ∨ o<0 ∨ w<0
    · exact ⟨trivial _ _ _ _ _ bad,trivial _ _ _ _ _ bad⟩
    by_cases empty : e=0 ∧ o=0
    · simp [empty.1,empty.2,liftCount,timesBase]
    have pos : 0 < e+o := by omega
    constructor
    · rw [mixedRec.u,(liftRec pureRec).u]
      rw [(ih e n o (w-e-o) (by omega)).1,(ih e n (o-1) (w-e-o+1) (by omega)).1,
        (ih (e-1) n o (w-e-o) (by omega)).2,(ih (e-1) n (o-1) (w-e-o+1) (by omega)).2,
        (ih (e-2) (n-1) o (w-2*e-2*o+2) (by omega)).1]
    rw [mixedRec.v,(liftRec pureRec).v]
    rw [(ih e n o (w-e-o) (by omega)).1,(ih e n (o-1) (w-e-o+1) (by omega)).1,
      (ih (e-1) (n-1) o (w-2*e-2*o+1) (by omega)).1,
      (ih (e-1) (n-1) (o-1) (w-2*e-2*o+2) (by omega)).1,
      (ih (e-2) (n-1) o (w-2*e-2*o+1) (by omega)).2]

-- A state records marks in the previous even position. They act as blockers
-- at values 1 and 2 while reading the next two values in a partition.
def blocked (s d : ℕ) := s=3 ∨ s=d
def validEntry (s : ℕ) (a : Shape) (z : Entry) :=
  0 < z.1 ∧ (z.2=1 ∨ z.2=2) ∧ (z.1 ≤ 2 → ¬blocked s z.2) ∧
  (z.2=2 → (z.1 ≤ 2 ∧ blocked s 1) ∨
    ∃ v, (v,1) ∈ a ∧ v ≤ z.1 ∧ z.1 < v+2+(1-z.1%2))
def marked (s : ℕ) (a : Shape) :=
  a.Pairwise before ∧ ∀ z ∈ a, validEntry s a z

variable {a b : Shape} {d u v : ℕ}

theorem markedZero : marked 0 a ↔ C 3 3 a := by
  constructor
  · rintro ⟨ord,r⟩
    refine ⟨ord,?_,?_⟩
    · intro z m
      obtain ⟨p,r,-⟩ := r _ m
      omega
    intro z m i pi li
    obtain ⟨p,r,_,prev⟩ := r _ m
    have eq : i=1 := by omega
    subst i
    exact (prev (by omega)).resolve_left (by simp [blocked])
  intro h
  refine ⟨h.ordered,?_⟩
  intro z m
  obtain ⟨p,l,g,_⟩ := h.bounds z m
  exact ⟨p,by omega,by unfold blocked;omega,
    fun eq => Or.inr (h.least _ m _ (by decide) (by omega))⟩

def upPart (z : Entry) : Entry := (z.1+2,z.2)
def raiseAll (a : Shape) := a.map upPart

theorem memUp : (v,d) ∈ raiseAll a ↔ ∃ u, (u,d) ∈ a ∧ u+2=v := by
  simp [raiseAll,upPart,Prod.exists]

theorem ordUp : (raiseAll a).Pairwise before ↔ a.Pairwise before := by
  rw [raiseAll,List.pairwise_map]
  have eq : (fun x y => before (upPart x) (upPart y)) = before := by
    funext x y
    dsimp [before,upPart]
    apply propext
    omega
  rw [eq]

theorem highEntry {j : ℕ}
    (low : ∀ z ∈ b, z.1 ≤ 2) (state : ∀ i, (i=1 ∨ i=2) → (blocked j i ↔ (2,i) ∈ b))
    (pos : 0 < u) (cross : ∀ z ∈ b, before (u+2,d) z) :
    validEntry s (raiseAll a ++ b) (u+2,d) ↔ validEntry j a (u,d) := by
  unfold validEntry
  dsimp
  constructor
  · rintro ⟨_,range,_,prev⟩
    refine ⟨pos,range,?_,?_⟩
    · intro h bd
      have := (state d range).mp bd
      have sep : 2+2+(1-(u+2)%2) ≤ u+2 := (cross _ this).2.2 rfl
      omega
    intro two
    rcases prev two with bad | ⟨v,mem,le,lt⟩
    · omega
    rcases List.mem_append.mp mem with up|m
    · obtain ⟨v',mv,eq⟩ := memUp.mp up
      exact Or.inr ⟨v',mv,by omega,by omega⟩
    have top : v ≤ 2 := low _ m
    have eq : v=2 := by omega
    subst v
    exact Or.inl ⟨by omega,(state 1 (Or.inl rfl)).mpr m⟩
  rintro ⟨p,range,_,prev⟩
  refine ⟨by omega,range,by omega,?_⟩
  intro two
  right
  rcases prev two with ⟨le,bd⟩|⟨v,m,le,lt⟩
  · exact ⟨2,List.mem_append.mpr (Or.inr ((state 1 (Or.inl rfl)).mp bd)),by omega,by omega⟩
  exact ⟨v+2,List.mem_append.mpr (Or.inl (memUp.mpr ⟨v,m,rfl⟩)),by omega,by omega⟩

theorem lowEntry (pos : ∀ z ∈ a, 0 < z.1) {z : Entry} (small : z.1 ≤ 2) :
    validEntry s (raiseAll a ++ b) z ↔ validEntry s b z := by
  unfold validEntry
  have iff (v : ℕ) (le : v ≤ z.1) : (v,1) ∈ raiseAll a ++ b ↔ (v,1) ∈ b := by
    rw [List.mem_append,or_iff_right]
    intro m
    obtain ⟨u,mu,e⟩ := memUp.mp m
    have : 0 < u := pos _ mu
    omega
  constructor
  · rintro ⟨p,r,c,prev⟩
    refine ⟨p,r,c,fun t => ?_⟩
    rcases prev t with g|⟨v,m,l,h⟩
    · exact Or.inl g
    exact Or.inr ⟨v,(iff v l).mp m,l,h⟩
  rintro ⟨p,r,c,prev⟩
  refine ⟨p,r,c,fun t => ?_⟩
  rcases prev t with g|⟨v,m,l,h⟩
  · exact Or.inl g
  exact Or.inr ⟨v,(iff v l).mpr m,l,h⟩

theorem splitMarked {j : ℕ} (pos : ∀ z ∈ a, 0 < z.1) (low : ∀ z ∈ b, z.1 ≤ 2)
    (state : ∀ i, (i=1 ∨ i=2) → (blocked j i ↔ (2,i) ∈ b)) :
    marked s (raiseAll a ++ b) ↔ marked s b ∧ marked j a := by
  constructor
  · rintro ⟨ord,all⟩
    obtain ⟨up,bot,cross⟩ := List.pairwise_append.mp ord
    refine ⟨⟨bot,fun z m => (lowEntry pos (low z m)).mp (all _ (List.mem_append_right _ m))⟩,
      ordUp.mp up,?_⟩
    rintro ⟨u,d⟩ m
    have high : (u+2,d) ∈ raiseAll a := memUp.mpr ⟨u,m,rfl⟩
    exact (highEntry low state (pos _ m) (cross _ high)).mp (all _ (List.mem_append_left _ high))
  rintro ⟨⟨bot,hb⟩,⟨up,ha⟩⟩
  have cross (x) (mx : x ∈ raiseAll a) (z) (mz : z ∈ b) : before x z := by
    obtain ⟨⟨u,d⟩,m,rfl⟩ := List.mem_map.mp mx
    obtain ⟨pos,range,bd,-⟩ := ha _ m
    change 0 < u at pos
    have small := low _ mz
    dsimp [before,upPart]
    refine ⟨by omega,by omega,?_⟩
    intro eq
    by_contra! bad
    have ev : z.1=2 := by omega
    have m' : (2,d) ∈ b := by rw [←ev,eq];exact mz
    exact bd (by dsimp;omega) ((state d range).mpr m')
  refine ⟨List.pairwise_append.mpr ⟨ordUp.mpr up,bot,cross⟩,?_⟩
  intro z m
  rcases List.mem_append.mp m with high|bot
  · obtain ⟨⟨u,d⟩,mem,rfl⟩ := List.mem_map.mp high
    exact (highEntry low state (ha _ mem).1 (cross _ high)).mpr (ha _ mem)
  exact (lowEntry (fun y hy => (ha y hy).1) (low _ bot)).mpr (hb _ bot)

def lowBlock (s x y : ℕ) : Shape :=
  if x=1 ∧ y=1 then [(2,2),(1,1)] else
  if y=2 then [(2,2),(2,1)] else
  if x=0 ∧ y=0 then [] else [(y+1,if s=1 then 2 else 1)]

-- The actual mark can change if 2m+1 and 2m+2 both occur. Its contribution
-- to the number of blocked marks at the following step stays the same.
def advance (s x y : ℕ) : ℕ :=
  if x=1 ∧ y=1 then 2 else nextState s y

theorem lowFacts (h : allowed false s x y) :
    marked s (lowBlock s x y) ∧ (∀ z ∈ lowBlock s x y, z.1 ≤ 2) ∧
    (∀ d, (d=1 ∨ d=2) → (blocked (advance s x y) d ↔ (2,d) ∈ lowBlock s x y)) ∧
    ((lowBlock s x y).length:ℤ) = (x:ℤ)+y ∧
    (weight (lowBlock s x y):ℤ) = (x:ℤ)+2*y ∧
    (NoOdd (lowBlock s x y) ↔ x=0) ∧
    (x=0 → (n₂ (lowBlock s x y):ℤ) = pairNum s y) ∧
    (parts (lowBlock s x y)).count 1=x ∧ (parts (lowBlock s x y)).count 2=y := by
  have hs : s=0 ∨ s=1 ∨ s=3 ∨ (s≠0 ∧ s≠1 ∧ s≠3) := by omega
  obtain ⟨lx,le,_⟩ := h
  have ly : y ≤ 2 := by omega
  interval_cases x <;> interval_cases y <;> rcases hs with hs|hs|hs|⟨h0,h1,h3⟩ <;>
    simp_all [cap,lowBlock,marked,validEntry,blocked,before,advance,nextState,
      weight,parts,NoOdd,n₂,row,pairNum]

theorem lowCases (ls : s ≤ 3) (h : marked s a) (small : ∀ z ∈ a, z.1 ≤ 2) :
    ∃ x y, allowed false s x y ∧ a=lowBlock s x y := by
  rcases a with _ | ⟨⟨u,d⟩,a⟩
  · exact ⟨0,0,by simp [allowed,cap];split_ifs <;> omega,rfl⟩
  obtain ⟨ord,h⟩ := h
  obtain ⟨up,dr,df,d2⟩ := h (u,d) (by simp)
  have us : u ≤ 2 := small _ (show (u,d) ∈ _ by simp)
  change 0 < u at up
  change d=1 ∨ d=2 at dr
  have free : ¬blocked s d := df us
  unfold blocked at free
  cases a with
  | nil =>
    have forced : d=2 → blocked s 1 := by
      intro eq
      rcases d2 eq with g|⟨v,m,_⟩
      · exact g.2
      simp [eq] at m
    clear d2
    unfold blocked at forced
    have eq : d=(if s=1 then 2 else 1) := by split <;> omega
    have cap1 : cap s ≤ 1 := by unfold cap; split_ifs <;> omega
    interval_cases u
    · exact ⟨1,0,by simp [allowed];omega,by simp [lowBlock,eq]⟩
    exact ⟨0,1,by simp [allowed];omega,by simp [lowBlock,eq]⟩
  | cons z a =>
    clear d2
    obtain ⟨v,i⟩ := z
    obtain ⟨vp,ir,fi,i2⟩ := h (v,i) (by simp)
    change 0 < v at vp
    change i=1 ∨ i=2 at ir
    have vs : v ≤ 2 := small _ (show (v,i) ∈ _ by simp)
    have free' : ¬blocked s i := fi vs
    unfold blocked at free'
    obtain ⟨hd,tl⟩ := List.pairwise_cons.mp ord
    have first := hd (v,i) (by simp)
    dsimp [before] at first
    have diff : d≠i := by clear i2;omega
    have ends : a=[] := by
      clear i2
      by_contra ne
      obtain ⟨⟨q,r⟩,m⟩ := List.exists_mem_of_ne_nil _ ne
      have prev := hd _ (List.mem_cons_of_mem _ m)
      have nxt := (List.pairwise_cons.mp tl).1 _ m
      obtain ⟨pos,rng,-⟩ := h (q,r) (by simp [m])
      dsimp [before] at prev nxt pos rng
      omega
    subst a
    have mark : i=1 := by
      by_contra ne
      specialize i2 (ir.resolve_left ne)
      rcases i2 with g|⟨w,m,l,_⟩
      · have bd := g.2
        unfold blocked at bd
        omega
      simp [show 1≠i from Ne.symm ne] at m
      dsimp at l
      omega
    clear i2
    have upper : u=2 := by omega
    have top : d=2 := by omega
    have eq : s=0 := by omega
    subst u d i s
    interval_cases v
    · exact ⟨1,1,by simp [allowed,cap],rfl⟩
    exact ⟨0,2,by simp [allowed,cap],rfl⟩

def inflate : ℕ → Tape → Shape
  | _, [] => []
  | s, (x,y)::l => raiseAll (inflate (advance s x y) l) ++ lowBlock s x y

theorem fitsChange {i j : ℕ} (h : cap i=cap j) :
    fits pair i l ↔ fits pair j l := by
  induction l generalizing i j with
  | nil => simp [fits]
  | cons z l ih =>
    obtain ⟨x,y⟩ := z
    have e : cap (nextState i y) = cap (nextState j y) := by
      unfold cap nextState
      split_ifs <;> omega
    rw [fits,fits,ih e]
    simp [allowed,h]

theorem changeStep (s x y : ℕ) : cap (advance s x y) = cap (nextState s y) := by
  unfold cap advance nextState
  split_ifs <;> omega

theorem advanceBound (s x y : ℕ) : advance s x y ≤ 3 := by
  unfold advance nextState
  split_ifs <;> omega

theorem fitsEven (s : ℕ) (l : Tape) :
    fits true s l ↔ fits false s l ∧ oc l=0 := by
  induction l generalizing s with
  | nil => simp [fits,oc]
  | cons z l ih =>
    obtain ⟨x,y⟩ := z
    simp only [fits,ih,oc,allowed]
    constructor
    · rintro ⟨g,⟨u,r,z⟩,f,e⟩
      exact ⟨⟨g,⟨u,r,by simp⟩,f⟩,by simp [z True.intro,e]⟩
    rintro ⟨⟨g,⟨u,r,_⟩,f⟩,e⟩
    have := (goodStats f).2.1
    exact ⟨g,⟨u,r,by omega⟩,f,by omega⟩

theorem weightRaise (a : Shape) : weight (raiseAll a)=weight a+2*a.length := by
  induction a with
  | nil => simp [raiseAll,weight,parts]
  | cons z a ih =>
    simp [weight,parts,raiseAll,upPart] at *
    omega

theorem inflateData (f : fits false s l) :
    marked s (inflate s l) ∧
    ((inflate s l).length:ℤ) = ec l+oc l ∧
    (weight (inflate s l):ℤ) = 2*half l + oc l ∧
    (NoOdd (inflate s l) ↔ oc l=0) ∧
    (oc l=0 → (n₂ (inflate s l):ℤ) = pc s l) := by
  induction l generalizing s with
  | nil => simp [inflate,marked,ec,oc,pc,half,NoOdd,n₂,row,weight,parts]
  | cons z l ih =>
    obtain ⟨x,y⟩ := z
    rw [fits] at f
    obtain ⟨g,h,tail⟩ := f
    have f' := (fitsChange (l:=l) (changeStep s x y)).mpr tail
    obtain ⟨mh,le,ww,no,pc'⟩ := ih f'
    obtain ⟨mb,low,state,len,wt,od,pnum,_⟩ := lowFacts h
    rw [inflate,ec,oc,half,pc]
    have ge := (goodStats tail).2.1
    refine ⟨(splitMarked (fun v mv => (mh.2 v mv).1) low state).mpr ⟨mb,mh⟩,?_,?_,?_,?_⟩
    · rw [List.length_append,raiseAll,List.length_map]
      omega
    · have add (a b : Shape) : weight (a++b) = weight a + weight b := by simp [weight,parts]
      rw [add,weightRaise]
      omega
    · have raised (a : Shape) : NoOdd (raiseAll a) ↔ NoOdd a := by
        induction a with
        | nil => simp [NoOdd,raiseAll]
        | cons z a ih =>
          change NoOdd (upPart z :: raiseAll a) ↔ NoOdd (z::a)
          simp only [NoOdd,List.forall_mem_cons,upPart,raiseAll] at ih ⊢
          rw [ih]
          simp
      have append (a b : Shape) : NoOdd (a++b) ↔ NoOdd a ∧ NoOdd b := by
        simp only [NoOdd,List.forall_mem_append]
      rw [append,raised,no,od]
      omega
    intro eo
    have xx : x=0 := by omega
    specialize pc' (by omega)
    have st : advance s x y = nextState s y := by simp [advance,xx]
    have add (a b : Shape) : n₂ (raiseAll a++b) = n₂ a+n₂ b := by
      simp [n₂,row,raiseAll,List.filter_map,Function.comp_def,upPart]
    rw [add,←st]
    have := pnum xx
    omega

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

theorem inflateSurj (ls : s ≤ 3) (h : marked s a) : ∃ l, fits false s l ∧ inflate s l=a := by
  induction a using WellFounded.induction (measure weight).wf generalizing s with
  | h a ih =>
    by_cases empty : a=[]
    · exact ⟨[],by simp [fits],by simp [empty,inflate]⟩
    obtain ⟨x,b,eq,hx,hb⟩ := splitTop 2 h.1
    let u : Shape := x.map (fun z => (z.1-2,z.2))
    have raised : raiseAll u=x := by
      simp only [raiseAll,u,List.map_map]
      apply Eq.trans _ (List.map_id x)
      apply List.map_congr_left
      intro z m
      have := hx z m
      simp [Function.comp_apply,upPart,show z.1-2+2=z.1 by omega]
    have pos (v) (m : v ∈ u) : 0 < v.1 := by
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
      dsimp
      have := hx z mz
      omega
    have target : a=raiseAll u++b := by rw [raised,eq]
    rw [target] at h
    have small : marked s b :=
      ⟨(List.pairwise_append.mp h.1).2.1,fun z m =>
        (lowEntry pos (hb z m)).mp (h.2 _ (List.mem_append_right _ m))⟩
    obtain ⟨x,y,al,form⟩ := lowCases ls small hb
    subst b
    have good := (splitMarked pos hb (lowFacts al).2.2.1).mp h
    have lower : weight u < weight a := by
      have add (a b : Shape) : weight (a++b)=weight a+weight b := by simp [weight,parts]
      rw [target,add,weightRaise]
      have lowWeight := (lowFacts al).2.2.2.2.1
      by_cases nu : u=[]
      · have nonzero : x+y≠0 := by
          intro bad
          apply empty
          rw [target,nu,show x=0 by omega,show y=0 by omega]
          rfl
        omega
      have : 0 < u.length := List.length_pos_iff.mpr nu
      omega
    obtain ⟨l,f,inf⟩ := ih u lower (advanceBound s x y) good.2
    refine ⟨(x,y)::l,?_,by rw [inflate,inf,←target]⟩
    rw [fits]
    refine ⟨?_,al,(fitsChange (changeStep s x y)).mp f⟩
    by_cases nil : l=[]
    · right
      intro bad
      apply empty
      rw [target,←inf,nil,show x=0 by omega,show y=0 by omega]
      rfl
    exact Or.inl nil

theorem inflateDigit (f : fits false s l) :
    (parts (inflate s l)).count 1 = (digit l).1 ∧ (parts (inflate s l)).count 2 = (digit l).2 := by
  rcases l with _|⟨⟨x,y⟩,l⟩
  · exact ⟨rfl,rfl⟩
  rw [fits] at f
  have mh := (inflateData ((fitsChange (l:=l) (changeStep s x y)).mpr f.2.2)).1
  have no (v : ℕ) (le : v ≤ 2) :
      v ∉ parts (raiseAll (inflate (advance s x y) l)) := by
    intro h
    obtain ⟨i,m⟩ := inParts.mp h
    obtain ⟨u,mu,g⟩ := memUp.mp m
    have : 0 < u := (mh.2 _ mu).1
    omega
  have add (a b : Shape) : parts (a++b)=parts a++parts b := by simp [parts]
  rw [inflate,add,List.count_append,List.count_append,List.count_eq_zero_of_not_mem (no 1 (by decide)),
    List.count_eq_zero_of_not_mem (no 2 le_rfl),zero_add,zero_add]
  exact (lowFacts f.2.1).2.2.2.2.2.2.2

theorem inflateInj (f : fits false s l) (g : fits false s m)
    (eq : inflate s l=inflate s m) : l=m := by
  induction l generalizing m s with
  | nil =>
    have z := (inflateData g).2.1
    rw [←eq,inflate] at z
    by_contra ne
    have := (goodStats g).2.2.2.2.2.1 (Ne.symm ne)
    simp at z
    omega
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    rcases m with _|⟨⟨u,v⟩,m⟩
    · have z := (inflateData f).2.1
      rw [eq,inflate] at z
      have := (goodStats f).2.2.2.2.2.1 (by simp)
      simp at z
      omega
    have dg := inflateDigit f
    rw [eq] at dg
    obtain ⟨p,q⟩ := inflateDigit g
    have xu : x=u := dg.1.symm.trans p
    have yv : y=v := dg.2.symm.trans q
    subst u v
    rw [inflate,inflate,List.append_cancel_right_eq] at eq
    have inj : Function.Injective raiseAll := by
      apply List.map_injective_iff.mpr
      rintro ⟨u,d⟩ ⟨v,i⟩
      simp [upPart]
    rw [fits] at f g
    exact congrArg (List.cons (x,y)) (ih ((fitsChange (changeStep s x y)).mpr f.2.2)
      ((fitsChange (changeStep s x y)).mpr g.2.2) (inj eq))

def allOdd (a : Shape) := ∀ z ∈ a, z.1%2=1

theorem inflateOdd (f : fits false s l) : allOdd (inflate s l) ↔ ec l=0 := by
  induction l generalizing s with
  | nil => simp [allOdd,inflate,ec]
  | cons z l ih =>
    obtain ⟨x,y⟩ := z
    rw [fits] at f
    have ff := (fitsChange (l:=l) (changeStep s x y)).mpr f.2.2
    have ge := (goodStats ff).1
    have low : allOdd (lowBlock s x y) ↔ y=0 := by
      obtain ⟨u,ub,_⟩ := f.2.1
      have le : y ≤ 2 := by omega
      interval_cases x <;> interval_cases y <;> simp [lowBlock,allOdd]
    have raise (a : Shape) : allOdd (raiseAll a) ↔ allOdd a := by
      induction a with
      | nil => simp [allOdd,raiseAll]
      | cons z a ih =>
        change allOdd (upPart z :: raiseAll a) ↔ allOdd (z::a)
        simp only [allOdd,List.forall_mem_cons,upPart,raiseAll] at ih ⊢
        rw [ih];simp
    have append (a b : Shape) : allOdd (a++b) ↔ allOdd a ∧ allOdd b := by
      simp only [allOdd,List.forall_mem_append]
    rw [inflate,append,raise,low,ih ff,ec]
    omega

def tailList (n : ℕ) (m : Tape) := (parts (inflate 0 m)).map (fun v => v+2*n)
def stripList (n : ℕ) (z : List ℕ) := z.map (fun v => (v-2*n,1))

theorem oddData (f : fits false 0 m) (z : ec m=0) (n : ℕ) :
    OddTail n (tailList n m) ∧ stripList n (tailList n m) = inflate 0 m ∧
    ((tailList n m).length:ℤ) = oc m ∧
    ((tailList n m).sum:ℤ) = 2*half m+oc m+2*n*oc m := by
  obtain ⟨mark,len,wt,_⟩ := inflateData f
  have c := markedZero.mp mark
  have odd := (inflateOdd f).mpr z
  have one (v) (mem : v ∈ inflate 0 m) : v.2=1 := by
    have bounds := c.bounds _ mem
    by_contra ne
    obtain ⟨u,mu,l,g⟩ := c.least _ mem 1 (by decide) (by omega)
    have eo := odd _ mem
    have eu : u%2=1 := odd _ mu
    have eq : u=v.1 := by omega
    have hd : ∀ x ∈ inflate 0 m, ∀ y ∈ inflate 0 m, x.1=y.1 → x=y := by
      intro x hx y hy eq
      obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hy
      have ord := List.pairwise_iff_getElem.mp c.ordered
      rcases lt_trichotomy i j with lt|e|gt
      · have b := ord i j hi hj lt
        rw [ei,ej] at b
        have := (b.2.1 eq.symm).1
        have := odd _ hx
        omega
      · subst j
        exact ei.symm.trans ej
      have b := ord j i hj hi gt
      rw [ei,ej] at b
      have := (b.2.1 eq).1
      have := odd _ hy
      omega
    exact ne (congrArg Prod.snd (hd v mem _ mu eq.symm))
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rw [tailList,parts,List.pairwise_map,List.pairwise_map]
    apply c.ordered.imp_of_mem
    intro x y hx hy cmp
    have := odd _ hx
    obtain ⟨le,e,-⟩ := cmp
    change x.1+2*n > y.1+2*n
    omega
  · intro v mv
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
    obtain ⟨d,md⟩ := inParts.mp mu
    have : u%2=1 := odd _ md
    omega
  · simp only [stripList,tailList,parts,List.map_map]
    apply Eq.trans _ (List.map_id _)
    apply List.map_congr_left
    intro v mv
    simp [Function.comp_apply]
    exact (congrArg (Prod.mk v.1) (one v mv).symm)
  · simp only [tailList,parts,List.length_map]
    omega
  have add (a : List ℕ) : (a.map (fun v => v+2*n)).sum = a.sum + 2*n*a.length := by
    induction a with
    | nil => simp
    | cons x a ih => simp [ih];ring
  rw [tailList,add,Nat.cast_add,Nat.cast_mul,show (↑((parts (inflate 0 m)).length):ℤ) = oc m by
    simp [parts];omega]
  change (weight (inflate 0 m):ℤ) + (↑(2*n:ℕ):ℤ)*oc m = _
  rw [wt];push_cast;ring

theorem oddSurj {z : List ℕ} (n : ℕ) (h : OddTail n z) :
    ∃ m, fits false 0 m ∧ ec m=0 ∧ tailList n m=z := by
  have odd : allOdd (stripList n z) := by
    intro v mv
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mv
    obtain ⟨_,_⟩ := h.2 x mx
    dsimp
    omega
  have ok : marked 0 (stripList n z) := by
    constructor
    · rw [stripList,List.pairwise_map]
      apply h.1.imp_of_mem
      intro x y hx hy gt
      obtain ⟨_,_⟩ := h.2 x hx
      obtain ⟨_,_⟩ := h.2 y hy
      dsimp [before]
      omega
    intro v mv
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mv
    obtain ⟨_,_⟩ := h.2 x mx
    simp [validEntry,blocked]
    omega
  obtain ⟨m,f,g⟩ := inflateSurj (by decide : 0 ≤ 3) ok
  refine ⟨m,f,(inflateOdd f).mp (by rwa [g]),?_⟩
  simp only [tailList,g,parts,stripList,List.map_map]
  apply Eq.trans _ (List.map_id _)
  apply List.map_congr_left
  intro v mem
  have := (h.2 v mem).2
  simp
  omega

abbrev Tally := ℤ × ℤ × ℤ × ℤ

def validTapes (p : Bool) : Set DoubleTape :=
  {z | fits p 0 z.1 ∧ fits false 0 z.2 ∧ ec z.2=0 ∧ (p=false → z.2=[])}

def total (p : Bool) (z : DoubleTape) : Tally :=
  (ec z.1,pc 0 z.1,oc z.1+oc z.2,half z.1+half z.2+
    (if p then pc 0 z.1*(oc z.1+oc z.2) else 0))

def slice (p : Bool) (q : Tally) : Set DoubleTape :=
  {z | z ∈ validTapes p ∧ total p z=q}

theorem sliceEq (p : Bool) (e n o w : ℤ) :
    slice p (e,n,o,w) = pack p 0 e n o (w - if p then n*o else 0) := by
  ext z
  simp only [slice,validTapes,total,pack,Set.mem_ofPred_eq,Prod.mk.injEq]
  grind

-- Equal cardinalities give a bijection for every tuple, including empty fibers.
theorem matchSlices (q : Tally) :
    Nonempty (↥(slice true q) ≃ ↥(slice false q)) := by
  obtain ⟨e,n,o,w⟩ := q
  rw [sliceEq,sliceEq]
  simp only [Bool.false_eq_true,ite_true,ite_false,sub_zero]
  have : Finite (↥(pack true 0 e n o (w-n*o))) := packFinite
  have : Finite (↥(pack false 0 e n o w)) := packFinite
  apply Finite.card_eq.mp
  have h := (tapeEquality e n o w).1.symm
  unfold liftCount times at h
  exact Int.ofNat_inj.mp h

def partitionTapes (p : Bool) :
    ↥(validTapes p) ≃ (Σ q : Tally, ↥(slice p q)) where
  toFun z := ⟨total p z.1,⟨z.1,z.2,rfl⟩⟩
  invFun w := ⟨w.2.1,w.2.2.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨q,⟨z,h,eq⟩⟩
    subst q
    rfl

theorem matchTapes :
    ∃ f : ↥(validTapes true) ≃ ↥(validTapes false),
      ∀ z, total false (f z).1=total true z.1 := by
  let F := fun q => Classical.choice (matchSlices q)
  refine ⟨(partitionTapes true).trans
    ((Equiv.sigmaCongrRight F).trans (partitionTapes false).symm),?_⟩
  intro z
  exact (F (total true z.1) ⟨z.1,z.2,rfl⟩).2.2

def fromPure (z : DoubleTape) : Shape × List ℕ :=
  (inflate 0 z.1,tailList (n₂ (inflate 0 z.1)) z.2)

def fromMixed (z : DoubleTape) : Shape := inflate 0 z.1

theorem bijPure : Set.BijOn fromPure (validTapes true) {w | paired w} := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨l,m⟩ ⟨f,g,z,_⟩
    obtain ⟨ff,o⟩ := (fitsEven 0 l).mp f
    obtain ⟨c,_,_,no,_⟩ := inflateData ff
    exact ⟨markedZero.mp c,no.mpr o,(oddData g z _).1⟩
  · rintro ⟨l,m⟩ ⟨f,g,z,_⟩ ⟨x,y⟩ ⟨u,v,b,_⟩ eq
    have left : inflate 0 l = inflate 0 x := congrArg Prod.fst eq
    have le := inflateInj ((fitsEven 0 l).mp f).1 ((fitsEven 0 x).mp u).1 left
    subst x
    have right : tailList (n₂ (inflate 0 l)) m = tailList (n₂ (inflate 0 l)) y := congrArg Prod.snd eq
    have same := congrArg (stripList (n₂ (inflate 0 l))) right
    rw [(oddData g z _).2.1,(oddData v b _).2.1] at same
    exact Prod.ext rfl (inflateInj g v same)
  rintro ⟨a,z⟩ ⟨c,h,odd⟩
  obtain ⟨l,f,g⟩ := inflateSurj (by decide : 0 ≤ 3) (markedZero.mpr c)
  have no := (inflateData f).2.2.2.1.mp (g.symm ▸ h)
  obtain ⟨m,r,k,mz⟩ := oddSurj (n₂ a) odd
  exact ⟨(l,m),⟨(fitsEven _ _).mpr ⟨f,no⟩,r,k,by simp⟩,by simp [fromPure,g,mz]⟩

theorem bijMixed : Set.BijOn fromMixed (validTapes false) {a | C 3 3 a} := by
  refine ⟨fun _ z => markedZero.mp (inflateData z.1).1,?_,?_⟩
  · intro x hx y hy eq
    exact Prod.ext (inflateInj hx.1 hy.1 eq) ((hx.2.2.2 rfl).trans (hy.2.2.2 rfl).symm)
  intro a ha
  obtain ⟨l,f,g⟩ := inflateSurj (by decide : 0 ≤ 3) (markedZero.mpr ha)
  exact ⟨(l,[]),⟨f,by simp [fits],rfl,fun _ => rfl⟩,g⟩

theorem preserve (x : ↥(validTapes true)) (y : ↥(validTapes false))
    (eq : total false y.1=total true x.1) :
    weight (fromMixed y.1) = weight (fromPure x.1).1 + (fromPure x.1).2.sum ∧
    (fromMixed y.1).length = (fromPure x.1).1.length + (fromPure x.1).2.length := by
  obtain ⟨⟨l,m⟩,f,g,z,_⟩ := x
  obtain ⟨⟨a,b⟩,ff,_,_,nil⟩ := y
  have bb : b=[] := nil rfl
  subst b
  change fits true 0 l at f
  change fits false 0 a at ff
  change fits false 0 m at g
  obtain ⟨fl,no⟩ := (fitsEven 0 l).mp f
  obtain ⟨_,llen,lwt,_,num⟩ := inflateData fl
  specialize num no
  obtain ⟨_,alen,awt,_⟩ := inflateData ff
  obtain ⟨_,_,mlen,mwt⟩ := oddData g z (n₂ (inflate 0 l))
  rw [num,mul_assoc] at mwt
  simp only [total,no,oc,half,ite_true,Bool.false_eq_true,ite_false,add_zero,zero_add,
    Prod.mk.injEq] at eq
  dsimp only [fromMixed,fromPure]
  constructor
  · omega
  omega

theorem extendEquiv {A B : Type} [Nonempty B] {P : Set A} {Q : Set B}
    (f : ↥P ≃ ↥Q) :
    ∃ g : A → B, Set.BijOn g P Q ∧ ∀ a : ↥P, g a.1=(f a).1 := by
  let g := fun a => if h : a ∈ P then (f ⟨a,h⟩).1 else Classical.arbitrary B
  have eq (a : ↥P) : g a.1=(f a).1 := by simp [g,a.2]
  refine ⟨g,⟨?_,?_,?_⟩,eq⟩
  · intro a ha
    rw [eq ⟨a,ha⟩]
    exact (f ⟨a,ha⟩).2
  · intro a ha b hb same
    rw [eq ⟨a,ha⟩,eq ⟨b,hb⟩] at same
    exact congrArg Subtype.val (f.injective (Subtype.ext same : f ⟨a,ha⟩=f ⟨b,hb⟩))
  intro b hb
  let a := f.symm ⟨b,hb⟩
  exact ⟨a.1,a.2,by rw [eq];simp [a]⟩

-- [REPAIR] TYPO_FIX L1579-1580 and L1594: E(k,r) is the set of partitions in C(k,r) with no odd parts, since membership is used twice. L1579 calls it the number.
theorem prove_claim_10 : Audit.A8199.claim_10 := by
  obtain ⟨f,pres⟩ := matchTapes
  let p := bijPure.equiv fromPure
  let q := bijMixed.equiv fromMixed
  obtain ⟨g,bij,eq⟩ := extendEquiv (p.symm.trans (f.trans q))
  refine ⟨g,bij,?_⟩
  intro w hw
  let z := p.symm ⟨w,hw⟩
  have out : g w=fromMixed (f z).1 := eq ⟨w,hw⟩
  have inp : fromPure z.1=w := congrArg Subtype.val (p.apply_symm_apply ⟨w,hw⟩)
  have valid := preserve z (f z) (pres z)
  rwa [←out,inp] at valid

end Sub.S10412

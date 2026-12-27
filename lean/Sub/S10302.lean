import Mathlib
import Audit.A8081

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10302

open Audit.A8081
open Finset Filter Rule
open scoped Classical
variable {a b x y : Parts} {n k d p e g r i j : ℕ} {u v : Rule} {z : SplitPair}
-- Work at fixed counts of odd and even parts. Subtract the smallest
-- admissible configuration; the remaining entries, divided by two,
-- form a weakly decreasing list of nonnegative integers.
variable {h l m : ℕ} {s t : Parts}

def stair (h d : ℕ) : Parts → Parts
  | [] => []
  | x::u => (h+2*d*u.length+2*x)::stair h d u

theorem stairLen (h d : ℕ) (s : Parts) : (stair h d s).length = s.length := by
  induction s <;> simp_all [stair]

theorem stairSum (h d : ℕ) (s : Parts) :
    (stair h d s).sum + d*s.length = h*s.length+d*s.length^2+2*s.sum := by
  induction s with
  | nil => simp [stair]
  | cons i a ih =>
    simp only [stair,List.sum_cons,List.length_cons]
    nlinarith only [ih]

theorem stairInj (h d : ℕ) : Function.Injective (stair h d) := by
  intro a b he
  induction a generalizing b with
  | nil => cases b <;> simp_all [stair]
  | cons i a ih =>
    cases b with
    | nil => simp [stair] at he
    | cons j b =>
      obtain ⟨u,v⟩ := List.cons.inj he
      have h := ih v
      subst b
      have : i=j := by omega
      rw [this]

theorem stairRange {x : ℕ} (hx : x ∈ stair h d s) :
    ∃ i ∈ s, h+2*i ≤ x ∧ x ≤ h+2*d*(s.length-1)+2*i ∧ x%2=h%2 := by
  induction s with
  | nil => simp [stair] at hx
  | cons i s ih =>
    rw [stair] at hx
    rcases List.mem_cons.mp hx with rfl|mem
    · rw [List.length_cons,Nat.add_sub_cancel]
      refine ⟨i,List.mem_cons_self,?_,le_rfl,?_⟩
      · omega
      rw [mul_assoc]
      omega
    obtain ⟨j,hj,l,u,par⟩ := ih mem
    rw [List.length_cons,Nat.add_sub_cancel]
    refine ⟨j,List.mem_cons_of_mem _ hj,l,?_,par⟩
    have := Nat.mul_le_mul_left (2*d) (Nat.sub_le s.length 1)
    omega

theorem stairEnds (h d : ℕ) (ord : Audit.A8081.falling 0 s) (hi : i ∈ s) :
    (∃ x ∈ stair h d s, x ≤ h+2*i) ∧
    ∃ y ∈ stair h d s, h+2*d*(s.length-1)+2*i ≤ y := by
  induction s generalizing i with
  | nil => simp at hi
  | cons j s ih =>
    obtain ⟨ub,sorted⟩ := downCons.mp ord
    have le : i ≤ j := (List.mem_cons.mp hi).elim (fun e => e.le) (fun hi => ub _ hi)
    rw [stair,List.length_cons,Nat.add_sub_cancel]
    refine ⟨?_,_,List.mem_cons_self,by omega⟩
    rcases s with _|⟨v,t⟩
    · have := List.mem_singleton.mp hi
      exact ⟨_,List.mem_cons_self,by simp [this]⟩
    have rem (w) (hw : w ∈ v::t) := (ih sorted hw).1
    rcases List.mem_cons.mp hi with eq|m
    · obtain ⟨x,hx,b⟩ := rem v List.mem_cons_self
      have := ub v List.mem_cons_self
      exact ⟨x,List.mem_cons_of_mem _ hx,by omega⟩
    obtain ⟨x,hx,b⟩ := rem i m
    exact ⟨x,List.mem_cons_of_mem _ hx,b⟩

def lifted (h d : ℕ) (u : Parts) := Audit.A8081.falling d u ∧ ∀ x ∈ u, h ≤ x ∧ x%2=h%2

theorem liftedOk (h d) (ord : Audit.A8081.falling 0 s) : lifted h d (stair h d s) := by
  refine ⟨?_,?_⟩
  · induction s with
    | nil => exact List.Pairwise.nil
    | cons i a ih =>
      obtain ⟨hi,ha⟩ := downCons.mp ord
      rw [stair,downCons]
      refine ⟨?_,ih ha⟩
      intro x hx
      obtain ⟨j,hj,_,u,_⟩ := stairRange hx
      have := hi _ hj
      have len := List.length_pos_of_mem hj
      have e := Nat.mul_sub_left_distrib (2*d) a.length 1
      rw [mul_one] at e
      have low := Nat.le_mul_of_pos_right (2*d) len
      omega
  intro x hx
  obtain ⟨i,_,l,_,r⟩ := stairRange hx
  exact ⟨by omega,r⟩

theorem decodeStair (hd : d ≤ 1) (ha : lifted h d a) :
    ∃ s, Audit.A8081.falling 0 s ∧ stair h d s = a := by
  induction a with
  | nil => exact ⟨[],List.Pairwise.nil,rfl⟩
  | cons x a ih =>
    obtain ⟨⟨ub,ok⟩,colourA⟩ : ((∀ t ∈ a, t+d ≤ x) ∧ Audit.A8081.falling d a) ∧
        ∀ y ∈ x::a, h ≤ y ∧ y%2=h%2 := ⟨downCons.mp ha.1,ha.2⟩
    obtain ⟨s,ord,rfl⟩ := ih ⟨ok,fun i hi => colourA _ (List.mem_cons_of_mem _ hi)⟩
    obtain ⟨lo,par⟩ := colourA x List.mem_cons_self
    have lift (i) (hi : i ∈ s) : h+2*d*s.length+2*i ≤ x := by
      obtain ⟨u,hu,z⟩ := (stairEnds h d ord hi).2
      have pa := (colourA u (List.mem_cons_of_mem _ hu)).2
      have := ub u hu
      have len := List.length_pos_of_mem hi
      interval_cases d <;> simp only [mul_zero,mul_one,zero_mul] at * <;> omega
    have lb : h+2*d*s.length ≤ x := by
      rcases s with _|⟨j,s⟩
      · simpa using lo
      have := lift j List.mem_cons_self
      omega
    let q := (x-(h+2*d*s.length))/2
    refine ⟨q::s,downCons.mpr ⟨?_,ord⟩,?_⟩
    · intro i hi
      have := lift i hi
      unfold q;omega
    rw [stair]
    congr 1
    unfold q
    rw [mul_assoc] at lb ⊢
    omega

theorem crossStair {bH aH dA dB : ℕ}
    (ha : Audit.A8081.falling 0 a) (hb : Audit.A8081.falling 0 b)
    (step : aH=bH+2*dB*(b.length-1)+1) :
    (∀ x ∈ stair aH dA a, ∀ y ∈ stair bH dB b, y+1 ≤ x) ↔
      ∀ x ∈ a, ∀ y ∈ b, y ≤ x := by
  constructor
  · intro cr x hx y hy
    obtain ⟨l,hl,lo⟩ := (stairEnds aH dA ha hx).1
    obtain ⟨u,hu,hi⟩ := (stairEnds bH dB hb hy).2
    have := cr _ hl _ hu
    omega
  intro cmp x hx y hy
  obtain ⟨i,hi,l,_⟩ := stairRange hx
  obtain ⟨j,hj,_,u,_⟩ := stairRange hy
  have := cmp i hi j hj
  omega

def baseTop (p m : ℕ) :=
  if m = 0 then 2-p else (1+p)+2*(1-p)*(m-1)+1

theorem baseFacts (hp : p ≤ 1) (m : ℕ) :
    1 ≤ baseTop p m ∧ (baseTop p m)%2=p ∧ (1+p)%2=1-p := by
  interval_cases p <;> unfold baseTop <;> split <;> simp
  omega

def packP (p : ℕ) (a b : Parts) : SplitPair :=
  (stair (baseTop p b.length) 1 a,(stair (1+p) (1-p) b).reverse)

theorem packLengths (p a b) : (packP p a b).1.length=a.length ∧
    (packP p a b).2.length=b.length := by simp [packP,stairLen]

theorem packInject (p) (e : packP p a b = packP p x y) : a=x ∧ b=y := by
  obtain ⟨l,r⟩ := Prod.mk.inj e
  have eq := stairInj (1+p) (1-p) (List.reverse_inj.mp r)
  subst y
  exact ⟨stairInj _ _ l,rfl⟩

theorem boundaryRule (_hp : p ≤ 1) (oa : Audit.A8081.falling 0 a) (ob : Audit.A8081.falling 0 b) :
    (∀ x ∈ (packP p a b).1, ∀ y ∈ (packP p a b).2, y+1 ≤ x) ↔
      ∀ x ∈ a, ∀ y ∈ b, y ≤ x := by
  simp only [packP,List.mem_reverse]
  by_cases hb : b = []
  · subst b;simp [stair]
  exact crossStair oa ob (ite_eq_right (List.length_pos_iff.mpr hb).ne')

theorem packShape (hp : p ≤ 1) (ord : Audit.A8081.falling 0 (a++b)) :
    shape p 1 (1-p) 1 (packP p a b).1 (packP p a b).2 := by
  obtain ⟨oa,ob,cross⟩ := List.pairwise_append.mp ord
  obtain ⟨pos,r,s⟩ := baseFacts hp b.length
  obtain ⟨x,y⟩ := liftedOk (baseTop p b.length) 1 oa
  obtain ⟨v,w⟩ := liftedOk (1+p) (1-p) ob
  refine ⟨?_,(colourRev _ _).mpr ?_,x,(riseRev _ _).mpr v,(boundaryRule hp oa ob).mpr cross⟩
  · intro i hi
    obtain ⟨u,g⟩ := y _ hi
    exact ⟨pos.trans u,g.trans r⟩
  intro i hi
  obtain ⟨u,g⟩ := w _ hi
  exact ⟨by omega,g.trans s⟩

theorem unpackShape (hp : p ≤ 1) (cond : shape p 1 (1-p) 1 z.1 z.2) :
    ∃ a b, Audit.A8081.falling 0 (a++b) ∧ packP p a b = z := by
  obtain ⟨x,y⟩ := z
  change shape p 1 (1-p) 1 x y at cond
  obtain ⟨cx,cy,fx,ry,sep⟩ := cond
  obtain ⟨b,ob,ey⟩ : ∃ b, Audit.A8081.falling 0 b ∧ stair (1+p) (1-p) b = y.reverse := by
    apply decodeStair (by omega)
    refine ⟨(fallRev _ _).mpr ry,?_⟩
    intro i hi
    have := cy i (List.mem_reverse.mp hi)
    interval_cases p <;> omega
  have yb : (stair (1+p) (1-p) b).reverse = y := by rw [ey,List.reverse_reverse]
  subst y
  have lower (i) (hi : i ∈ x) : baseTop p b.length ≤ i := by
    by_cases empty : b=[]
    · have := cx _ hi
      simp [baseTop,empty]
      omega
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil b empty
    obtain ⟨k,hk,big⟩ := (stairEnds (1+p) (1-p) ob hj).2
    have test := sep _ hi _ (List.mem_reverse.mpr hk)
    rw [baseTop,ite_eq_right (List.length_pos_iff.mpr empty).ne']
    omega
  obtain ⟨a,oa,ex⟩ : ∃ a, Audit.A8081.falling 0 a ∧ stair (baseTop p b.length) 1 a = x :=
    decodeStair le_rfl ⟨fx,fun i hi => ⟨lower i hi, (cx i hi).2.trans (baseFacts hp _).2.1.symm⟩⟩
  subst x
  exact ⟨a,b,List.pairwise_append.mpr ⟨oa,ob,(boundaryRule hp oa ob).mp sep⟩,rfl⟩

-- Each code records the numbers of even and odd parts and a single
-- decreasing list of excesses. Formulas for the two minimal weights
-- below include the two pure-parity cases.
structure Ticket where
  ev : ℕ
  od : ℕ
  data : Parts
  deriving DecidableEq

def initialCost (a b : ℕ) := if b=0 then a*(a+1) else (a+b)^2-a
def finalCost (a b : ℕ) := if a=0 then b^2 else b^2+2*(a+b)
def ticketOK (cost : ℕ → ℕ → ℕ) (n : ℕ) (t : Ticket) :=
  t.data.length=t.ev+t.od ∧ Audit.A8081.falling 0 t.data ∧ cost t.ev t.od+2*t.data.sum=n

def packet (p i : ℕ) (s : Parts) := packP p (s.take i) (s.drop i)
def originalP (t : Ticket) := packet 0 t.ev t.data
def outcome (t : Ticket) := packet 1 t.od t.data

theorem packetInj (p : ℕ) (l : i ≤ s.length) (r : j ≤ t.length)
    (eq : packet p i s = packet p j t) : i=j ∧ s=t := by
  obtain ⟨a,b⟩ := packInject p eq
  have e := congrArg List.length a
  rw [List.length_take,List.length_take,min_eq_left l,min_eq_left r] at e
  exact ⟨e,by rw [← List.take_append_drop i s,a,b,List.take_append_drop]⟩

theorem outcomeInj {n : ℕ} {u v : Ticket} (hu : ticketOK finalCost n u)
    (hv : ticketOK finalCost n v) (eq : outcome u = outcome v) : u = v := by
  obtain ⟨a,b,s⟩ := u
  obtain ⟨c,d,t⟩ := v
  obtain ⟨l,_⟩ := hu
  obtain ⟨r,_⟩ := hv
  change s.length=a+b at l
  change t.length=c+d at r
  obtain ⟨h,g⟩ := packetInj 1 (show b ≤ s.length by omega) (show d ≤ t.length by omega) eq
  subst d t
  rw [show a=c by omega]

theorem priorWeight (a b : Parts) :
    (packP 0 a b).1.sum+(packP 0 a b).2.sum =
      initialCost a.length b.length+2*(a++b).sum := by
  have high := stairSum (baseTop 0 b.length) 1 a
  have low := stairSum 1 1 b
  unfold packP
  simp only [List.sum_reverse,List.sum_append,Nat.reduceSub,Nat.reduceAdd]
  unfold initialCost
  by_cases emp : b.length=0
  · rw [ite_eq_left emp]
    simp only [baseTop,emp,ite_true,Nat.sub_zero] at high ⊢
    rw [emp] at low
    nlinarith only [high,low]
  rw [ite_eq_right emp]
  have h : baseTop 0 b.length = 2*b.length := by unfold baseTop;split <;> omega
  rw [h] at high ⊢
  have nz : a.length ≤ (a.length+b.length)^2 :=
    (Nat.le_add_right _ _).trans (Nat.le_pow (by decide))
  apply Nat.add_right_cancel (m:=a.length)
  conv => rhs;rw [add_right_comm _ _ a.length,Nat.sub_add_cancel nz]
  nlinarith only [low,high]

theorem postWeight (a b : Parts) :
    (packP 1 b a).1.sum+(packP 1 b a).2.sum =
      finalCost a.length b.length+2*(b++a).sum := by
  have high := stairSum (baseTop 1 a.length) 1 b
  have low := stairSum 2 0 a
  unfold packP
  simp only [List.sum_reverse,List.sum_append,Nat.reduceSub,Nat.reduceAdd]
  by_cases h : a.length=0
  · simp [baseTop,h] at high low
    simp [finalCost,h,baseTop]
    nlinarith only [low,high]
  simp [finalCost,h,baseTop]
  simp [baseTop,h] at high low
  nlinarith only [low,high]

theorem describeSource {z} (h : z ∈ familyP n 0 once once) :
    ∃ t, ticketOK initialCost n t ∧ originalP t = z := by
  obtain ⟨sz,cond,_⟩ := famMem.mp h
  obtain ⟨a,b,ord,rfl⟩ := unpackShape (z:=z) (show 0≤1 by decide) cond
  refine ⟨⟨a.length,b.length,a++b⟩,⟨List.length_append,ord,?_⟩,?_⟩
  · exact (priorWeight a b).symm.trans sz
  simp [originalP,packet]

theorem makeOutcome {t} (h : ticketOK finalCost n t) : outcome t ∈ familyP n 1 once free := by
  obtain ⟨a,b,s⟩ := t
  obtain ⟨len,ord,sum⟩ := h
  change s.length=a+b at len
  change finalCost a b + 2*s.sum=n at sum
  refine famMem.mpr ⟨?_,packShape le_rfl (by rw [List.take_append_drop];exact ord),
    by simp [demand],by simp [demand]⟩
  have e := postWeight (s.drop b) (s.take b)
  rw [List.take_append_drop,List.length_take,List.length_drop,len,min_eq_left (by omega),
    Nat.add_sub_cancel] at e
  exact e.trans sum

def allowance (a b : ℕ) := (initialCost a b - finalCost a b)/2

theorem priceDrop (a b : ℕ) (normal : ¬(a=1 ∧ 0<b)) :
    initialCost a b = finalCost a b+2*allowance a b ∧
    (a=3 → 2 ≤ allowance a b) ∧
    (3 ≤ a ∨ (a=2 ∧ b=0) → 1 ≤ allowance a b) := by
  suffices ∃ t, initialCost a b = finalCost a b + 2*t ∧
      (a=3 → 2 ≤ t) ∧ (3 ≤ a ∨ (a=2 ∧ b=0) → 1 ≤ t) by
    obtain ⟨t,e,cond⟩ := this
    rw [show allowance a b = t by unfold allowance;omega]
    exact ⟨e,cond⟩
  by_cases az : a = 0
  · exact ⟨0,by simp [az,initialCost,finalCost];rintro rfl;simp⟩
  by_cases bz : b = 0
  · obtain ⟨t,ht⟩ : Even (a*(a-1)) := by rw [Nat.even_mul,Nat.even_iff,Nat.even_iff];omega
    refine ⟨t,?_,?_,?_⟩
    · simp [initialCost,finalCost,bz,az]
      rw [Nat.mul_sub,Nat.mul_one] at ht
      have := Nat.le_mul_of_pos_right a (by omega : 0<a)
      rw [mul_add,mul_one]
      omega
    · intro c;subst a;norm_num at ht;omega
    intro c
    have u : 2 ≤ a*(a-1) := le_trans (by omega : 2 ≤ a) (Nat.le_mul_of_pos_right a (by omega : 0<a-1))
    omega
  have h : 2 ≤ a := by omega
  have sq : a ≤ (a+b)^2 := (Nat.le_add_right _ _).trans (Nat.le_pow (by decide))
  by_cases two : a=2
  · subst a
    refine ⟨b-1,?_,by omega,by omega⟩
    rw [initialCost,finalCost,ite_eq_right bz,ite_eq_right (by decide : ¬(2:ℕ)=0)]
    have val : (2+b)^2 = 4+4*b+b^2 := by ring
    omega
  obtain ⟨t,ht⟩ : Even (a*(a-3)) := by rw [Nat.even_mul,Nat.even_iff,Nat.even_iff];omega
  have price : 2 ≤ b*(a-1) :=
    le_trans (by omega : 2 ≤ a-1) (Nat.le_mul_of_pos_left _ (by omega : 0 < b))
  refine ⟨t+b*(a-1),?_,by omega,by omega⟩
  rw [initialCost,finalCost,ite_eq_right bz,ite_eq_right az]
  rw [Nat.mul_sub] at ht
  have h1 : a*3 ≤ a*a := Nat.mul_le_mul_left a (by omega)
  have h2 : b ≤ b*a := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_sub,mul_one]
  have val : (a+b)^2 = a*a+2*(b*a)+b^2 := by ring
  omega

-- Reserve outputs with equal first entries and zero third entry in
-- the indicated rows. Heads of short lists are padded by zero.
def firstN (s : Parts) := s.headD 0
def targetOK (t : Ticket) :=
  (3 ≤ t.ev ∨ (t.ev=2 ∧ t.od=0)) →
    firstN t.data.tail < firstN t.data ∨ 0 < firstN t.data.tail.tail

def undoTicket (u : Ticket) : Ticket :=
  let a := u.ev
  let b := u.od
  let s := u.data
  let x := firstN s
  let y := firstN s.tail
  let z := firstN s.tail.tail
  if a=1 ∧ 0<b then ⟨a,b,(x+1)::s.tail⟩
  else if a=3 ∧ x < y+2 then
    if b=1 ∧ (x=y ∨ z=y) then ⟨1,1,[y+2,y+2]⟩
    else ⟨1,b+2,(x-(b+1))::(y-b)::s.tail.tail⟩
  else ⟨a,b,(x-allowance a b)::s.tail⟩

def served (n : ℕ) (t : Ticket) :=
  ∃ u, ticketOK finalCost n u ∧ targetOK u ∧ undoTicket u = t

theorem topLE (ord : Audit.A8081.falling 0 (i::s)) : firstN s ≤ i := by
  cases s with
  | nil => exact Nat.zero_le _
  | cons j t => exact (downCons.mp ord).1 j List.mem_cons_self

theorem serveNormal (a b i : ℕ) (s : Parts) (len : (i::s).length = a+b)
    (ord : Audit.A8081.falling 0 (i::s)) (mass : initialCost a b + 2*(i::s).sum = n)
    (normal : ¬(a=1 ∧ 0<b)) : served n ⟨a,b,i::s⟩ := by
  let k := allowance a b
  obtain ⟨price,large,strict⟩ := priceDrop a b normal
  have gap : firstN s ≤ i := topLE ord
  change initialCost a b = finalCost a b+2*k at price
  change a=3 → 2 ≤ k at large
  change 3 ≤ a ∨ a=2 ∧ b=0 → 1 ≤ k at strict
  refine ⟨⟨a,b,(i+k)::s⟩,⟨len,?_,?_⟩,?_,?_⟩
  · exact downCons.mpr ⟨fun x hx => ((downCons.mp ord).1 x hx).trans (Nat.le_add_right _ _),
      (downCons.mp ord).2⟩
  · change finalCost a b + 2*((i+k)::s).sum = n
    rw [List.sum_cons] at mass ⊢
    omega
  · intro h
    left
    change firstN s < i+k
    have := strict h
    omega
  have ne : ¬(a=3 ∧ i+k < firstN s+2) := by omega
  simp only [undoTicket,firstN,List.headD_cons,List.tail_cons,normal,ite_false]
  unfold firstN at ne
  simp only [ne,ite_false]
  simp [k]

theorem serveOne (b i j : ℕ) (s : Parts) (pos : 0 < b)
    (len : (i::j::s).length=1+b) (ord : Audit.A8081.falling 0 (i::j::s))
    (mass : initialCost 1 b + 2*(i::j::s).sum = n)
    (lt : j < i) : served n ⟨1,b,i::j::s⟩ := by
  have cost : finalCost 1 b = initialCost 1 b + 2 := by
    rw [finalCost,initialCost,ite_eq_right pos.ne',ite_eq_right (by decide : ¬(1:ℕ)=0)]
    have e : (1+b)^2=1+b^2+2*b := by ring
    omega
  refine ⟨⟨1,b,(i-1)::j::s⟩,⟨len,?_,?_⟩,by simp [targetOK],?_⟩
  · refine downCons.mpr ⟨?_,(downCons.mp ord).2⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := (downCons.mp (downCons.mp ord).2).1 x h
    omega
  · change finalCost 1 b + 2*((i-1)::j::s).sum = n
    rw [List.sum_cons] at mass ⊢
    omega
  simp [undoTicket,firstN,pos,Nat.sub_add_cancel (show 1 ≤ i by omega)]

-- A single even part makes the minimal target cost two units larger.
-- In the tied case redirect to the row with three even parts, where
-- the first two entries differ by exactly one.
theorem serveTie (k i : ℕ) (s : Parts) (len : (i::i::s).length = 1+(k+2))
    (ord : Audit.A8081.falling 0 (i::i::s)) (mass : initialCost 1 (k+2)+2*(i::i::s).sum = n) :
    served n ⟨1,k+2,i::i::s⟩ := by
  have e : initialCost 1 (k+2) = finalCost 3 k +2*(2*k+1) := by
    rw [initialCost,ite_eq_right (by omega : k+2≠0),finalCost,
      ite_eq_right (by decide : ¬(3:ℕ)=0)]
    have w : (1+(k+2))^2 = k^2+6*k+9 := by ring
    omega
  have weak := (downCons.mp ord).2
  have cap := (downCons.mp weak).1
  refine ⟨⟨3,k,(i+k+1)::(i+k)::s⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · simp only [List.length_cons] at len ⊢
    omega
  · rw [downCons,downCons]
    refine ⟨?_,fun t ht => (cap _ ht).trans (Nat.le_add_right _ _),(downCons.mp weak).2⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := cap _ h;omega
  · change finalCost 3 k + 2*((i+k+1)::(i+k)::s).sum=n
    simp only [List.sum_cons] at mass ⊢
    omega
  · intro _
    left
    exact Nat.lt_succ_self _
  have diff : ¬(k=1 ∧ (i+k+1=i+k ∨ firstN s = i+k)) := by
    have := topLE weak;omega
  unfold firstN at diff
  have cut : i+k+1-(k+1)=i := by omega
  simp [undoTicket,firstN,cut]
  simp at diff
  exact diff

theorem serveShort (i : ℕ) (hn : 8 ≤ n) (mass : initialCost 1 1 + 2*[i,i].sum=n) :
    served n ⟨1,1,[i,i]⟩ := by
  have w : 3+4*i=n := by norm_num [initialCost] at mass;omega
  by_cases eq : i=2
  · subst i
    have : n=11 := by omega
    subst n
    refine ⟨⟨3,1,[1,0,0,0]⟩,?_,?_,?_⟩ <;>
      norm_num [ticketOK,Audit.A8081.falling,initialCost,finalCost,undoTicket,targetOK,firstN]
  refine ⟨⟨3,1,[i-2,i-2,1,0]⟩,?_,?_,?_⟩
  · norm_num [ticketOK,finalCost,Audit.A8081.falling];omega
  · simp [targetOK,firstN]
  simp [undoTicket,firstN,Nat.sub_add_cancel (show 2 ≤ i by omega)]
  omega

theorem serveAll (hn : 8 ≤ n) {t : Ticket} (h : ticketOK initialCost n t) :
    served n t := by
  obtain ⟨a,b,s⟩ := t
  obtain ⟨len,ord,mass⟩ := h
  change s.length=a+b at len
  change Audit.A8081.falling 0 s at ord
  change initialCost a b + 2*s.sum=n at mass
  cases s with
  | nil =>
    rw [List.length_nil] at len
    simp [show a=0 by omega,show b=0 by omega,initialCost] at mass
    omega
  | cons i s =>
    by_cases single : a=1 ∧ 0<b
    · obtain ⟨rfl,pos⟩ := single
      cases s with
      | nil => simp at len;omega
      | cons j s =>
        rcases ((downCons.mp ord).1 j List.mem_cons_self).eq_or_lt with same|lt
        · change j = i at same
          subst j
          rcases eq_or_lt_of_le (show 1 ≤ b from pos) with low|hi
          · change 1=b at low
            subst b
            have emp : s=[] := by simpa using len
            subst s
            exact serveShort i hn mass
          obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ b by omega)
          exact serveTie k i s len ord mass
        exact serveOne b i j s pos len ord mass lt
    exact serveNormal a b i s len ord mass single

theorem reservedWitness (hn : 8 ≤ n) :
    ∃ w : Ticket, ticketOK finalCost n w ∧ ¬targetOK w := by
  let x := n/4
  have aux := Nat.mod_lt n (by decide : 0 < 4)
  have div : n=4*x+n%4 := (Nat.div_add_mod n 4).symm
  interval_cases h : n%4
  · refine ⟨⟨2,0,[x-1,x-1]⟩,?_⟩
    norm_num [ticketOK,Audit.A8081.falling,finalCost,targetOK,firstN]
    omega
  · refine ⟨⟨3,1,[x-2,x-2,0,0]⟩,?_⟩
    norm_num [ticketOK,Audit.A8081.falling,finalCost,targetOK,firstN]
    omega
  · refine ⟨⟨3,0,[x-1,x-1,0]⟩,?_⟩
    norm_num [ticketOK,Audit.A8081.falling,finalCost,targetOK,firstN]
    omega
  refine ⟨⟨4,1,[x-2,x-2,0,0,0]⟩,?_⟩
  norm_num [ticketOK,Audit.A8081.falling,finalCost,targetOK,firstN]
  omega

theorem prove_claim_7 : Audit.A8081.claim_7 := by
  intro n hn
  let A := familyP n 0 once once
  let B := familyP n 1 once free
  have encode (z : A) : ∃ t : Ticket, ticketOK finalCost n t ∧ targetOK t ∧
      originalP (undoTicket t) = z.val := by
    obtain ⟨s,good,eq⟩ := describeSource z.property
    obtain ⟨t,ok,tag,back⟩ := serveAll hn good
    exact ⟨t,ok,tag,by rw [back,eq]⟩
  choose code ok tag undoCode using encode
  let f (z : A) := outcome (code z)
  have inj : Function.Injective f := by
    intro x y eq
    have key := outcomeInj (ok x) (ok y) eq
    apply Subtype.ext
    rw [← undoCode x,← undoCode y,key]
  have sub : A.attach.image f ⊆ B := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact makeOutcome (ok x)
  have proper : A.attach.image f ⊂ B := by
    obtain ⟨w,good,none⟩ := reservedWitness hn
    refine (ssubset_iff_of_subset sub).mpr ⟨_,makeOutcome good,?_⟩
    intro hz
    obtain ⟨z,_,eq⟩ := mem_image.mp hz
    exact none ((outcomeInj (ok z) good eq) ▸ tag z)
  change A.card < B.card
  rw [← card_attach,← card_image_of_injective _ inj]
  exact card_lt_card proper

end Sub.S10302

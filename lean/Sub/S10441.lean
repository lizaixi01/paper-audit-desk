import Mathlib
import Audit.A8081

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10441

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


-- The lower block consists of distinct odds.  If it has b > 0 terms,
-- the smallest possible upper even part is 2*b, and otherwise it is 2.
def source11 (z : Ticket) : SplitPair :=
  (stair (if z.od=0 then 2 else 2*z.od) 0 (z.data.take z.ev),
   (stair 1 1 (z.data.drop z.ev)).reverse)

def cost11 (a b : ℕ) := if b=0 then 2*a else b^2+2*a*b

theorem weight11 (a b : Parts) :
    (stair (if b.length=0 then 2 else 2*b.length) 0 a).sum +
    (stair 1 1 b).reverse.sum = cost11 a.length b.length + 2*(a++b).sum := by
  have low := stairSum 1 1 b
  have top := stairSum (if b.length=0 then 2 else 2*b.length) 0 a
  rw [cost11,List.sum_reverse,List.sum_append]
  by_cases emp : b.length=0
  · rw [ite_eq_left emp] at top
    rw [ite_eq_left emp,ite_eq_left emp]
    rw [emp] at low
    nlinarith only [low,top]
  rw [ite_eq_right emp] at top
  rw [ite_eq_right emp,ite_eq_right emp]
  nlinarith only [low,top]

theorem describe11 {n : ℕ} {z : SplitPair} (h : z ∈ familyP n 0 free once) :
    ∃ t, ticketOK cost11 n t ∧ source11 t = z := by
  obtain ⟨x,y⟩ := z
  obtain ⟨mass,shapeXY,_⟩ := famMem.mp h
  change x.sum+y.sum=n at mass
  change shape 0 0 1 1 x y at shapeXY
  obtain ⟨cx,cy,fx,ry,sep⟩ := shapeXY
  obtain ⟨b,ob,ey⟩ : ∃ b, Audit.A8081.falling 0 b ∧ stair 1 1 b = y.reverse := by
    apply decodeStair le_rfl
    exact ⟨(fallRev _ _).mpr ry,fun i hi => cy i (List.mem_reverse.mp hi)⟩
  have yb : (stair 1 1 b).reverse = y := by rw [ey,List.reverse_reverse]
  subst y
  let H := if b.length=0 then 2 else 2*b.length
  have lb (i) (hi : i ∈ x) : H ≤ i := by
    by_cases empty : b=[]
    · have := cx i hi
      simp [H,empty]
      omega
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil b empty
    obtain ⟨k,hk,big⟩ := (stairEnds 1 1 ob hj).2
    have test := sep _ hi _ (List.mem_reverse.mpr hk)
    have pos := List.length_pos_of_mem hj
    unfold H
    rw [ite_eq_right pos.ne']
    omega
  obtain ⟨a,oa,ex⟩ : ∃ a, Audit.A8081.falling 0 a ∧ stair H 0 a = x := by
    apply decodeStair (by decide)
    refine ⟨fx,fun i hi => ⟨lb i hi,?_⟩⟩
    have := (cx i hi).2
    unfold H
    split <;> omega
  subst x
  have step : H=1+2*1*(b.length-1)+1 := by unfold H; split <;> omega
  simp only [List.mem_reverse] at sep
  have ord : Audit.A8081.falling 0 (a++b) :=
    List.pairwise_append.mpr ⟨oa,ob,(crossStair oa ob step).mp sep⟩
  refine ⟨⟨a.length,b.length,a++b⟩,⟨List.length_append,ord,?_⟩,?_⟩
  · exact (weight11 a b).symm.trans mass
  simp [source11,H]

def gap11 : Parts → ℕ
  | i::j::_ => i-j
  | _ => 0

private def shortTrim11 (a : Parts) : Parts := a.map (· - 1000)

private theorem shortPrepend11 {i j : ℕ} {s : Parts} (h : j ≤ i)
    (ord : Audit.A8081.falling 0 (j::s)) :
    Audit.A8081.falling 0 (i::j::s) := by
  refine downCons.mpr ⟨?_,ord⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|m
  · exact h
  exact ((downCons.mp ord).1 _ m).trans h

-- If every step down to zero were less than 1000, the top part would
-- be less than 1000 times the number of entries. Stop at the first large step.
private theorem shortCut11 {i : ℕ} {s : Parts} (ord : Audit.A8081.falling 0 (i::s))
    (big : 1000*(i::s).length ≤ i) :
    ∃ p q : Parts, s = p ++ q ∧ (∀ j ∈ i::p, 1000 ≤ j) ∧
      Audit.A8081.falling 0 ((i-1000)::(shortTrim11 p ++ q)) := by
  induction s generalizing i with
  | nil =>
    exact ⟨[],[],rfl,by simpa using big,by simp [shortTrim11,Audit.A8081.falling]⟩
  | cons j s ih =>
    obtain ⟨hi,o⟩ := downCons.mp ord
    have le : j ≤ i := hi j (by simp)
    rw [List.length_cons] at big
    by_cases wide : j+1000 ≤ i
    · exact ⟨[],j::s,rfl,by simp; omega,shortPrepend11 (by omega) o⟩
    obtain ⟨p,q,rfl,large,sorted⟩ := ih o (by omega)
    refine ⟨j::p,q,rfl,?_,shortPrepend11 (Nat.sub_le_sub_right le 1000) sorted⟩
    exact List.forall_mem_cons.mpr ⟨by omega,large⟩

private theorem shortSumBound11 {i : ℕ} {s : Parts} (h : ∀ x ∈ s, x ≤ i) :
    s.sum ≤ i*s.length := by
  induction s with
  | nil => simp
  | cons j s ih =>
    obtain ⟨hj,hs⟩ := List.forall_mem_cons.mp h
    have := ih hs
    rw [List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem shortLarge11 {a b i n : ℕ} {s : Parts} (hn : 10^6 ≤ n) (l : a+b ≤ 9)
    (hb : 0 < b) (ok : ticketOK cost11 n ⟨a,b,i::i::s⟩) :
    1000*(i::s).length ≤ i := by
  obtain ⟨len,ord,mass⟩ := ok
  change (i::i::s).length=a+b at len
  change cost11 a b + 2*(i::i::s).sum=n at mass
  rw [cost11,ite_eq_right hb.ne',pow_two,mul_assoc] at mass
  have ab : a*b ≤ 9*9 := Nat.mul_le_mul (by omega) (by omega)
  have bb : b*b ≤ 9*9 := Nat.mul_le_mul (by omega) (by omega)
  have step : ∀ x ∈ i::i::s, x ≤ i :=
    List.forall_mem_cons.mpr ⟨le_rfl,(downCons.mp ord).1⟩
  have := (shortSumBound11 step).trans (Nat.mul_le_mul_left i (len.le.trans l))
  rw [List.length_cons] at len
  omega

private theorem shortTrimSum11 {p : Parts} (large : ∀ j ∈ p, 1000 ≤ j) :
    (shortTrim11 p).sum + 1000*p.length = p.sum := by
  induction p with
  | nil => simp [shortTrim11]
  | cons i p ih =>
    obtain ⟨hi,hp⟩ := List.forall_mem_cons.mp large
    have := ih hp
    change ((i-1000) :: shortTrim11 p).sum + _ = _
    rw [List.sum_cons,List.sum_cons,List.length_cons]
    omega

private theorem shortRestore11 {p : Parts} (large : ∀ j ∈ p, 1000 ≤ j) :
    (shortTrim11 p).map (·+1000) = p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    obtain ⟨hi,hp⟩ := List.forall_mem_cons.mp large
    change (i-1000+1000) :: (shortTrim11 p).map (·+1000) = i::p
    rw [Nat.sub_add_cancel hi,ih hp]

private theorem shortPad11 {p : Parts} (ord : Audit.A8081.falling 0 p) (k : ℕ) :
    Audit.A8081.falling 0 (p ++ List.replicate k 0) := by
  refine List.pairwise_append.mpr ⟨ord,?_,?_⟩
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ,List.pairwise_cons]
      exact ⟨by simp,ih⟩
  simp

-- The odd count records b. The even count encodes both the initial segment length
-- and a*b, while exactly compensating for the mass removed from that initial segment.
private def shortEv11 (a b j : ℕ) := 1000*j + a*b - (5*b+12)

private def shortInv11 (u : Ticket) : Ticket :=
  let b := u.od - 4
  let tag := u.ev + (5*b+12)
  let a := (tag % 1000) / b
  let j := tag / 1000
  ⟨a,b,((u.data.take j).map (·+1000)) ++ (u.data.drop j).take (a+b-j)⟩

private theorem shortBack11 {p q : Parts} {a b : ℕ} (k : ℕ)
    (len : (p++q).length = a+b) (l : a+b ≤ 9) (hb : 0 < b)
    (pos : 2 ≤ p.length) (large : ∀ j ∈ p, 1000 ≤ j) :
    shortInv11 ⟨shortEv11 a b p.length,b+4,
      shortTrim11 p ++ q ++ List.replicate k 0⟩ = ⟨a,b,p++q⟩ := by
  have ab : a*b ≤ 9*9 := Nat.mul_le_mul (by omega) (by omega)
  have bound : shortEv11 a b p.length + (5*b+12) = 1000*p.length+a*b := by
    unfold shortEv11; omega
  have rem : (1000*p.length+a*b)%1000 = a*b := by omega
  have div : (1000*p.length+a*b)/1000 = p.length := by omega
  have trim : (shortTrim11 p).length = p.length := by simp [shortTrim11]
  rw [List.length_append] at len
  simp only [shortInv11,Nat.add_sub_cancel,bound,rem,div,Nat.mul_div_cancel _ hb]
  rw [List.append_assoc,show a+b-p.length=q.length by omega,←trim,
    List.take_left,List.drop_left,List.take_left,shortRestore11 large]

private theorem shortStore11 {a b n : ℕ} {p q : Parts}
    (l : a+b ≤ 9) (hb : 0 < b) (pos : 2 ≤ p.length)
    (large : ∀ j ∈ p, 1000 ≤ j) (ord : Audit.A8081.falling 0 (shortTrim11 p ++ q))
    (tie : ∀ t : Parts, gap11 (shortTrim11 p ++ t) = 0)
    (ok : ticketOK cost11 n ⟨a,b,p++q⟩) :
    ∃ u, ticketOK finalCost n u ∧ 4 ≤ u.ev ∧ 4 ≤ u.od ∧
      gap11 u.data < u.ev*u.od-(u.ev+u.od) ∧ shortInv11 u = ⟨a,b,p++q⟩ := by
  let ev := shortEv11 a b p.length
  let k := ev+(b+4)-(a+b)
  have h : 4 ≤ ev ∧ ev + (5*b+12) = 1000*p.length+a*b := by
    unfold ev shortEv11
    omega
  have price : finalCost ev (b+4) = cost11 a b + 2*(1000*p.length) := by
    rw [cost11,ite_eq_right hb.ne',finalCost,ite_eq_right (by omega)]
    nlinarith only [h.2]
  obtain ⟨len,_,mass⟩ := ok
  change (p++q).length=a+b at len
  change cost11 a b + 2*(p++q).sum=n at mass
  refine ⟨⟨ev,b+4,shortTrim11 p ++ q ++ List.replicate k 0⟩,
    ⟨?_,shortPad11 ord k,?_⟩,h.1,by simp,?_,shortBack11 k len l hb pos large⟩
  · simp only [List.length_append,shortTrim11,List.length_map,List.length_replicate,k]
    rw [List.length_append] at len
    omega
  · have := shortTrimSum11 large
    rw [List.sum_append] at mass
    simp only [price,List.sum_append,List.sum_replicate,nsmul_eq_mul,mul_zero,add_zero]
    omega
  change gap11 (shortTrim11 p ++ q ++ List.replicate k 0) < ev*(b+4)-(ev+(b+4))
  rw [List.append_assoc,tie]
  have := Nat.mul_le_mul_right (b+4) h.1
  have := Nat.mul_le_mul_left ev (show 4 ≤ b+4 by omega)
  omega

theorem short11 : ∃ (N : ℕ) (inv : Ticket → Ticket), ∀ n, N ≤ n →
    ∀ (a b i : ℕ) (s : Parts), a+b ≤ 9 → 0<a → 0<b → (a=1 ∨ b=1) →
    ticketOK cost11 n ⟨a,b,i::i::s⟩ →
    ∃ u, ticketOK finalCost n u ∧ 4 ≤ u.ev ∧ 4 ≤ u.od ∧
      gap11 u.data < u.ev*u.od-(u.ev+u.od) ∧ inv u=⟨a,b,i::i::s⟩ := by
  refine ⟨10^6,shortInv11,?_⟩
  intro n hn a b i s l _ hb _ ok
  have big := shortLarge11 hn l hb ok
  obtain ⟨p,q,rfl,large,ord⟩ := shortCut11 (downCons.mp ok.2.1).2 big
  exact shortStore11 (p:=i::i::p) (q:=q) l hb (by simp)
    (List.forall_mem_cons.mpr ⟨large i (by simp),large⟩) (shortPrepend11 le_rfl ord)
    (fun _ => Nat.sub_self _) ok

variable {a b i j n : ℕ} {s : Parts} {inv : Ticket → Ticket}

def addTop11 (d : ℕ) : Parts → Parts
  | [] => []
  | x::s => (x+d)::s

def cutTop11 (d : ℕ) : Parts → Parts
  | [] => []
  | x::s => (x-d)::s

def expand11 (m : ℕ) (s : Parts) :=
  (s.take m).map Nat.succ ++ s.drop m

-- With a,b both at least two the usual map raises the first row by
-- ab-a-b. Smaller first gaps can therefore be reserved for the tied cases.
def decode11 (inv : Ticket → Ticket) (a b : ℕ) (s : Parts) : Ticket :=
  let d := gap11 s
  if a=0 ∨ b=0 then ⟨a,b,s⟩ else
  if a=1 ∨ b=1 then ⟨a,b,addTop11 1 s⟩ else
  if a*b-(a+b) ≤ d then ⟨a,b,cutTop11 (a*b-(a+b)) s⟩ else
  if a=3 ∧ d=b-2 then ⟨1,b+2,(cutTop11 d s).map Nat.pred⟩ else
  if b=3 then
    if d=0 then ⟨a+7,1,s++List.replicate 5 0⟩
    else ⟨a+2,1,expand11 (d+5) (cutTop11 d s)⟩
  else inv ⟨a,b,s⟩

def sent11 (inv : Ticket → Ticket) (n : ℕ) (t : Ticket) :=
  ∃ u, ticketOK finalCost n u ∧ decode11 inv u.ev u.od u.data=t

theorem addTopSpec11 (d : ℕ) (h : Audit.A8081.falling 0 (i::s)) :
    Audit.A8081.falling 0 (addTop11 d (i::s)) ∧ (addTop11 d (i::s)).sum=(i::s).sum+d ∧
    cutTop11 d (addTop11 d (i::s))=i::s := by
  obtain ⟨le,ord⟩ := downCons.mp h
  exact ⟨downCons.mpr ⟨fun x hx => (le x hx).trans (Nat.le_add_right _ _),ord⟩,
    by simp [addTop11,add_right_comm],by simp [addTop11,cutTop11]⟩

theorem sendPure11 (pure : a=0 ∨ b=0) (h : ticketOK cost11 n ⟨a,b,s⟩) :
    sent11 inv n ⟨a,b,s⟩ := by
  have cost : finalCost a b=cost11 a b := by
    rcases pure with rfl|rfl <;> simp [finalCost,cost11]
  refine ⟨⟨a,b,s⟩,⟨h.1,h.2.1,?_⟩,?_⟩
  · change finalCost a b+2*s.sum=n
    rw [cost]
    exact h.2.2
  simp only [decode11,pure,ite_true]

theorem sendRegular11 (ae : 2≤a) (bo : 2≤b)
    (h : ticketOK cost11 n ⟨a,b,i::j::s⟩) : sent11 inv n ⟨a,b,i::j::s⟩ := by
  let d := a*b-(a+b)
  have ge : a+b ≤ a*b := by nlinarith
  have price : finalCost a b + 2*d = cost11 a b := by
    rw [finalCost,cost11,ite_eq_right (by omega : a≠0),ite_eq_right (by omega : b≠0)]
    rw [add_assoc,←mul_add]
    unfold d
    rw [Nat.add_sub_of_le ge,mul_assoc]
  have ord : Audit.A8081.falling 0 (i::j::s) := h.2.1
  have top := (downCons.mp ord).1 j List.mem_cons_self
  obtain ⟨sort,sum,back⟩ := addTopSpec11 d ord
  have le : d ≤ gap11 (addTop11 d (i::j::s)) := by
    simp only [addTop11,gap11]
    omega
  refine ⟨⟨a,b,addTop11 d (i::j::s)⟩,⟨h.1,sort,?_⟩,?_⟩
  · change finalCost a b+2*(addTop11 d (i::j::s)).sum=n
    rw [sum,mul_add,←add_assoc,add_right_comm,price]
    exact h.2.2
  change decode11 inv a b (addTop11 d (i::j::s))=_
  unfold decode11
  dsimp only
  rw [ite_eq_right (by omega : ¬(a=0 ∨ b=0)),ite_eq_right (by omega : ¬(a=1 ∨ b=1)),
    ite_eq_left le,back]

theorem sendLower11 (ae : 0<a) (bo : 0<b) (one : a=1 ∨ b=1) (lt : j < i)
    (h : ticketOK cost11 n ⟨a,b,i::j::s⟩) : sent11 inv n ⟨a,b,i::j::s⟩ := by
  have price : finalCost a b = cost11 a b+2 := by
    rw [finalCost,cost11,ite_eq_right ae.ne',ite_eq_right bo.ne']
    rcases one with rfl|rfl <;> ring
  have ord : Audit.A8081.falling 0 (i::j::s) := h.2.1
  obtain ⟨cap,tail⟩ := downCons.mp (downCons.mp ord).2
  refine ⟨⟨a,b,(i-1)::j::s⟩,⟨h.1,downCons.mpr ⟨?_,(downCons.mp ord).2⟩,?_⟩,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · omega
    have := cap _ m
    omega
  · change finalCost a b+2*((i-1)::j::s).sum=n
    have m : cost11 a b+2*(i::j::s).sum=n := h.2.2
    simp only [List.sum_cons] at m ⊢
    omega
  simp only [decode11,show ¬(a=0 ∨ b=0) by omega,one,ite_false,ite_true,addTop11,
    Nat.sub_add_cancel (show 1 ≤ i by omega)]

-- A single even part and b≥4 odd parts are encoded with 3 even and
-- b-2 odd parts. The added column and first gap b-4 determine the inverse.
theorem sendOneEven11 (bo : 4≤b) (h : ticketOK cost11 n ⟨1,b,i::i::s⟩) :
    sent11 inv n ⟨1,b,i::i::s⟩ := by
  have ord : Audit.A8081.falling 0 (i::i::s) := h.2.1
  have len : (i::i::s).length=1+b := h.1
  have mass : cost11 1 b+2*(i::i::s).sum=n := h.2.2
  have up : Audit.A8081.falling 0 ((i::i::s).map Nat.succ) :=
    List.pairwise_map.mpr (ord.imp fun {_ _} m => by omega)
  let d := b-4
  let z := addTop11 d ((i::i::s).map Nat.succ)
  obtain ⟨sort,sum,back⟩ := addTopSpec11 d up
  have total : z.sum=(i::i::s).sum+(1+b)+d := by
    have plus (p : Parts) : (p.map Nat.succ).sum=p.sum+p.length := by
      induction p with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
    rw [←len,←plus]
    exact sum
  have restore : (cutTop11 d z).map Nat.pred=i::i::s := by
    rw [show cutTop11 d z=(i::i::s).map Nat.succ from back]
    simp [Function.comp_def]
  have gap : gap11 z=d := by simp [z,gap11,addTop11]
  refine ⟨⟨3,b-2,z⟩,⟨?_,sort,?_⟩,?_⟩
  · change z.length=3+(b-2)
    simp only [z,addTop11,List.map_cons,List.length_cons,List.length_map] at len ⊢
    omega
  · change finalCost 3 (b-2)+2*z.sum=n
    rw [total]
    rw [cost11,ite_eq_right (by omega : b≠0)] at mass
    have sq : (b-2)^2+4*b=b^2+4 := by
      have : b-2+2=b := by omega
      nlinarith
    rw [finalCost,ite_eq_right (by decide : ¬(3:ℕ)=0)]
    unfold d
    rw [show 2*1*b=2*b by simp] at mass
    omega
  change decode11 inv 3 (b-2) z=_
  unfold decode11
  dsimp only
  rw [gap,ite_eq_right (by omega : ¬(3=0 ∨ b-2=0)),
    ite_eq_right (by omega : ¬(3=1 ∨ b-2=1)),
    ite_eq_right (show ¬3*(b-2)-(3+(b-2))≤d by unfold d;omega),
    ite_eq_left (show 3=3 ∧ d=b-2-2 by unfold d;omega),restore,
    Nat.sub_add_cancel (show 2≤b by omega)]

theorem positive11 (h : Audit.A8081.falling 0 s) :
    ∃ p : Parts, ∃ r, s=p++List.replicate r 0 ∧ ∀ x ∈ p, 0 < x := by
  induction s with
  | nil => exact ⟨[],0,rfl,by simp⟩
  | cons x s ih =>
    obtain ⟨cap,ord⟩ := downCons.mp h
    by_cases z : x=0
    · refine ⟨[],(x::s).length,?_,by simp⟩
      have eq : s=List.replicate s.length 0 :=
        List.eq_replicate_iff.mpr ⟨rfl,fun y hy => by have := cap y hy; omega⟩
      simp only [List.nil_append,List.length_cons,List.replicate_succ]
      exact congrArg₂ List.cons z eq
    obtain ⟨p,r,e,pos⟩ := ih ord
    refine ⟨x::p,r,by rw [List.cons_append,e],?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · omega
    exact pos y m

theorem reduce11 {p : Parts} {r : ℕ} (e : s=p++List.replicate r 0) (pos : ∀ x ∈ p, 0 < x) :
    (s.map Nat.pred).sum+p.length=s.sum ∧ expand11 p.length (s.map Nat.pred)=s := by
  have sub : (p.map Nat.pred).sum+p.length=p.sum := by
    clear e
    induction p with
    | nil => rfl
    | cons x t ih =>
      have h := pos x List.mem_cons_self
      have h' := ih (fun y m => pos y (List.mem_cons_of_mem _ m))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.pred_eq_sub_one]
      omega
  have back : (p.map Nat.pred).map Nat.succ=p := by
    rw [List.map_map]
    exact (List.map_congr_left (g:=id) fun i hi => Nat.succ_pred_eq_of_pos (pos i hi)).trans
      (List.map_id _)
  rw [e,List.map_append,List.map_replicate,Nat.pred_zero]
  refine ⟨?_,?_⟩
  · rw [List.sum_append,List.sum_append]
    omega
  have len : (p.map Nat.pred).length=p.length := List.length_map _
  rw [expand11,List.take_left' len,List.drop_left' len,back]

-- Removing five trailing zero rows pays precisely for changing one odd
-- part into three. A zero first gap tells the inverse to append them.
theorem sendZero11 (ae : 9≤a) (h : ticketOK cost11 n ⟨a,1,i::i::s⟩)
    {p : Parts} {r : ℕ} (cut : i::i::s=p++List.replicate r 0) (lo : p.length≤5) :
    sent11 inv n ⟨a,1,i::i::s⟩ := by
  have len : (i::i::s).length=a+1 := h.1
  have ord : Audit.A8081.falling 0 (i::i::s) := h.2.1
  have mass : cost11 a 1+2*(i::i::s).sum=n := h.2.2
  have cap : 5≤r := by
    rw [cut,List.length_append,List.length_replicate] at len
    omega
  let z := p++List.replicate (r-5) 0
  have back : z++List.replicate 5 0=i::i::s := by
    rw [cut,show z=p++List.replicate (r-5) 0 from rfl,List.append_assoc,
      ←List.replicate_add,Nat.sub_add_cancel cap]
  rw [←back] at len ord mass
  rw [List.length_append,List.length_replicate] at len
  have gap : gap11 z=0 := by
    have le : 2 ≤ z.length := by omega
    have : gap11 (z++List.replicate 5 0)=0 := by rw [back];simp [gap11]
    generalize z = u at this le ⊢
    cases u with
    | nil => simp at le
    | cons x z =>
      cases z with
      | nil => simp at le
      | cons y z => exact this
  refine ⟨⟨a-7,3,z⟩,⟨by change z.length=a-7+3;omega,(List.pairwise_append.mp ord).1,?_⟩,?_⟩
  · change finalCost (a-7) 3+2*z.sum=n
    rw [finalCost,ite_eq_right (by omega : a-7≠0)]
    simp [cost11] at mass
    omega
  change decode11 inv (a-7) 3 z=_
  unfold decode11
  dsimp only
  rw [gap,ite_eq_right (by omega : ¬(a-7=0 ∨ 3=0)),
    ite_eq_right (by omega : ¬(a-7=1 ∨ 3=1)),
    ite_eq_right (show ¬(a-7)*3-(a-7+3)≤0 by omega),
    ite_eq_right (show ¬(a-7=3 ∧ (0:ℕ)=3-2) by omega),
    ite_eq_left (rfl : 3=3),ite_eq_left (rfl : (0:ℕ)=0),back,
    Nat.sub_add_cancel (show 7≤a by omega)]

-- Otherwise remove one unit from each positive row, then put all but five
-- units back in the first row. The new first gap records the column height.
theorem sendColumn11 (ae : 9≤a) (h : ticketOK cost11 n ⟨a,1,i::i::s⟩)
    {p : Parts} {r : ℕ} (cut : i::i::s=p++List.replicate r 0)
    (pos : ∀ x ∈ p, 0 < x) (hi : 5 < p.length) :
    sent11 inv n ⟨a,1,i::i::s⟩ := by
  have len : (i::i::s).length=a+1 := h.1
  have ord : Audit.A8081.falling 0 (i::i::s) := h.2.1
  have mass : cost11 a 1+2*(i::i::s).sum=n := h.2.2
  have cap : p.length ≤ a+1 := by
    rw [cut,List.length_append] at len
    omega
  obtain ⟨sub,restore⟩ := reduce11 cut pos
  have down : Audit.A8081.falling 0 ((i::i::s).map Nat.pred) :=
    List.pairwise_map.mpr (ord.imp fun {_ _} t => by simp only [Nat.pred_eq_sub_one];omega)
  let d := p.length-5
  let z := addTop11 d ((i::i::s).map Nat.pred)
  obtain ⟨sort,sum,back⟩ := addTopSpec11 d down
  have total : z.sum=((i::i::s).map Nat.pred).sum+d := sum
  have undo : cutTop11 d z=(i::i::s).map Nat.pred := back
  have gap : gap11 z=d := by simp [z,gap11,addTop11]
  refine ⟨⟨a-2,3,z⟩,⟨?_,sort,?_⟩,?_⟩
  · change z.length=a-2+3
    simp only [z,List.map_cons,addTop11,List.length_cons,List.length_map] at len ⊢
    omega
  · change finalCost (a-2) 3+2*z.sum=n
    rw [finalCost,ite_eq_right (by omega : a-2≠0),total]
    rw [cost11,ite_eq_right (by decide : ¬(1:ℕ)=0),mul_one] at mass
    unfold d
    omega
  change decode11 inv (a-2) 3 z=_
  unfold decode11
  dsimp only
  rw [gap]
  have cost : d < (a-2)*3-(a-2+3) := by unfold d;omega
  have nonzero : d≠0 := by unfold d;omega
  rw [ite_eq_right (by omega : ¬(a-2=0 ∨ 3=0)),
    ite_eq_right (by omega : ¬(a-2=1 ∨ 3=1)),ite_eq_right (not_le.mpr cost),
    ite_eq_right (show ¬(a-2=3 ∧ d=3-2) by omega),
    ite_eq_left (rfl : 3=3),ite_eq_right nonzero,
    undo,show d+5=p.length by unfold d;omega,restore,
    Nat.sub_add_cancel (show 2≤a by omega)]

theorem sendAll11
    (short : ∀ (a b i : ℕ) (s : Parts), a+b ≤ 9 → 0<a → 0<b → (a=1 ∨ b=1) →
      ticketOK cost11 n ⟨a,b,i::i::s⟩ →
      ∃ u, ticketOK finalCost n u ∧ 4 ≤ u.ev ∧ 4 ≤ u.od ∧
        gap11 u.data < u.ev*u.od-(u.ev+u.od) ∧ inv u=⟨a,b,i::i::s⟩)
    {t : Ticket} (h : ticketOK cost11 n t) : sent11 inv n t := by
  obtain ⟨a,b,s⟩ := t
  by_cases pure : a=0 ∨ b=0
  · exact sendPure11 pure h
  have len : s.length=a+b := h.1
  cases s with
  | nil => simp at len;omega
  | cons i s =>
    cases s with
    | nil => simp at len;omega
    | cons j s =>
      by_cases one : a=1 ∨ b=1
      · have ord : Audit.A8081.falling 0 (i::j::s) := h.2.1
        have bound : j ≤ i := (downCons.mp ord).1 _ List.mem_cons_self
        rcases bound.eq_or_lt with rfl|lt
        · by_cases many : a=1 ∧ 4≤b
          · obtain ⟨rfl,bo⟩ := many
            exact sendOneEven11 bo h
          by_cases few : a+b≤9
          · obtain ⟨u,ok,ae,bo,gap,back⟩ := short _ _ _ _ few (by omega) (by omega) one h
            refine ⟨u,ok,?_⟩
            unfold decode11
            dsimp only
            rw [ite_eq_right (by omega : ¬(u.ev=0 ∨ u.od=0)),
              ite_eq_right (by omega : ¬(u.ev=1 ∨ u.od=1)),ite_eq_right (not_le.mpr gap),
              ite_eq_right (by omega : ¬(u.ev=3 ∧ gap11 u.data=u.od-2)),
              ite_eq_right (by omega : u.od≠3)]
            exact back
          have : b=1 := by omega
          subst b
          obtain ⟨p,r,cut,pos⟩ := positive11 ord
          rcases le_or_gt p.length 5 with small|big
          · exact sendZero11 (by omega) h cut small
          exact sendColumn11 (by omega) h cut pos big
        exact sendLower11 (by omega) (by omega) one lt h
      exact sendRegular11 (by omega) (by omega) h

theorem ac11 : ∀ᶠ n : ℕ in atTop, cnt n 0 free once ≤ cnt n 1 once free := by
  obtain ⟨N,inv,short⟩ := short11
  filter_upwards [eventually_ge_atTop N] with n hn
  let A := familyP n 0 free once
  let B := familyP n 1 once free
  have encode (z : A) : ∃ t : Ticket, ticketOK finalCost n t ∧
      source11 (decode11 inv t.ev t.od t.data) = z.val := by
    obtain ⟨s,good,eq⟩ := describe11 z.property
    obtain ⟨t,ok,back⟩ := sendAll11 (short n hn) good
    exact ⟨t,ok,by rw [back,eq]⟩
  choose code ok undoCode using encode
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
  change A.card ≤ B.card
  rw [← card_attach,← card_image_of_injective _ inj]
  exact card_le_card sub


open Audit.A8081 Audit.A8081.Rule Finset Filter
open scoped Classical

-- For sorted lists strict separation is exactly the absence of repetitions.
theorem fallOnce11 (a : Parts) :
    Audit.A8081.falling 1 a ↔ Audit.A8081.falling 0 a ∧ a.Nodup := by
  simp only [Audit.A8081.falling,List.Nodup,List.pairwise_iff_get]
  constructor
  · intro h
    exact ⟨fun i j e => by have := h i j e; omega,
      fun i j e => by have := h i j e; omega⟩
  rintro ⟨weak,distinct⟩ i j e
  have := weak i j e
  have := distinct i j e
  omega

theorem riseOnce11 (a : Parts) : rising 1 a ↔ rising 0 a ∧ a.Nodup := by
  simpa only [fallRev,List.nodup_reverse] using fallOnce11 a.reverse

theorem splitUpper11 (n p : ℕ) (v : Rule) :
    cnt n p once v + cnt n p repeated v = cnt n p free v := by
  let S := familyP n p free v
  have a : familyP n p once v = S.filter (fun z => z.1.Nodup) := by
    ext z
    simp [S,famMem,admissible,shape,stride,demand,fallOnce11]
    tauto
  have b : familyP n p repeated v = S.filter (fun z => ¬z.1.Nodup) := by
    ext z
    simp [S,famMem,admissible,stride,demand]
    tauto
  unfold cnt
  rw [a,b]
  exact card_filter_add_card_filter_not (s:=S) (fun z => z.1.Nodup)

theorem splitLower11 (n p : ℕ) (u : Rule) :
    cnt n p u once + cnt n p u repeated = cnt n p u free := by
  let S := familyP n p u free
  have a : familyP n p u once = S.filter (fun z => z.2.Nodup) := by
    ext z
    simp [S,famMem,admissible,shape,stride,demand,riseOnce11]
    tauto
  have b : familyP n p u repeated = S.filter (fun z => ¬z.2.Nodup) := by
    ext z
    simp [S,famMem,admissible,stride,demand]
    tauto
  unfold cnt
  rw [a,b]
  exact card_filter_add_card_filter_not (s:=S) (fun z => z.2.Nodup)

theorem point11 {n : ℕ} (hn : 3 ≤ n)
    (ac : cnt n 0 free once ≤ cnt n 1 once free)
    (ab : cnt n 1 once free < cnt n 1 free once) :
    cnt n 1 free repeated < cnt n 1 repeated free ∧
    cnt n 1 repeated free < cnt n 0 free repeated := by
  have := (prove_claim_4 n).2 hn
  have := splitUpper11 n 1 free
  have := splitLower11 n 1 free
  have := splitLower11 n 0 free
  omega

theorem point12 {n : ℕ} (hn : 11 ≤ n)
    (ac : cnt n 0 free once ≤ cnt n 1 once free)
    (ab : cnt n 1 once free < cnt n 1 free once) :
    cnt n 0 repeated once < cnt n 1 once repeated ∧
    cnt n 1 once repeated < cnt n 1 repeated once := by
  have := (prove_claim_2 n).2 hn
  have := splitUpper11 n 0 once
  have := splitLower11 n 1 once
  have := splitUpper11 n 1 once
  omega

theorem weakBridge11
    (ac : ∀ᶠ n : ℕ in atTop, cnt n 0 free once ≤ cnt n 1 once free)
    (ab : ∀ᶠ n : ℕ in atTop, cnt n 1 once free < cnt n 1 free once) :
    claim_11 ∧ claim_12 ∧ claim_13 := by
  have first : claim_11 := by
    unfold claim_11
    filter_upwards [eventually_ge_atTop 3,ac,ab] with _ hn a b
    exact point11 hn a b
  refine ⟨first,?_,first⟩
  unfold claim_12
  filter_upwards [eventually_ge_atTop 11,ac,ab] with _ hn a b
  exact point12 hn a b

theorem bridge11
    (ac : ∀ᶠ n : ℕ in atTop, cnt n 0 free once < cnt n 1 once free)
    (ab : ∀ᶠ n : ℕ in atTop, cnt n 1 once free < cnt n 1 free once) :
    claim_11 ∧ claim_12 ∧ claim_13 :=
  weakBridge11 (ac.mono fun _ h => h.le) ab

open Audit.A8081 Audit.A8081.Rule Finset Filter
open scoped Classical

noncomputable def p11 (n : ℕ) := ((boundedLists n n).filter fun l =>
  l.sum=n ∧ Audit.A8081.falling 0 l ∧ ∀ x ∈ l, 0<x).card

noncomputable def ways (m n : ℕ) :=
  if m≤n ∧ (n-m)%2=0 then p11 ((n-m)/2) else 0

theorem boundedMem11 {a : Parts} {n k : ℕ} (h : ∀ x ∈ a, 0 < x) (hs : a.sum ≤ n) (ht : a.sum ≤ k) :
    a ∈ boundedLists n k := by
  induction k generalizing a with
  | zero =>
    cases a with
    | nil => simp [boundedLists]
    | cons i a =>
      have := h i (by simp)
      rw [List.sum_cons] at ht
      omega
  | succ k ih =>
    cases a with
    | nil => simp [boundedLists]
    | cons i a =>
      have := h i (by simp)
      rw [List.sum_cons] at hs ht
      have rest := ih (a:=a) (fun j hj => h _ (List.mem_cons_of_mem _ hj)) (by omega) (by omega)
      rw [boundedLists]
      exact mem_insert_of_mem (mem_image.mpr ⟨(i,a),
        mem_product.mpr ⟨mem_range.mpr (by omega),rest⟩,rfl⟩)

noncomputable def wayLists11 (m n : ℕ) : Finset Parts :=
  (boundedLists n n).filter (fun l =>
    m+2*l.sum=n ∧ Audit.A8081.falling 0 l ∧ ∀ x ∈ l, 0<x)

theorem wayListsMem11 {m n : ℕ} {l : Parts} :
    l ∈ wayLists11 m n ↔ m+2*l.sum=n ∧ Audit.A8081.falling 0 l ∧ ∀ x ∈ l, 0<x := by
  refine ⟨fun z => (mem_filter.mp z).2,fun z => mem_filter.mpr ⟨?_,z⟩⟩
  have := z.1
  exact boundedMem11 z.2.2 (by omega) (by omega)

theorem wayListsCard11 (m n : ℕ) : (wayLists11 m n).card=ways m n := by
  unfold ways
  split
  · rename_i good
    unfold p11
    congr 1
    ext l
    rw [wayListsMem11,mem_filter]
    refine ⟨fun ⟨sz,o,p⟩ => ⟨boundedMem11 p (by omega) (by omega),by omega,o,p⟩,?_⟩
    rintro ⟨_,sz,o,p⟩
    exact ⟨by omega,o,p⟩
  rename_i bad
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro l h
  have := (wayListsMem11.mp h).1
  omega

-- At cost j^2 the list of excesses has length at most j after
-- dropping zeros. Positive even parts force a longer list, all positive.
def readA11 (j : ℕ) (l : Parts) : SplitPair :=
  packet 1 j (if l.length ≤ j then l ++ List.replicate (j-l.length) 0 else l.map (·-1))

theorem trimA11 (a : Parts) (ord : Audit.A8081.falling 0 a) :
    ∃ l k, (∀ i ∈ l, 0 < i) ∧ a=l++List.replicate k 0 := by
  induction a with
  | nil => exact ⟨[],0,by simp,rfl⟩
  | cons i a ih =>
    obtain ⟨hi,ha⟩ := downCons.mp ord
    rcases Nat.eq_zero_or_pos i with rfl|pos
    · have az : a=List.replicate a.length 0 :=
        List.eq_replicate_iff.mpr ⟨rfl,fun j hj => by have := hi j hj; omega⟩
      exact ⟨[],a.length+1,by simp,by rw [List.replicate_succ,List.nil_append,←az]⟩
    obtain ⟨l,k,p,rfl⟩ := ih ha
    exact ⟨i::l,k,by simpa using And.intro pos p,rfl⟩

theorem readValidA11 (a b : Parts) (ord : Audit.A8081.falling 0 (a++b))
    {n : ℕ} (mass : finalCost b.length a.length + 2*(a++b).sum = n) :
    ∃ l ∈ wayLists11 (a.length^2) n, readA11 a.length l = packP 1 a b := by
  by_cases empty : b=[]
  · subst b
    simp only [List.append_nil] at ord
    obtain ⟨l,k,p,rfl⟩ := trimA11 a ord
    refine ⟨l,wayListsMem11.mpr ⟨?_,(List.pairwise_append.mp ord).1,p⟩,?_⟩
    · simpa [finalCost] using mass
    rw [readA11,ite_eq_left (by simp)]
    have same : l++List.replicate ((l++List.replicate k 0).length-l.length) 0 =
        l++List.replicate k 0 := by simp
    rw [same,packet,List.take_length,List.drop_length]
  have pos := List.length_pos_iff.mpr empty
  have sum_succ (l : Parts) : (l.map Nat.succ).sum = l.sum + l.length := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  refine ⟨(a++b).map Nat.succ,wayListsMem11.mpr ⟨?_,?_,?_⟩,?_⟩
  · rw [sum_succ,List.length_append]
    rw [finalCost,ite_eq_right pos.ne'] at mass
    omega
  · rw [Audit.A8081.falling,List.pairwise_map]
    exact List.Pairwise.imp (fun {i j} (h : j+0 ≤ i) => by omega) ord
  · intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.succ_pos j
  rw [readA11,ite_eq_right (by simp only [List.length_map,List.length_append]; omega)]
  simp [List.map_map,Function.comp_def,packet]

theorem coverA11 {n : ℕ} {z : SplitPair} (h : z ∈ familyP n 1 once free) :
    ∃ j ∈ range (n+1), ∃ l ∈ wayLists11 (j^2) n, readA11 j l = z := by
  obtain ⟨sz,cond,_⟩ := famMem.mp h
  obtain ⟨a,b,ord,rfl⟩ := unpackShape (z:=z) le_rfl cond
  have mass := (postWeight b a).symm.trans sz
  obtain ⟨l,mem,eq⟩ := readValidA11 a b ord mass
  have le : a.length ≤ a.length^2 := Nat.le_pow (by decide)
  have := (wayListsMem11.mp mem).1
  exact ⟨a.length,mem_range.mpr (by omega),l,mem,eq⟩

theorem aUpper11 (n : ℕ) : cnt n 1 once free ≤ ∑ j ∈ range (n+1), ways (j^2) n := by
  let T := fun j => (wayLists11 (j^2) n).image (readA11 j)
  have sub : familyP n 1 once free ⊆ (range (n+1)).biUnion T := by
    intro z h
    obtain ⟨j,m,l,p,eq⟩ := coverA11 h
    exact mem_biUnion.mpr ⟨j,m,mem_image.mpr ⟨l,p,eq⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro j _
  rw [←wayListsCard11]
  exact card_image_le

-- In increasing order the minimum part is visible at the front.
private def ascExtra11 (r : ℕ) (l : Parts) : Prop :=
  rising 0 l ∧ ∀ x ∈ l, r ≤ x

private theorem ascCons11 {r i : ℕ} {l : Parts} :
    ascExtra11 r (i::l) ↔ r ≤ i ∧ ascExtra11 i l := by
  simp only [ascExtra11,upCons,List.forall_mem_cons,add_zero]
  constructor
  · exact fun h => ⟨h.2.1,h.1.2,h.1.1⟩
  exact fun h => ⟨⟨h.2.2,h.2.1⟩,h.1,fun x hx => h.1.trans (h.2.2 x hx)⟩

private theorem ascNil11 {r : ℕ} : ascExtra11 r [] := by simp [ascExtra11,rising]

private noncomputable def binsExtra11 (r n : ℕ) :=
  (boundedLists n n).filter fun l => l.sum=n ∧ ascExtra11 r l

private theorem memExtra11 {r n : ℕ} {l : Parts} (p : 0 < r) :
    l ∈ binsExtra11 r n ↔ l.sum=n ∧ ascExtra11 r l := by
  refine ⟨fun m => (mem_filter.mp m).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact boundedMem11 (fun i hi => p.trans_le (h.2.2 i hi)) h.1.le h.1.le

private theorem firstExtra11 (n : ℕ) : p11 n=(binsExtra11 1 n).card := by
  unfold p11
  refine card_bij (fun l _ => l.reverse) ?_ (fun _ _ _ _ e => List.reverse_inj.mp e) ?_
  · intro l m
    obtain ⟨_,sum,ord,pos⟩ := mem_filter.mp m
    exact (memExtra11 (by decide)).mpr ⟨by simpa using sum,(riseRev _ _).mpr ord,
      fun i hi => pos i (List.mem_reverse.mp hi)⟩
  intro l m
  obtain ⟨sum,ord,pos⟩ := (memExtra11 (by decide)).mp m
  have eq : l.reverse.sum=n := by simpa using sum
  have pp : ∀ i ∈ l.reverse, 0 < i := fun i hi => pos i (List.mem_reverse.mp hi)
  exact ⟨l.reverse,mem_filter.mpr ⟨boundedMem11 pp eq.le eq.le,eq,(fallRev _ _).mpr ord,pp⟩,
    List.reverse_reverse l⟩

private theorem splitExtra11 {r n : ℕ} (p : 0 < r) (lo : r ≤ n) :
    (binsExtra11 r n).card =
      (binsExtra11 r (n-r)).card + (binsExtra11 (r+1) n).card := by
  let small := (binsExtra11 r (n-r)).image (List.cons r)
  have split : binsExtra11 r n = small ∪ binsExtra11 (r+1) n := by
    ext l
    rw [memExtra11 p,mem_union,memExtra11 (Nat.succ_pos _)]
    constructor
    · rintro ⟨mass,ord⟩
      cases l with
      | nil => exact .inr ⟨mass,ascNil11⟩
      | cons i l =>
        obtain ⟨le,rest⟩ := ascCons11.mp ord
        rcases le.eq_or_lt with rfl|gt
        · rw [List.sum_cons] at mass
          exact .inl (mem_image_of_mem _ ((memExtra11 p).mpr ⟨by omega,rest⟩))
        exact .inr ⟨mass,ascCons11.mpr ⟨gt,rest⟩⟩
    rintro (m|⟨mass,ord⟩)
    · obtain ⟨l,ml,rfl⟩ := mem_image.mp m
      obtain ⟨mass,rest⟩ := (memExtra11 p).mp ml
      exact ⟨by rw [List.sum_cons]; omega,ascCons11.mpr ⟨le_rfl,rest⟩⟩
    exact ⟨mass,ord.1,fun i hi => by have := ord.2 i hi; omega⟩
  have disj : Disjoint small (binsExtra11 (r+1) n) := by
    rw [disjoint_left]
    intro l m k
    obtain ⟨s,_,rfl⟩ := mem_image.mp m
    exact Nat.not_succ_le_self _ (ascCons11.mp ((memExtra11 (Nat.succ_pos _)).mp k).2).1
  rw [split,card_union_of_disjoint disj]
  unfold small
  rw [card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)]

private theorem stepExtra11 {n : ℕ} (h : 1 ≤ n) :
    p11 n = p11 (n-1) + (binsExtra11 2 n).card := by
  rw [firstExtra11,firstExtra11,splitExtra11 (by decide) h]

theorem pMono11 : Monotone p11 := by
  apply monotone_nat_of_le_succ
  intro n
  rw [stepExtra11 (show 1 ≤ n+1 by omega),Nat.add_sub_cancel]
  exact Nat.le_add_right _ _

-- A three-unit saving. For at least three parts, decrease the first
-- three. A fourth part then exceeds the third, leaving a tie at those
-- positions available as a marker for a pair of equal parts.
private def extraRestore11 (m : ℕ) : Parts → Parts
  | [] => []
  | [a] => [a+3]
  | [a,b] => [a+1,b+2]
  | [a,b,c] => [a+1,b+1,c+1]
  | a::b::c::d::l =>
    if c=d then [m/2,m/2] else (a+1)::(b+1)::(c+1)::d::l

private theorem saveExtra11 {m : ℕ} (h : 13 ≤ m) :
    (binsExtra11 3 m).card ≤ (binsExtra11 2 (m-3)).card := by
  apply card_le_card_of_surjOn (extraRestore11 m)
  intro l hl
  obtain ⟨mass,ord⟩ := (memExtra11 (by decide)).mp hl
  change ∃ t ∈ binsExtra11 2 (m-3), extraRestore11 m t=l
  simp only [memExtra11 (show 0 < 2 by decide)]
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,s⟩⟩⟩⟩
  · simp at mass; omega
  · refine ⟨[a-3],?_,?_⟩
    all_goals (simp only [List.sum_cons,List.sum_nil,ascCons11,ascNil11,extraRestore11,
      List.cons.injEq,and_true] at mass ord ⊢; omega)
  · simp only [List.sum_cons,List.sum_nil,ascCons11,ascNil11,and_true] at mass ord
    rcases (show a ≤ b from ord.2).eq_or_lt with eq|lt
    · refine ⟨[2,2,2,2,m-11],?_,?_⟩
      all_goals (simp only [List.sum_cons,List.sum_nil,ascCons11,ascNil11,extraRestore11,
        List.cons.injEq,and_true,ite_true]; omega)
    refine ⟨[a-1,b-2],?_,?_⟩
    all_goals (simp only [List.sum_cons,List.sum_nil,ascCons11,ascNil11,extraRestore11,
      List.cons.injEq,and_true]; omega)
  · refine ⟨[a-1,b-1,c-1],?_,?_⟩
    all_goals (simp only [List.sum_cons,List.sum_nil,ascCons11,ascNil11,extraRestore11,
      List.cons.injEq,and_true] at mass ord ⊢; omega)
  simp only [List.sum_cons,ascCons11] at mass ord
  have ne : c-1 ≠ d := by omega
  refine ⟨(a-1)::(b-1)::(c-1)::d::s,?_,?_⟩
  · simp only [List.sum_cons,ascCons11]
    exact ⟨by omega,by omega,by omega,by omega,by omega,ord.2.2.2.2⟩
  simp only [extraRestore11,ite_eq_right ne,List.cons.injEq,and_true]
  omega

theorem extra11 {m : ℕ} (h : 15 ≤ m) :
    p11 m + p11 (m-6) ≤ p11 (m-1) + p11 (m-3) := by
  have s := splitExtra11 (show 0 < 2 by decide) (show 2 ≤ m by omega)
  have t := splitExtra11 (show 0 < 2 by decide) (show 2 ≤ m-2 by omega)
  have u := saveExtra11 (show 13 ≤ m by omega)
  have v := saveExtra11 (show 13 ≤ m-2 by omega)
  have a := stepExtra11 (show 1 ≤ m by omega)
  have b := stepExtra11 (show 1 ≤ m-3 by omega)
  have c := stepExtra11 (show 1 ≤ m-4 by omega)
  have d := stepExtra11 (show 1 ≤ m-5 by omega)
  simp only [Nat.sub_sub,Nat.reduceAdd] at s t u v a b c d
  omega

theorem waysDec11 {a b n : ℕ} (le : b ≤ a) (same : b%2=a%2) :
    ways a n ≤ ways b n := by
  rw [ways,ways]
  split
  · rw [ite_eq_left (by omega)]
    exact pMono11 (by omega)
  exact Nat.zero_le _

-- The exceptional index 2 uses the available surplus at index 4.
private theorem smallPair11 {n : ℕ} (hn : 34 ≤ n) :
    ways 4 n + ways 16 n ≤ ways 6 n + ways 10 n := by
  by_cases ev : n%2=0
  · have h := extra11 (show 15 ≤ (n-4)/2 by omega)
    rw [show (n-4)/2-6=(n-16)/2 by omega,show (n-4)/2-1=(n-6)/2 by omega,
      show (n-4)/2-3=(n-10)/2 by omega] at h
    unfold ways
    split_ifs <;> omega
  unfold ways
  split_ifs <;> omega

private theorem startSum11 {n : ℕ} (hn : 34 ≤ n) :
    (∑ j ∈ range 8, ways (j^2) n) ≤ ∑ j ∈ range 8, ways (j*(j+1)/2) n := by
  have h := smallPair11 hn
  have u : ways 9 n ≤ ways 3 n := waysDec11 (by decide) (by decide)
  have v : ways 25 n ≤ ways 15 n := waysDec11 (by decide) (by decide)
  have w : ways 36 n ≤ ways 28 n := waysDec11 (by decide) (by decide)
  have z : ways 49 n ≤ ways 21 n := waysDec11 (by decide) (by decide)
  norm_num [sum_range_succ]
  omega

-- For indices 4*k through 4*k+3, match the first two in order and
-- exchange the last two. This preserves parity in every term.
private theorem blockSum11 (k n : ℕ) (hk : 2 ≤ k)
    (prev : (∑ j ∈ range (4*k), ways (j^2) n) ≤ ∑ j ∈ range (4*k), ways (j*(j+1)/2) n) :
    (∑ j ∈ range (4*k+4), ways (j^2) n) ≤ ∑ j ∈ range (4*k+4), ways (j*(j+1)/2) n := by
  have t0 : 4*k*(4*k+1)/2 = 8*k^2+2*k := by
    rw [show 4*k*(4*k+1)=2*(8*k^2+2*k) by ring]; omega
  have t1 : (4*k+1)*(4*k+1+1)/2 = 8*k^2+6*k+1 := by
    rw [show (4*k+1)*(4*k+1+1)=2*(8*k^2+6*k+1) by ring]; omega
  have t2 : (4*k+2)*(4*k+2+1)/2 = 8*k^2+10*k+3 := by
    rw [show (4*k+2)*(4*k+2+1)=2*(8*k^2+10*k+3) by ring]; omega
  have t3 : (4*k+3)*(4*k+3+1)/2 = 8*k^2+14*k+6 := by
    rw [show (4*k+3)*(4*k+3+1)=2*(8*k^2+14*k+6) by ring]; omega
  have a : ways ((4*k)^2) n ≤ ways (8*k^2+2*k) n := by
    rw [show (4*k)^2=16*k^2 by ring]
    exact waysDec11 (by nlinarith) (by omega)
  have b : ways ((4*k+1)^2) n ≤ ways (8*k^2+6*k+1) n := by
    rw [show (4*k+1)^2=16*k^2+8*k+1 by ring]
    exact waysDec11 (by nlinarith) (by omega)
  have c : ways ((4*k+2)^2) n ≤ ways (8*k^2+14*k+6) n := by
    rw [show (4*k+2)^2=16*k^2+16*k+4 by ring]
    exact waysDec11 (by nlinarith) (by omega)
  have d : ways ((4*k+3)^2) n ≤ ways (8*k^2+10*k+3) n := by
    rw [show (4*k+3)^2=16*k^2+24*k+9 by ring]
    exact waysDec11 (by nlinarith) (by omega)
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    sum_range_succ (fun j => ways (j*(j+1)/2) n),
    sum_range_succ (fun j => ways (j*(j+1)/2) n),
    sum_range_succ (fun j => ways (j*(j+1)/2) n),
    sum_range_succ (fun j => ways (j*(j+1)/2) n),t0,t1,t2,t3]
  omega

private theorem limitSum11 (n N : ℕ) (h : n+1 ≤ N)
    (f : ℕ → ℕ) (le : ∀ j, j ≤ f j) :
    (∑ j ∈ range (n+1), ways (f j) n) = ∑ j ∈ range N, ways (f j) n := by
  apply sum_subset (range_mono h)
  intro i _ out
  have := le i
  rw [mem_range] at out
  rw [ways,ite_eq_right (by omega)]

theorem shiftSum11 {n : ℕ} (hn : 34 ≤ n) :
    (∑ j ∈ range (n+1), ways (j^2) n) ≤ ∑ j ∈ range (n+1), ways (j*(j+1)/2) n := by
  have aux (k : ℕ) (hk : 2 ≤ k) :
      (∑ j ∈ range (4*k), ways (j^2) n) ≤ ∑ j ∈ range (4*k), ways (j*(j+1)/2) n := by
    induction k, hk using Nat.le_induction with
    | base => exact startSum11 hn
    | succ i hi ih =>
      rw [Nat.mul_succ]
      exact blockSum11 i n hi ih
  have le : ∀ j : ℕ, j ≤ j*(j+1)/2 := by
    intro j
    have : j ≤ j^2 := Nat.le_pow (by decide)
    have : 2*j ≤ j*(j+1) := by nlinarith
    omega
  have h : n+1 ≤ 4*n := by omega
  rw [limitSum11 n _ h (fun j => j^2) (fun j => Nat.le_pow (by decide)),
    limitSum11 n _ h (fun j => j*(j+1)/2) le]
  exact aux _ (by omega)

-- The all-odd partitions form a proper subset: a lower part 2 is
-- compatible with upper parts n-2, or with n-5 and 3.
theorem strictOdd11 {n : ℕ} (h : 8 ≤ n) :
    (Nat.Partition.distincts n).card < cnt n 1 free once := by
  rw [←Nat.Partition.card_odds_eq_card_distincts]
  let f (p : Nat.Partition n) : SplitPair := (p.parts.sort (· ≥ ·),[])
  have inj : Function.Injective f := by
    intro p q e
    apply Nat.Partition.ext
    have eq : p.parts.sort (· ≥ ·)=q.parts.sort (· ≥ ·) := (Prod.mk.inj e).1
    simpa only [Multiset.sort_eq] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) eq
  have sub : (Nat.Partition.odds n).image f ⊆ familyP n 1 free once := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    have odd : ∀ i ∈ p.parts, ¬Even i := (mem_filter.mp hp).2
    have s : (p.parts.sort (· ≥ ·)).sum=n := by
      rw [←Multiset.sum_coe,Multiset.sort_eq,p.parts_sum]
    refine famMem.mpr ⟨s,⟨?_,by simp [f,colour],Multiset.pairwise_sort _ (· ≥ ·),
      List.Pairwise.nil,by simp [f]⟩,by simp [demand],by simp [demand]⟩
    intro i hi
    have m := (Multiset.mem_sort (· ≥ ·)).mp hi
    exact ⟨p.parts_pos m,Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (odd _ m))⟩
  have witness : ∃ a : Parts, (a,[2]) ∈ familyP n 1 free once := by
    by_cases e : n%2=1
    · refine ⟨[n-2],famMem.mpr ?_⟩
      simp [admissible,shape,colour,Audit.A8081.falling,Audit.A8081.rising,stride,demand]
      omega
    refine ⟨[n-5,3],famMem.mpr ?_⟩
    simp [admissible,shape,colour,Audit.A8081.falling,Audit.A8081.rising,stride,demand]
    omega
  obtain ⟨a,ha⟩ := witness
  rw [←card_image_of_injective _ inj,cnt]
  refine card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨_,ha,?_⟩)
  simp [f]

-- Each term in the product chooses a finite subset of positive parts.
-- Their indices are shifted by one, so the resulting partition is distinct.
theorem prodLower11 (N n : ℕ) :
    ((∏ j ∈ Finset.range N, (1 + Polynomial.X^(j+1) : Polynomial ℕ))).coeff n ≤
      (Nat.Partition.distincts n).card := by
  rw [Finset.prod_one_add,Polynomial.finsetSum_coeff]
  simp only [Finset.prod_pow_eq_pow_sum,Polynomial.coeff_X_pow,Finset.sum_boole,Nat.cast_id]
  let A := (range N).powerset.filter (fun s => n=∑ j ∈ s, (j+1))
  let f (s : A) : Nat.Partition n :=
    ⟨s.val.val.map Nat.succ,by
      intro i m
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp m
      exact Nat.succ_pos _,(mem_filter.mp s.property).2.symm⟩
  have ok (s : A) : f s ∈ Nat.Partition.distincts n :=
    mem_filter.mpr ⟨mem_univ _,s.val.nodup.map Nat.succ_injective⟩
  let g (s : A) : ↥(Nat.Partition.distincts n) := ⟨f s,ok s⟩
  change A.card ≤ _
  apply card_le_card_of_injective (f:=g)
  intro s t e
  have parts : s.val.val.map Nat.succ=t.val.val.map Nat.succ :=
    congrArg Nat.Partition.parts (congrArg Subtype.val e)
  exact Subtype.ext (Finset.val_inj.mp (Multiset.map_injective Nat.succ_injective parts))

open Finset

-- For k = N - 2a, the signed triangular number k(k+1)/2 is unchanged
-- under k ↦ -k-1. We use its nonnegative representative throughout.
def tri11 (N a : ℕ) :=
  if 2*a ≤ N then (N-2*a)*(N-2*a+1)/2 else (2*a-N)*(2*a-N-1)/2

private def foldIndex11 (N a : ℕ) := if 2*a ≤ N then N-2*a else 2*a-N-1
private def triangle11 (k : ℕ) := k*(k+1)/2

private theorem triFold11 (N a : ℕ) : tri11 N a = triangle11 (foldIndex11 N a) := by
  unfold tri11 foldIndex11 triangle11
  split
  · rfl
  rw [show 2*a-N-1+1 = 2*a-N by omega,mul_comm]

private theorem triangleStep11 (k : ℕ) : triangle11 (k+1) = triangle11 k + (k+1) := by
  unfold triangle11
  rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring]
  omega

theorem triFlip11 (N a : ℕ) (ha : a ≤ N) : tri11 (N+1) (a+1) = tri11 N (N-a) := by
  rw [triFold11,triFold11]
  congr 1
  unfold foldIndex11
  split_ifs <;> omega

theorem triRise11 (N a : ℕ) : tri11 (N+1) a + 2*a = tri11 N a + (N+1) := by
  rw [triFold11,triFold11]
  rcases lt_trichotomy (2*a) (N+1) with h|h|h
  · have eq : foldIndex11 (N+1) a = foldIndex11 N a + 1 := by
      unfold foldIndex11; split_ifs <;> omega
    have v : foldIndex11 N a = N-2*a := ite_eq_left (by omega)
    rw [eq,triangleStep11]
    omega
  · rw [h]
    have eq : foldIndex11 (N+1) a = foldIndex11 N a := by
      unfold foldIndex11; split_ifs <;> omega
    rw [eq]
  have eq : foldIndex11 N a = foldIndex11 (N+1) a + 1 := by
    unfold foldIndex11; split_ifs <;> omega
  have v : foldIndex11 (N+1) a = 2*a-(N+1)-1 := ite_eq_right (by omega)
  rw [eq,triangleStep11]
  omega

theorem triSum11 {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∑ a ∈ range (N+1), f (tri11 N a)) = ∑ j ∈ range (N+1), f (j*(j+1)/2) := by
  induction N with
  | zero => simp [tri11]
  | succ N ih =>
    rw [sum_range_succ',sum_range_succ (fun i => f (i*(i+1)/2)),←ih,
      ←sum_range_reflect (fun a => f (tri11 N a)) (N+1)]
    congr 1
    refine sum_congr rfl ?_
    intro a h
    rw [triFlip11 N a (Nat.le_of_lt_succ (mem_range.mp h)),Nat.add_sub_cancel]

private theorem splitRange11 {M : Type*} [AddCommMonoid M] (N : ℕ) (A B C : ℕ → M)
    (lo : A 0 = C 0) (hi : A (N+1) = B N) (mid : ∀ i < N, A (i+1) = B i + C (i+1)) :
    (∑ i ∈ range (N+2), A i) = (∑ i ∈ range (N+1), B i) + ∑ i ∈ range (N+1), C i := by
  have eq : (∑ i ∈ range N, A (i+1)) = ∑ i ∈ range N, (B i + C (i+1)) :=
    sum_congr rfl fun i h => mid i (mem_range.mp h)
  rw [sum_range_succ A,sum_range_succ' A,hi,lo,eq,sum_add_distrib,
    sum_range_succ B,sum_range_succ' C]
  ac_rfl

open Polynomial in
theorem gauss11 (R : ℕ → ℕ → Polynomial ℕ) (base : ∀ a, R a 0 = 1)
    (sym : ∀ a b, R a b = R b a)
    (step : ∀ a b, R (a+1) (b+1) = R a (b+1) + X^(2*(a+1)) * R (a+1) b)
    (N : ℕ) :
    (∏ j ∈ range N, (1 + X^(j+1) : Polynomial ℕ)) =
      ∑ a ∈ range (N+1), X^(tri11 N a) * R a (N-a) := by
  let A := fun n a : ℕ => X^(tri11 n a) * R a (n-a)
  induction N with
  | zero => simp [tri11,base]
  | succ N ih =>
    let B := fun i => A N (N-i)
    let C := fun i => X^(N+1) * A N i
    have left (i : ℕ) (h : i ≤ N) : X^(tri11 (N+1) (i+1)) * R i (N-i) = B i := by
      dsimp only [B,A]
      rw [triFlip11 N i h,show N-(N-i) = i by omega,sym i (N-i)]
    have lo : A (N+1) 0 = C 0 := by
      have e := triRise11 N 0
      rw [mul_zero,add_zero] at e
      dsimp only [A,C]
      rw [e,add_comm,pow_add,Nat.sub_zero,Nat.sub_zero,sym 0 (N+1),sym 0 N,
        base,base,mul_assoc]
    have hi : A (N+1) (N+1) = B N := by
      rw [←left N le_rfl]
      simp only [A,Nat.sub_self,base]
    have mid (i : ℕ) (h : i < N) : A (N+1) (i+1) = B i + C (i+1) := by
      rw [←left i h.le]
      dsimp only [A,C]
      rw [Nat.succ_sub_succ_eq_sub,show N-i = N-(i+1)+1 by omega,step,mul_add,
          ←mul_assoc,←pow_add,triRise11,add_comm (tri11 N (i+1)),pow_add,mul_assoc]
    have rev : (∑ i ∈ range (N+1), B i) = ∑ i ∈ range (N+1), A N i := by
      simpa only [Nat.add_sub_cancel,B] using sum_range_reflect (A N) (N+1)
    rw [prod_range_succ,ih,splitRange11 N (A (N+1)) B C lo hi mid,rev]
    change (∑ i ∈ range (N+1), A N i) * (1 + X^(N+1)) =
      (∑ i ∈ range (N+1), A N i) + ∑ i ∈ range (N+1), X^(N+1) * A N i
    rw [←mul_sum,mul_add,mul_one,mul_comm]

open Polynomial

noncomputable def rect11 (a b : ℕ) : Finset Parts :=
  (boundedLists (a*b) (a*b)).filter fun l =>
    l.length ≤ b ∧ Audit.A8081.falling 0 l ∧ ∀ i ∈ l, 0 < i ∧ i ≤ a

theorem memRect11 {a b : ℕ} {l : Parts} :
    l ∈ rect11 a b ↔ l.length ≤ b ∧ Audit.A8081.falling 0 l ∧ ∀ i ∈ l, 0 < i ∧ i ≤ a := by
  refine ⟨fun m => (mem_filter.mp m).2,fun v => mem_filter.mpr ⟨?_,v⟩⟩
  have z : l.sum ≤ a*b := by
    have y := List.sum_le_length_nsmul l a (fun i hi => (v.2.2 i hi).2)
    rw [smul_eq_mul,mul_comm] at y
    exact y.trans (Nat.mul_le_mul_left _ v.1)
  exact boundedMem11 (fun i h => (v.2.2 i h).1) z z

noncomputable def recPoly11 (a b : ℕ) : Polynomial ℕ :=
  ∑ l ∈ rect11 a b, X^(2*l.sum)

theorem recBase11 (a : ℕ) : recPoly11 a 0 = 1 := by
  have e : rect11 a 0 = {[]} := by
    ext l
    cases l <;> simp [memRect11,Audit.A8081.falling]
  simp [recPoly11,e]

theorem recZero11 (b : ℕ) : recPoly11 0 b = 1 := by
  have e : rect11 0 b = {[]} := by
    ext l
    cases l with
    | nil => simp [memRect11,Audit.A8081.falling]
    | cons i l =>
      rw [memRect11,mem_singleton]
      exact iff_of_false (fun v => by have := v.2.2 i List.mem_cons_self;omega) (by simp)
  simp [recPoly11,e]

theorem recStep11 (a b : ℕ) : recPoly11 (a+1) (b+1) =
    recPoly11 a (b+1) + X^(2*(a+1)) * recPoly11 (a+1) b := by
  let push := List.cons (a+1)
  have E : rect11 (a+1) (b+1) = rect11 a (b+1) ∪ (rect11 (a+1) b).image push := by
    ext l
    rw [memRect11,mem_union,memRect11,mem_image]
    constructor
    · rintro ⟨len,ord,hi⟩
      by_cases h : ∀ i ∈ l, i≤a
      · exact .inl ⟨len,ord,fun i m => ⟨(hi i m).1,h i m⟩⟩
      push Not at h
      obtain ⟨i,mem,lb⟩ := h
      cases l with
      | nil => simp at mem
      | cons j l =>
        have g := downCons.mp ord
        have e : j=a+1 := by
          have := hi j List.mem_cons_self
          rcases List.mem_cons.mp mem with rfl|m
          · omega
          have := g.1 _ m
          omega
        subst j
        exact .inr ⟨l,memRect11.mpr ⟨by simpa using len,g.2,fun i m =>
          hi i (List.mem_cons_of_mem _ m)⟩,rfl⟩
    rintro (⟨len,ord,m⟩|⟨t,g,rfl⟩)
    · exact ⟨len,ord,fun i h => ⟨(m _ h).1,le_trans (m _ h).2 (Nat.le_succ _)⟩⟩
    obtain ⟨l,o,m⟩ := memRect11.mp g
    refine ⟨by simpa [push] using l,downCons.mpr ⟨fun i h => (m i h).2,o⟩,?_⟩
    intro i h
    rcases List.mem_cons.mp h with rfl|k
    · exact ⟨by omega,le_rfl⟩
    exact m _ k
  have dis : Disjoint (rect11 a (b+1)) ((rect11 (a+1) b).image push) := by
    refine disjoint_left.mpr ?_
    intro z f g
    obtain ⟨t,_,rfl⟩ := mem_image.mp g
    exact (Nat.not_succ_le_self a) ((memRect11.mp f).2.2 _ List.mem_cons_self).2
  unfold recPoly11
  rw [E,sum_union dis,sum_image (show Function.Injective push from fun _ _ h => (List.cons.inj h).2).injOn,
    Finset.mul_sum]
  simp only [push,List.sum_cons,mul_add,pow_add]

theorem recSym11 (a b : ℕ) : recPoly11 a b = recPoly11 b a := by
  suffices ∀ k a b : ℕ, a+b≤k → recPoly11 a b = recPoly11 b a from this _ _ _ le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b len
    have flip (i j : ℕ) (h : i+j<k) := ih _ h i j le_rfl
    have aux (x y : ℕ) (h : x+y+1<k) :
        recPoly11 x (y+1) + X^(2*(x+y+1))*recPoly11 x y =
          recPoly11 x y + X^(2*(y+1))*recPoly11 x (y+1) := by
      cases x with
      | zero => simp [recZero11]
      | succ i =>
        have e : recPoly11 (i+1) (y+1) =
            recPoly11 (i+1) y + X^(2*(y+1))*recPoly11 i (y+1) := by
          rw [flip (i+1) (y+1) (by omega),recStep11,flip y (i+1) (by omega),
            flip (y+1) i (by omega)]
        calc
          _ = (recPoly11 (i+1) y + X^(2*(y+1))*recPoly11 i (y+1)) +
              X^(2*(y+1))*X^(2*(i+1))*recPoly11 (i+1) y := by
                rw [←pow_add,show 2*(y+1)+2*(i+1)=2*(i+1+y+1) by omega,e]
          _ = _ := by rw [recStep11 i y];ring
    cases a with
    | zero => rw [recZero11,recBase11]
    | succ a =>
      cases b with
      | zero => rw [recZero11,recBase11]
      | succ b =>
        have p := aux a b (by omega)
        have q := aux b a (by omega)
        rw [flip b (a+1) (by omega),flip b a (by omega),add_comm b a] at q
        rw [recStep11,recStep11 b a,flip b (a+1) (by omega),flip (b+1) a (by omega)]
        apply add_right_cancel (b:=X^(2*(a+b+1))*recPoly11 a b)
        rw [add_right_comm, p, add_right_comm (recPoly11 (a+1) b),q]
        ac_rfl

theorem boxCoeff11 (m n a b : ℕ) (am : n ≤ a) (bm : n ≤ b) :
    ways m n ≤ (X^m * recPoly11 a b).coeff n := by
  rw [←wayListsCard11,recPoly11,Finset.mul_sum,Polynomial.finsetSum_coeff]
  simp only [←pow_add,Polynomial.coeff_X_pow,Finset.sum_boole,Nat.cast_id]
  apply card_le_card
  intro l hl
  obtain ⟨s,o,pos⟩ := wayListsMem11.mp hl
  refine mem_filter.mpr ⟨memRect11.mpr ⟨?_,o,?_⟩,s.symm⟩
  · have := List.length_le_sum_of_one_le l pos
    omega
  intro i hi
  have := List.le_sum_of_mem hi
  exact ⟨pos _ hi,by omega⟩

theorem gaussBound11 (n : ℕ) :
    (∑ j ∈ range (n+1), ways (j*(j+1)/2) n) ≤ (Nat.Partition.distincts n).card := by
  let N := 4*n+4
  apply le_trans _ (prodLower11 N n)
  rw [gauss11 recPoly11 recBase11 recSym11 recStep11,Polynomial.finsetSum_coeff]
  have e := triSum11 N (fun m => ways m n)
  calc
    _ ≤ ∑ j ∈ range (N+1), ways (j*(j+1)/2) n :=
      sum_le_sum_of_subset (range_mono (by unfold N;omega))
    _ = ∑ a ∈ range (N+1), ways (tri11 N a) n := e.symm
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      by_cases h : tri11 N a ≤ n
      · have bounds : n ≤ a ∧ n ≤ N-a := by
          unfold tri11 at h
          split at h
          · have := Nat.mul_le_mul_left (N-2*a) (show 1 ≤ (N-2*a)+1 by omega)
            unfold N at *
            omega
          · have := Nat.mul_le_mul_right (2*a-N-1) (show 1 ≤ 2*a-N by omega)
            unfold N at *
            omega
        exact boxCoeff11 _ _ _ _ bounds.1 bounds.2
      simp [ways,h]

theorem ab11 : ∀ᶠ n : ℕ in atTop, cnt n 1 once free < cnt n 1 free once := by
  filter_upwards [eventually_ge_atTop 34] with n hn
  exact lt_of_le_of_lt (((aUpper11 n).trans (shiftSum11 hn)).trans (gaussBound11 n))
    (strictOdd11 (by omega))

theorem allThree11 : Audit.A8081.claim_11 ∧ Audit.A8081.claim_12 ∧ Audit.A8081.claim_13 :=
  weakBridge11 ac11 ab11

-- [REPAIR] PROOF_COMPLETION L948-972: The two auxiliary comparisons are proved by an injection on normalized partitions and a finite polynomial identity. The explicit cutoff for the short exceptional configurations suffices for eventual strictness.
theorem prove_claim_11 : Audit.A8081.claim_11 := allThree11.1

-- [REPAIR] PROOF_COMPLETION L980-1002: The two auxiliary comparisons are proved by an injection on normalized partitions and a finite polynomial identity. The explicit cutoff for the short exceptional configurations suffices for eventual strictness.
theorem prove_claim_12 : Audit.A8081.claim_12 := allThree11.2.1

-- [REPAIR] PROOF_COMPLETION L1015-1036: The two auxiliary comparisons are proved by an injection on normalized partitions and a finite polynomial identity. The explicit cutoff for the short exceptional configurations suffices for eventual strictness.
theorem prove_claim_13 : Audit.A8081.claim_13 := allThree11.2.2

end Sub.S10441

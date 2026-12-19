import Mathlib
import Audit.A2376

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8249

open Audit.A2376

-- Two finite inventories of weakly increasing lists. The rectangle
-- counts the residue digits, and the cone counts the extra multiples
-- of k after subtracting the minimal staircase.
open Finset
open scoped Classical
abbrev SeqN := List ℕ
def vectors (b : ℕ) : ℕ → Finset SeqN
  | 0 => {[]}
  | m+1 => ((range (b+1)) ×ˢ vectors b m).image fun a => a.1::a.2

theorem vectorsMem {w : SeqN} {b m : ℕ} :
    w∈vectors b m ↔ w.length=m ∧ ∀ x∈w, x ≤ b := by
  induction m generalizing w with
  | zero => cases w <;> simp [vectors]
  | succ m ih =>
    cases w with
    | nil => simp [vectors]
    | cons x w =>
      simp only [vectors,mem_image,mem_product,mem_range,Prod.exists,List.cons.injEq,
        Nat.lt_succ_iff,ih,List.length_cons,Nat.succ.injEq,List.forall_mem_cons]
      aesop

def box (m b d : ℕ) := (vectors b m).filter (fun w => w.Pairwise (·≤·) ∧ w.sum=d)
def cone (k m d : ℕ) := (vectors d m).filter (fun w => w.Pairwise (·≤·) ∧ k*w.sum=d)

theorem boxMem {m b d} {w : SeqN} :
    w∈box m b d ↔ w.length=m ∧ (∀ x∈w, x≤b) ∧ w.Pairwise (·≤·) ∧ w.sum=d := by
  simp only [box,mem_filter,vectorsMem,and_assoc]

theorem coneMem {k m d : ℕ} (pk : 0<k) {w : SeqN} :
    w∈cone k m d ↔ w.length=m ∧ w.Pairwise (·≤·) ∧ k*w.sum=d := by
  rw [cone,mem_filter,vectorsMem]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨len,sort,rfl⟩
    exact ⟨⟨len,fun x h => (List.le_sum_of_mem h).trans
      (Nat.le_mul_of_pos_left _ pk)⟩,sort,rfl⟩

def liftBy (b : ℕ) (w : SeqN) := w.map (·+b)
def dropBy (b : ℕ) (w : SeqN) := w.map (·-b)

theorem liftSum (b : ℕ) (w : SeqN) : (liftBy b w).sum=w.sum+b*w.length := by
  induction w with
  | nil => simp [liftBy]
  | cons x w ih =>
    rw [show liftBy b (x::w)=(x+b)::liftBy b w from rfl,List.sum_cons,ih,
      List.sum_cons,List.length_cons]
    ring

theorem lifted (b : ℕ) (w : SeqN) :
    (liftBy b w).Pairwise (·≤·) ↔ w.Pairwise (·≤·) := by simp [liftBy,List.pairwise_map]
theorem cancelL (b : ℕ) (w : SeqN) : dropBy b (liftBy b w)=w := by
  simp [liftBy,dropBy,List.map_map,Function.comp_def]

theorem cancelD {b : ℕ} {w : SeqN} (h : ∀ x∈w, b≤x) : liftBy b (dropBy b w)=w := by
  simp only [liftBy,dropBy,List.map_map,Function.comp_def]
  exact List.map_congr_left (fun x hx => Nat.sub_add_cancel (h x hx)) |>.trans (List.map_id w)

theorem withoutHead {b : ℕ} {w : SeqN} (h : (b::w).Pairwise (·≤·)) :
    (dropBy b w).Pairwise (·≤·) :=
  List.pairwise_map.mpr ((List.pairwise_cons.mp h).2.imp fun x => Nat.sub_le_sub_right x b)

-- Removing a leading zero, or decreasing every entry of a positive
-- list, gives the two terms of the Gaussian recurrence.
theorem leadingZero (m b d : ℕ) :
    ((box (m+1) b d).filter (fun w => 0∈w)).card=(box m b d).card := by
  have peel (w : SeqN) (h : w∈box (m+1) b d) (zero : 0∈w) :
      w.tail∈box m b d ∧ 0::w.tail=w := by
    obtain ⟨len,bound,sort,cost⟩ := boxMem.mp h
    cases w with
    | nil => simp at len
    | cons x w =>
      have eq : x=0 := by
        rcases List.mem_cons.mp zero with z|z
        · exact z.symm
        · exact Nat.eq_zero_of_le_zero ((List.pairwise_cons.mp sort).1 _ z)
      subst x
      exact ⟨boxMem.mpr ⟨by simpa using len,fun _ l => bound _ (List.mem_cons_of_mem _ l),
        (List.pairwise_cons.mp sort).2,by simpa using cost⟩,rfl⟩
  refine card_bij' (fun w _ => w.tail) (fun u _ => 0::u) ?_ ?_ ?_ ?_
  · intro w h
    exact (peel w (mem_filter.mp h).1 (mem_filter.mp h).2).1
  · intro u h
    obtain ⟨len,bound,sort,cost⟩ := boxMem.mp h
    exact mem_filter.mpr ⟨boxMem.mpr (by simp [len,sort,cost];exact bound),by simp⟩
  · intro w h
    exact (peel w (mem_filter.mp h).1 (mem_filter.mp h).2).2
  · exact fun _ _ => rfl

theorem positiveBox (m b d : ℕ) :
    ((box (m+1) (b+1) d).filter (fun w => 0∉w)).card =
      if d < m+1 then 0 else (box (m+1) b (d-(m+1))).card := by
  have remove (w : SeqN) (h : w∈box (m+1) (b+1) d) (miss : 0∉w) :
      m+1≤d ∧ dropBy 1 w∈box (m+1) b (d-(m+1)) ∧ liftBy 1 (dropBy 1 w)=w := by
    obtain ⟨len,bound,sort,cost⟩ := boxMem.mp h
    have pos (x) (hx : x∈w) : 1≤x := Nat.pos_of_ne_zero (fun e => miss (e ▸ hx))
    have cancel := cancelD pos
    have total := liftSum 1 (dropBy 1 w)
    rw [cancel,cost,show (dropBy 1 w).length=m+1 by simp [dropBy,len],one_mul] at total
    refine ⟨by omega,boxMem.mpr ⟨by simp [dropBy,len],?_,?_,by omega⟩,cancel⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      have := bound x hx
      omega
    · exact (lifted 1 _).mp (by rw [cancel];exact sort)
  split
  · rename_i short
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w h
    exact short.not_ge (remove w (mem_filter.mp h).1 (mem_filter.mp h).2).1
  · rename_i enough
    refine card_bij' (fun w _ => dropBy 1 w) (fun u _ => liftBy 1 u) ?_ ?_ ?_ ?_
    · intro w h
      exact (remove w (mem_filter.mp h).1 (mem_filter.mp h).2).2.1
    · intro u h
      obtain ⟨len,bound,sort,cost⟩ := boxMem.mp h
      refine mem_filter.mpr ⟨boxMem.mpr ⟨by simp [liftBy,len],?_,(lifted _ _).mpr sort,?_⟩,?_⟩
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        exact Nat.succ_le_succ (bound x hx)
      · rw [liftSum,cost,len,one_mul];omega
      · simp [liftBy]
    · intro w h
      exact (remove w (mem_filter.mp h).1 (mem_filter.mp h).2).2.2
    · exact fun _ _ => cancelL _ _

theorem shorter (m : ℕ) (d : ℕ) : gaussianCoeff m (m+1) d = 0 := by
  cases m with
  | zero => simp [gaussianCoeff]
  | succ m => rw [gaussianCoeff,ite_eq_left (by omega)]

theorem diagonal (m d : ℕ) : gaussianCoeff m m d = if d=0 then 1 else 0 := by
  induction m with
  | zero => simp [gaussianCoeff]
  | succ m ih =>
    rw [gaussianCoeff,ite_eq_right (by omega),shorter]
    simp [ih]

theorem emptyBox (b d : ℕ) : (box 0 b d).card=if d=0 then 1 else 0 := by
  unfold box
  by_cases h : d=0
  · rw [vectors,filter_eq_self.mpr (by simp [h])]
    simp [h]
  · simp [vectors,h,Ne.symm h]

theorem noWidth (m d : ℕ) : (box m 0 d).card=if d=0 then 1 else 0 := by
  induction m with
  | zero => exact emptyBox _ _
  | succ m ih =>
    have eq : (box (m+1) 0 d).filter (fun w => 0∈w)=box (m+1) 0 d := by
      apply filter_eq_self.mpr
      intro w h
      obtain ⟨len,bound,_⟩ := boxMem.mp h
      cases w with
      | nil => simp at len
      | cons x w =>
        have := bound x (by simp)
        exact List.mem_cons.mpr (Or.inl (by omega))
    rw [←eq,leadingZero,ih]

theorem boxCount (m b d : ℕ) : (box m b d).card=gaussianCoeff (m+b) b d := by
  induction m generalizing b d with
  | zero => rw [emptyBox,zero_add,diagonal]
  | succ m outer =>
    induction b generalizing d with
    | zero =>
      rw [noWidth,Nat.add_zero,gaussianCoeff]
      simp
    | succ b inner =>
      have split := card_filter_add_card_filter_not (s:=box (m+1) (b+1) d) (fun w => 0∈w)
      rw [←split,leadingZero,positiveBox,outer,inner,Nat.add_succ (m+1),gaussianCoeff,
        ite_eq_right (show ¬b>m+1+b by omega),Nat.add_sub_cancel_right,show m+(b+1)=m+1+b by omega]

theorem rangeSum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum=∑ j∈range n, f j := by
  simpa only [List.toFinset_range] using (List.sum_toFinset f (List.nodup_range (n:=n))).symm

-- For an increasing list, its minimum i determines a rectangle
-- of m+1 equal contributions. Remove it and the leading zero.
theorem coneCount {k : ℕ} (pk : 0<k) (m d : ℕ) :
    (cone k m d).card=denom k m d := by
  induction m generalizing d with
  | zero =>
    have eq : cone k 0 d=if d=0 then {[]} else ∅ := by
      ext w
      rw [coneMem pk]
      cases w <;> split <;> simp_all
      omega
    rw [denom,eq]
    split <;> simp_all
  | succ m ih =>
    let I := range (d/(k*(m+1))+1)
    let V := fun i => cone k m (d-i*k*(m+1))
    have pos : 0 < k*(m+1) := by positivity
    have mem (i : ℕ) : i∈I ↔ i*k*(m+1) ≤ d := by
      rw [mul_assoc]
      exact mem_range.trans (Nat.lt_succ_iff.trans (Nat.le_div_iff_mul_le pos))
    have rows (i : ℕ) (u : SeqN) (len : u.length=m) :
        k*(i::liftBy i u).sum=i*k*(m+1)+k*u.sum := by
      rw [List.sum_cons,liftSum,len];ring
    have cards : (I.sigma V).card=(cone k (m+1) d).card := by
      refine card_bij (fun a _ => a.1::liftBy a.1 a.2) ?_ ?_ ?_
      · rintro ⟨i,u⟩ h
        obtain ⟨hi,hu⟩ := mem_sigma.mp h
        obtain ⟨len,sort,weight⟩ := (coneMem pk).mp hu
        refine (coneMem pk).mpr ⟨by simp [liftBy,len],List.pairwise_cons.mpr ⟨?_,(lifted i u).mpr sort⟩,?_⟩
        · intro z hz
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
          omega
        · change k*(i::liftBy i u).sum=d
          rw [rows _ _ len]
          exact weight ▸ Nat.add_sub_of_le ((mem i).mp hi)
      · rintro ⟨i,u⟩ _ ⟨j,v⟩ _ same
        obtain ⟨eq,h⟩ := List.cons.inj same
        change i=j at eq
        subst j
        have e : u=v := by
          have z := congrArg (dropBy i) (show liftBy i u=liftBy i v from h)
          rwa [cancelL,cancelL] at z
        rw [e]
      · intro w hw
        obtain ⟨len,sort,weight⟩ := (coneMem pk).mp hw
        cases w with
        | nil => simp at len
        | cons i w =>
          have ht := (List.pairwise_cons.mp sort).1
          have l : (dropBy i w).length=m := by simpa [dropBy] using len
          have bound := rows i _ l
          rw [cancelD ht,weight] at bound
          refine ⟨⟨i,dropBy i w⟩,mem_sigma.mpr ⟨(mem i).mpr (by omega),
            (coneMem pk).mpr ⟨l,withoutHead sort,?_⟩⟩,?_⟩
          · change k*(dropBy i w).sum=d-i*k*(m+1)
            omega
          · exact congrArg (i::·) (cancelD ht)
    rw [←cards,card_sigma,denom,rangeSum]
    exact sum_congr rfl (fun i _ => ih _)

def origin (m cap n : ℕ) (w : SeqN) :=
  w.length=m ∧ w.sum=n ∧ w.Pairwise (·>·) ∧ ∀ x∈w, 0<x ∧ x ≤ cap

theorem partMem {m cap n : ℕ} {w : SeqN} :
    w∈partitions m cap n ↔ origin m cap n w := by
  induction m generalizing w cap n with
  | zero =>
    rw [partitions]
    cases w <;> split <;> simp_all [origin]
    omega
  | succ m ih =>
    rw [partitions,List.mem_flatten]
    constructor
    · rintro ⟨l,hl,hw⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      obtain ⟨len,s,sort,lim⟩ := ih.mp hu
      obtain ⟨jc,jn⟩ := lt_min_iff.mp (List.mem_range.mp hj)
      refine ⟨by simp [len],by rw [List.sum_cons];omega,List.pairwise_cons.mpr
        ⟨fun a ha => Nat.lt_succ_of_le (lim a ha).2,sort⟩,?_⟩
      rw [List.forall_mem_cons]
      exact ⟨⟨by omega,by omega⟩,fun x hx => by have := lim x hx;omega⟩
    · rintro ⟨len,s,sort,lim⟩
      cases w with
      | nil => simp at len
      | cons x w =>
        obtain ⟨pos,capx⟩ := lim x (by simp)
        cases x with
        | zero => omega
        | succ j =>
          rw [List.sum_cons] at s
          obtain ⟨hi,ht⟩ := List.pairwise_cons.mp sort
          have hw : w∈partitions m j (n-(j+1)) := ih.mpr
            ⟨by simpa using len,by omega,ht,
              fun y hy => ⟨(lim y (by simp [hy])).1,Nat.le_of_lt_succ (hi y hy)⟩⟩
          exact ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr (by rw [lt_min_iff];omega),rfl⟩,
            List.mem_map.mpr ⟨w,hw,rfl⟩⟩

theorem noRepeats (m cap n : ℕ) : (partitions m cap n).Nodup := by
  induction m generalizing cap n with
  | zero => rw [partitions];split <;> simp
  | succ m ih =>
    rw [partitions,List.nodup_flatten]
    constructor
    · intro l hl
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
      exact List.Nodup.map (by intro a b h;exact (List.cons.inj h).2) (ih _ _)
    · rw [List.pairwise_map]
      apply List.nodup_range.imp
      intro i j ne w hi hj
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,_,e⟩ := List.mem_map.mp hj
      exact ne (Nat.succ.inj (List.cons.inj e).1.symm)

def digit (k x : ℕ) := (x-1)%k
def follows (k x y : ℕ) := y+k ≤ x ∧ digit k y ≤ digit k x
def valid (k r : ℕ) (w : SeqN) :=
  (∀ x∈w, 0<x ∧ digit k x < r) ∧ w.IsChain (follows k)

theorem adjacent (k : ℕ) (w : SeqN) :
    (w.zip w.tail).all (fun (x,y) => x ≥ y+k && digit k x+1 ≥ digit k y+1) = true ↔
      w.IsChain (follows k) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    cases w with
    | nil => simp
    | cons y w =>
      rw [List.isChain_cons_cons,←ih]
      simp [follows]

def actual (k r m n : ℕ) := ((partitions m n n).filter (allowed k r)).toFinset
theorem actualMem {k r m n : ℕ} (pk : 0<k) {w : SeqN} :
    w∈actual k r m n ↔ w.length=m ∧ w.sum=n ∧ valid k r w := by
  rw [actual,List.mem_toFinset,List.mem_filter,partMem]
  change (origin m n n w ∧ ((w.all (fun x => digit k x+1 ≤ r)) &&
    (w.zip w.tail).all (fun (x,y) => x ≥ y+k && digit k x+1 ≥ digit k y+1)) = true) ↔ _
  rw [Bool.and_eq_true,adjacent]
  simp only [List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨len,cost,_,pos⟩,digits,rel⟩
    exact ⟨len,cost,fun x h => ⟨(pos x h).1,digits x h⟩,rel⟩
  · rintro ⟨len,cost,small,chain⟩
    have tr : Trans (follows k) (follows k) (follows k) := by
      constructor
      rintro x y z ⟨a,b⟩ ⟨c,d⟩
      exact ⟨by omega,d.trans b⟩
    refine ⟨⟨len,cost,chain.pairwise.imp (fun h => by unfold follows at h;omega),
      fun x hx => ⟨(small x hx).1,(List.le_sum_of_mem hx).trans_eq cost⟩⟩,
      fun x hx => (small x hx).2,chain⟩

-- The i-th part from the bottom has the form 1+x+k*(y+i).
-- Equal lengths are required and 0 ≤ x < r ≤ k.
def unitPart (k i x y : ℕ) := x+k*(y+i)+1
def pack (k : ℕ) : SeqN → SeqN → SeqN
  | x::u,y::v => unitPart k u.length x y :: pack k u v
  | _,_ => []

def baseSize (k m : ℕ) := k*(m*(m-1)/2)+m

theorem baseStep (k m : ℕ) : baseSize k (m+1) = baseSize k m+k*m+1 := by
  unfold baseSize
  rw [←Nat.choose_two_right,←Nat.choose_two_right,Nat.choose_succ_succ,Nat.choose_one_right]
  ring

variable {k r : ℕ} {u v w : SeqN}

theorem unitDigit {x : ℕ} (hx : x < k) (i y : ℕ) : digit k (unitPart k i x y) = x := by
  rw [digit,unitPart,Nat.add_sub_cancel,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

theorem unitQuot {x : ℕ} (hx : x < k) (i y : ℕ) :
    (unitPart k i x y-1)/k=y+i := by
  rw [unitPart,Nat.add_sub_cancel,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hx,zero_add]

theorem packSize (k : ℕ) (len : u.length=v.length) :
    (pack k u v).length=u.length ∧
      (pack k u v).sum=baseSize k u.length+u.sum+k*v.sum := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp_all [pack,baseSize]
  | cons x u ih =>
    cases v with
    | nil => simp at len
    | cons y v =>
      obtain ⟨size,sum⟩ := ih (v:=v) (by simpa using len)
      simp only [pack,List.length_cons,List.sum_cons,baseStep,size,sum,unitPart]
      exact ⟨trivial,by ring⟩

structure Input (r : ℕ) (u v : SeqN) : Prop where
  len : u.length=v.length
  digits : ∀ x∈u, x < r
  left : u.IsChain (·≥·)
  right : v.IsChain (·≥·)

theorem inputTail {x y : ℕ} (h : Input r (x::u) (y::v)) : Input r u v :=
  ⟨by simpa using h.len,fun _ hx => h.digits _ (List.mem_cons_of_mem _ hx),
    h.left.tail,h.right.tail⟩

theorem packed (hr : r ≤ k) (data : Input r u v) : valid k r (pack k u v) := by
  induction u generalizing v with
  | nil => simp [pack,valid]
  | cons x u ih =>
    cases v with
    | nil => have := data.len;simp at this
    | cons y v =>
      have tail := inputTail data
      obtain ⟨small,chain⟩ := ih tail
      have hx := data.digits x (by simp)
      have dx := unitDigit (hx.trans_le hr) u.length y
      rw [pack]
      refine ⟨List.forall_mem_cons.mpr ⟨⟨by unfold unitPart;omega,dx.trans_lt hx⟩,small⟩,?_⟩
      cases u with
      | nil => simp [pack]
      | cons a u =>
        cases v with
        | nil => have := tail.len;simp at this
        | cons b v =>
          have le := (List.isChain_cons_cons.mp data.left).1
          have lo := (List.isChain_cons_cons.mp data.right).1
          have da := unitDigit ((tail.digits a (by simp)).trans_le hr) u.length b
          rw [pack,List.isChain_cons_cons]
          refine ⟨⟨?_,by rw [da,dx];exact le⟩,chain⟩
          unfold unitPart
          rw [List.length_cons,←add_assoc y,Nat.mul_succ]
          have := Nat.mul_le_mul_left k (Nat.add_le_add_right (show b≤y from lo) u.length)
          omega

def quotients (k : ℕ) : SeqN → SeqN
  | [] => []
  | x::w => ((x-1)/k-w.length)::quotients k w

theorem recover (hr : r ≤ k) (data : Input r u v) :
    (pack k u v).map (digit k)=u ∧ quotients k (pack k u v)=v := by
  induction u generalizing v with
  | nil => have := data.len;cases v <;> simp_all [pack,quotients]
  | cons x u ih =>
    cases v with
    | nil => have := data.len;simp at this
    | cons y v =>
      have tail := inputTail data
      obtain ⟨first,second⟩ := ih tail
      have hx := (data.digits x (by simp)).trans_le hr
      rw [pack,List.map_cons,unitDigit hx,first,quotients,unitQuot hx,(packSize k tail.len).1,
        Nat.add_sub_cancel,second]
      exact ⟨rfl,rfl⟩

theorem introduce (pk : 0 < k) (hr : r ≤ k) (ok : valid k r w) :
    ∃ u v, Input r u v ∧ w=pack k u v := by
  induction w with
  | nil => exact ⟨[],[],⟨rfl,by simp,by simp,by simp⟩,rfl⟩
  | cons a w ih =>
    obtain ⟨ha,small⟩ := ok.1 a (by simp)
    obtain ⟨u,v,data,eq⟩ := ih
      ⟨fun _ hx => ok.1 _ (List.mem_cons_of_mem _ hx),ok.2.tail⟩
    let x := digit k a
    let y := (a-1)/k-u.length
    have bounds : u.length ≤ (a-1)/k ∧ (x::u).IsChain (·≥·) ∧ (y::v).IsChain (·≥·) := by
      cases u with
      | nil =>
        cases v with
        | nil => simp
        | cons => have := data.len;simp at this
      | cons i u =>
        cases v with
        | nil => have := data.len;simp at this
        | cons j v =>
          rw [pack] at eq
          have adj := ok.2
          rw [eq,List.isChain_cons_cons] at adj
          obtain ⟨gap,ord⟩ := adj.1
          have di := (data.digits i (by simp)).trans_le hr
          rw [unitDigit di] at ord
          have pos : 0 < unitPart k u.length i j := Nat.succ_pos _
          have high : (unitPart k u.length i j-1)+k ≤ a-1 := by omega
          have lo := Nat.div_le_div_right (c:=k) high
          rw [Nat.add_div_right _ pk,unitQuot di] at lo
          rw [List.isChain_cons_cons,List.isChain_cons_cons,List.length_cons]
          refine ⟨by omega,⟨ord,data.left⟩,⟨?_,data.right⟩⟩
          unfold y
          rw [List.length_cons]
          omega
    refine ⟨x::u,y::v,⟨by simp [data.len],List.forall_mem_cons.mpr ⟨small,data.digits⟩,
      bounds.2.1,bounds.2.2⟩,?_⟩
    rw [pack,eq]
    congr 1
    unfold unitPart y x digit
    rw [Nat.sub_add_cancel bounds.1,Nat.mod_add_div,Nat.sub_add_cancel ha]

-- Split the excess degree d as j + (d-j). The first summand is
-- assigned to the residue list, the second to the quotient list.
abbrev Index := Σ _ : ℕ, SeqN × SeqN
def options (k r m d : ℕ) : Finset Index :=
  (range (d+1)).sigma fun j => box m (r-1) j ×ˢ cone k m (d-j)
def build (k : ℕ) (a : Index) := pack k a.2.1.reverse a.2.2.reverse
def readBack (k : ℕ) (w : SeqN) : Index :=
  ⟨(w.map (digit k)).sum,(w.map (digit k)).reverse,(quotients k w).reverse⟩

theorem optionData {m d : ℕ} (pk : 0 < k) (pr : 0 < r) (a : Index)
    (ha : a∈options k r m d) :
    Input r a.2.1.reverse a.2.2.reverse ∧ a.2.1.length=m ∧
      a.2.1.sum=a.1 ∧ a.2.1.sum+k*a.2.2.sum=d := by
  obtain ⟨j,h⟩ := mem_sigma.mp ha
  obtain ⟨b,c⟩ := mem_product.mp h
  obtain ⟨len,bd,sort,mass⟩ := boxMem.mp b
  obtain ⟨len',sort',paid⟩ := (coneMem pk).mp c
  have le := mem_range.mp j
  refine ⟨⟨by simp [len,len'],?_,?_,?_⟩,len,mass,by omega⟩
  · intro x hx
    have := bd x (List.mem_reverse.mp hx)
    omega
  · exact (List.pairwise_reverse.mpr sort).isChain
  · exact (List.pairwise_reverse.mpr sort').isChain

theorem makeIndex {m d : ℕ} (pk : 0 < k) (data : Input r u v) (len : u.length=m)
    (cost : u.sum+k*v.sum=d) :
    (⟨u.sum,u.reverse,v.reverse⟩ : Index)∈options k r m d := by
  let I : Index := ⟨u.sum,u.reverse,v.reverse⟩
  refine mem_sigma.mpr ⟨mem_range.mpr (show u.sum < d+1 by omega),mem_product.mpr
    ⟨boxMem.mpr ⟨by simp [len],?_,?_,List.sum_reverse _⟩,(coneMem pk).mpr ⟨?_,?_,?_⟩⟩⟩
  · intro x hx
    have := data.digits x (List.mem_reverse.mp hx)
    omega
  · exact List.pairwise_reverse.mpr data.left.pairwise
  · change v.reverse.length=m
    rw [List.length_reverse,←data.len,len]
  · exact List.pairwise_reverse.mpr data.right.pairwise
  · change k*v.reverse.sum=d-u.sum
    rw [List.sum_reverse];omega

theorem cardsMatch (m d : ℕ) (pr : 0 < r) (hr : r ≤ k) :
    (options k r m d).card=(actual k r m (baseSize k m+d)).card := by
  have pk := pr.trans_le hr
  refine card_bij (fun a _ => build k a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨data,len,_,cost⟩ := optionData pk pr _ ha
    obtain ⟨len',sum⟩ := packSize k data.len
    apply (actualMem pk).mpr
    unfold build
    rw [len',sum,List.length_reverse,List.sum_reverse,List.sum_reverse,len,add_assoc,cost]
    exact ⟨rfl,rfl,packed hr data⟩
  · have inv (a : Index) (ha : a∈options k r m d) : readBack k (build k a)=a := by
      obtain ⟨data,_,mass,_⟩ := optionData pk pr _ ha
      obtain ⟨x,y⟩ := recover hr data
      unfold readBack build
      rw [x,y,List.sum_reverse,mass,List.reverse_reverse,List.reverse_reverse]
    intro a ha b hb e
    exact (inv a ha).symm.trans ((congrArg (readBack k) e).trans (inv b hb))
  · intro w hw
    obtain ⟨len,cost,ok⟩ := (actualMem pk).mp hw
    obtain ⟨u,v,data,rfl⟩ := introduce pk hr ok
    obtain ⟨sz,h⟩ := packSize k data.len
    rw [sz] at len
    rw [h,len,add_assoc] at cost
    refine ⟨_,makeIndex pk data len (Nat.add_left_cancel cost),?_⟩
    simp [build]

theorem prove_claim_1 : Audit.A2376.claim_1 := by
  intro k r m n pr hr
  have pk : 0 < k := pr.trans hr
  have count : ((partitions m n n).filter (allowed k r)).length=(actual k r m n).card :=
    (List.toFinset_card_of_nodup ((noRepeats m n n).filter _)).symm
  unfold coefficientIdentity
  dsimp only
  rw [count]
  split
  · rename_i lt
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨len,cost,ok⟩ := (actualMem pk).mp hw
    obtain ⟨u,v,data,rfl⟩ := introduce pk hr ok
    obtain ⟨sz,h⟩ := packSize k data.len
    rw [sz] at len
    rw [h,len] at cost
    change n < baseSize k m at lt
    omega
  · rename_i high
    let d := n-baseSize k m
    have eq : baseSize k m+d=n := Nat.add_sub_of_le (le_of_not_gt high)
    have card := cardsMatch (k:=k) m d pr hr
    rw [eq] at card
    rw [←card,options,card_sigma,rangeSum]
    apply sum_congr rfl
    intro j _
    rw [card_product,boxCount,coneCount pk,show m+(r-1)=m+r-1 by omega]
    rfl

end Sub.S8249

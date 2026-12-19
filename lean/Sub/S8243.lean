import Mathlib
import Audit.A2354

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8243

open Audit.A2354

open Finset
open scoped Classical

abbrev Over := List (ℕ × Bool)
def rows (m n c : ℕ) : List Over :=
  let tails := overpartitionLists m (n-c*(m+1))
  if c=0 then tails else
    (tails.map fun w => List.replicate c (m+1,false) ++ w) ++
    (tails.map fun w => (m+1,true)::(List.replicate (c-1) (m+1,false) ++ w))

theorem enumerate (m n : ℕ) :
    overpartitionLists (m+1) n = (List.range (n/(m+1)+1)).flatMap (rows m n) := by
  rw [overpartitionLists];rfl

theorem boundParts {m n : ℕ} {w : Over} (hw : w∈overpartitionLists m n) :
    ∀ a∈w, a.1 ≤ m := by
  induction m generalizing n w with
  | zero =>
    rw [overpartitionLists] at hw
    split at hw <;> simp_all
  | succ m ih =>
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp ((enumerate m n) ▸ hw)
    unfold rows at hc
    dsimp only at hc
    split at hc
    · exact fun a ha => (ih hc a ha).trans (Nat.le_succ _)
    rw [List.mem_append] at hc
    rcases hc with a|a <;> obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a <;> intro z hz
    · rcases List.mem_append.mp hz with l|l
      · have e := (List.mem_replicate.mp l).2;subst z;simp
      · exact (ih hu z l).trans (Nat.le_succ _)
    · rcases List.mem_cons.mp hz with rfl|l
      · simp
      rcases List.mem_append.mp l with b|b
      · have e := (List.mem_replicate.mp b).2;subst z;simp
      · exact (ih hu z b).trans (Nat.le_succ _)

def mult (w : Over) (x : ℕ) := (w.filter fun a => a.1==x).length
def full (R : List ℕ) (r m : ℕ) (w : Over) :=
  ∀ x∈R, x ≤ m → r ≤ mult w x
def need (R : List ℕ) (r M : ℕ) := if M∈R then r else 0
noncomputable def count (R : List ℕ) (r m n : ℕ) :=
  ((overpartitionLists m n).filter (fun w => decide (full R r m w))).length

theorem multBlock (M c x : ℕ) (w : Over) :
    mult (List.replicate c (M,false) ++ w) x = (if M=x then c else 0)+mult w x := by
  by_cases eq : M=x <;> simp [mult,eq]

theorem multMarked (M c x : ℕ) (w : Over) :
    mult ((M,true)::(List.replicate c (M,false) ++ w)) x = (if M=x then c+1 else 0)+mult w x := by
  by_cases eq : M=x <;> simp [mult,eq]
  omega

theorem atTopZero {m n : ℕ} {w : Over} (hw : w∈overpartitionLists m n) :
    mult w (m+1) = 0 := by
  unfold mult
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro a ha
    have := boundParts hw a ha
    simp
    omega

theorem blockOK {m n : ℕ} {w z : Over} (hw : w∈overpartitionLists m n)
    (R : List ℕ) (r c : ℕ)
    (h : ∀ x, mult z x = (if m+1=x then c else 0)+mult w x) :
    full R r (m+1) z ↔ need R r (m+1) ≤ c ∧ full R r m w := by
  constructor
  · intro ok
    constructor
    · unfold need
      split
      · rename_i mem
        have := ok _ mem le_rfl
        simpa only [h,ite_true,atTopZero hw,add_zero] using this
      · omega
    · intro x hx le
      have := ok _ hx (by omega)
      simpa only [h,ite_eq_right (show m+1≠x by omega),zero_add] using this
  · rintro ⟨lo,ok⟩ x hx le
    rw [h]
    split
    · rename_i eq
      subst x
      simp [need,hx] at lo
      omega
    · simpa using ok x hx (by omega)

theorem blockCount (R : List ℕ) (r m n c : ℕ) (f : Over → Over)
    (h : ∀ w x, mult (f w) x=(if m+1=x then c else 0)+mult w x) :
    (((overpartitionLists m n).map f).filter (fun w => decide (full R r (m+1) w))).length =
      if need R r (m+1) ≤ c then count R r m n else 0 := by
  rw [List.filter_map,List.length_map]
  split
  · rename_i le
    refine congrArg List.length (List.filter_congr (fun w hw => ?_))
    simp only [Function.comp_apply,blockOK hw R r c (h w),le,true_and]
  · rename_i gt
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro w hw
      simp only [Function.comp_apply,decide_eq_true_eq,blockOK hw R r c (h w),gt,false_and,not_false_eq_true]

def factor (R : List ℕ) (M c : ℕ) := if c=0 ∨ M∈R then 1 else 2
def ways (c : ℕ) := if c=0 then 1 else 2

theorem rowCount (R : List ℕ) (r m n c : ℕ) :
    ((rows m n c).filter (fun w => decide (full R r (m+1) w))).length =
      if need R r (m+1) ≤ c then ways c * count R r m (n-c*(m+1)) else 0 := by
  cases c with
  | zero =>
    have h := blockCount R r m n 0 id (by intros;simp)
    simpa only [rows,List.map_id,ways,zero_mul,Nat.sub_zero,ite_true,one_mul] using h
  | succ c =>
    simp only [rows,Nat.succ_ne_zero,ite_false,List.filter_append,List.length_append,Nat.add_sub_cancel]
    rw [blockCount R r _ _ _ _ (fun w x => multBlock (m+1) (c+1) x w),
      blockCount R r _ _ _ _ (fun w x => multMarked (m+1) c x w)]
    split <;> simp [ways,two_mul]

theorem sumRange (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum=∑ j∈range m, f j := by
  simpa only [List.toFinset_range] using (List.sum_toFinset f (List.nodup_range (n:=m))).symm

theorem countStep (R : List ℕ) (r m n : ℕ) :
    count R r (m+1) n = ∑ c∈range (n/(m+1)+1),
      if need R r (m+1) ≤ c then ways c * count R r m (n-c*(m+1)) else 0 := by
  unfold count
  rw [enumerate,List.filter_flatMap,List.length_flatMap,sumRange]
  exact sum_congr rfl fun c _ => rowCount R r m n c

theorem removedStep (R : List ℕ) (m n : ℕ) :
    countedWithRemovedMarks R (m+1) n = ∑ c∈range (n/(m+1)+1),
      factor R (m+1) c * countedWithRemovedMarks R m (n-c*(m+1)) := by
  rw [countedWithRemovedMarks,sumRange]
  rfl

-- Reindex an entire multiplicity sum by removing b mandatory copies
-- of the current size M, with T units reserved for all smaller sizes.
theorem admissible {c M n : ℕ} (p : 0<M) : c∈range (n/M+1) ↔ c*M≤n :=
  mem_range.trans (Nat.lt_succ_iff.trans (Nat.le_div_iff_mul_le p))

theorem shiftSum (M n T b : ℕ) (p : 0<M) (f : ℕ → ℕ) :
    (∑ c∈range (n/M+1),
      if b≤c then ways c * (if n-c*M < T then 0 else f (n-c*M-T)) else 0) =
    if n < T+b*M then 0 else
      ∑ d∈range ((n-(T+b*M))/M+1), ways (d+b)*f (n-(T+b*M)-d*M) := by
  split
  · rename_i short
    refine sum_eq_zero fun c hc => ?_
    have ok := (admissible p).mp hc
    by_cases le : b≤c
    · have low := Nat.mul_le_mul_right M le
      simp [le,show n-c*M < T by omega]
    · simp [le]
  · rename_i enough
    let D := range ((n-(T+b*M))/M+1)
    let I := D.image (fun d => d+b)
    have sub : I ⊆ range (n/M+1) := by
      intro c hc
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
      have ok := (admissible p).mp hd
      rw [admissible p,Nat.add_mul]
      omega
    rw [←sum_subset sub]
    · unfold I
      rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
      apply sum_congr rfl
      intro d hd
      have ok := (admissible p).mp hd
      rw [ite_eq_left (show b≤d+b by omega),Nat.add_mul,ite_eq_right (by omega)]
      congr 2
      omega
    · intro c hc miss
      by_cases le : b≤c
      · have bad : n-c*M < T := by
          have eq : c*M=(c-b)*M+b*M := by rw [←Nat.add_mul,Nat.sub_add_cancel le]
          by_contra! h
          have ok := (admissible p).mp hc
          exact miss (mem_image.mpr ⟨c-b,(admissible p).mpr (by omega),Nat.sub_add_cancel le⟩)
        simp [le,bad]
      · simp [le]

def chosen (R : List ℕ) (m : ℕ) := R.toFinset.filter (fun x => 0<x ∧ x ≤ m)
def load (R : List ℕ) (r m : ℕ) := r * ∑ x∈chosen R m, x
def bit (R : List ℕ) (M : ℕ) := if M∈R then 1 else 0

theorem chosenStep (R : List ℕ) (m : ℕ) :
    chosen R (m+1)=if m+1∈R then insert (m+1) (chosen R m) else chosen R m := by
  ext x
  by_cases eq : x=m+1
  · subst x;split <;> simp_all [chosen]
  · have le : x ≤ m+1 ↔ x ≤ m := by omega
    split <;> simp [chosen,eq,le]

theorem tallyStep (R : List ℕ) (r m : ℕ) :
    (chosen R (m+1)).card=(chosen R m).card+bit R (m+1) ∧
    load R r (m+1)=load R r m+need R r (m+1)*(m+1) := by
  have fresh : m+1∉chosen R m := by simp [chosen]
  unfold load bit need
  rw [chosenStep]
  split
  · rw [card_insert_of_notMem fresh,sum_insert fresh]
    exact ⟨rfl,by ring⟩
  · simp

theorem weightStep (R : List ℕ) (r M c : ℕ) (hr : 0 < r) :
    ways (c+need R r M)=2^(bit R M)*factor R M c := by
  by_cases mem : M∈R
  · simp [ways,need,bit,factor,mem,Nat.ne_of_gt hr]
  · simp [ways,need,bit,factor,mem]

-- For a required size the overline can be chosen in two ways.
-- After r copies have been removed, the remaining parts of that
-- size must therefore be counted without another choice of marking.
theorem countFormula (R : List ℕ) (r m n : ℕ) (hr : 0 < r) (pos : ∀ x∈R, 0<x) :
    count R r m n =
      if n < load R r m then 0 else
        2^(chosen R m).card*countedWithRemovedMarks R m (n-load R r m) := by
  induction m generalizing n with
  | zero =>
    have emp : chosen R 0=∅ := by ext;simp [chosen];omega
    have all (w : Over) : full R r 0 w :=
      fun x h le => ((pos x h).not_ge le).elim
    simp [count,all,load,emp,overpartitionLists,countedWithRemovedMarks]
    split <;> simp
  | succ m ih =>
    rw [countStep,(tallyStep R r m).1,(tallyStep R r m).2]
    simp only [ih]
    rw [shiftSum _ _ _ _ (Nat.succ_pos _) (fun n =>
      2^(chosen R m).card*countedWithRemovedMarks R m n)]
    split
    · rfl
    · rw [removedStep,Finset.mul_sum,pow_add]
      exact sum_congr rfl (fun c _ => by rw [weightStep R _ _ _ hr];ring)

theorem trimEnum {j n : ℕ} (le : n≤j) :
    overpartitionLists j n=overpartitionLists n n := by
  induction j,le using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [enumerate,Nat.div_eq_of_lt (by omega)]
    simpa [rows] using ih

theorem trimRemoved (R : List ℕ) {j n : ℕ} (le : n≤j) :
    countedWithRemovedMarks R j n=countedWithRemovedMarks R n n := by
  induction j,le using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [countedWithRemovedMarks,Nat.div_eq_of_lt (by omega)]
    simpa using ih

def enough (R : List ℕ) (r : ℕ) (w : Over) := ∀ x∈R, r ≤ mult w x

theorem countAll (R : List ℕ) (r n : ℕ) (hr : 0 < r)
    (pos : ∀ x∈R, 0<x) (nd : R.Nodup) :
    ((overpartitionLists n n).filter (fun w => decide (enough R r w))).length =
      if n < r*R.sum then 0 else
        2^R.length*countedWithRemovedMarks R (n-r*R.sum) (n-r*R.sum) := by
  let m := n+R.sum
  have le : n ≤ m := by unfold m;omega
  have bound (x) (hx : x∈R) : x ≤ m := by
    have := List.le_sum_of_mem hx
    unfold m;omega
  have eq : chosen R m=R.toFinset := by
    ext x
    simp only [chosen,mem_filter,List.mem_toFinset]
    exact ⟨fun h => h.1,fun h => ⟨h,pos x h,bound x h⟩⟩
  have E : load R r m = r*R.sum := by
    rw [load,eq,List.sum_toFinset (fun x => x) nd]
    simp
  have fullEq : full R r m=enough R r := by
    funext w
    exact propext ⟨fun h x hx => h x hx (bound x hx),fun h x hx _ => h x hx⟩
  have h := countFormula R r m n hr pos
  rwa [count,trimEnum le,fullEq,E,eq,List.toFinset_card_of_nodup nd,
    trimRemoved R (show n-r*R.sum ≤ m by omega)] at h

theorem totalAll (n r : ℕ) (hr : 0 < r) :
    (overpartitionLists n n).length=countedWithRemovedMarks [] n n := by
  simpa [enough] using countAll [] r n hr (by simp) (by simp)

def prog (a s k : ℕ) := (List.range k).map (fun j => a+s*j)
noncomputable def paid (a s r k : ℕ) (w : Over) :=
  if enough (prog a s k) r w then 1 else 0
def missing (a s r n : ℕ) (w : Over) :=
  ((prog a s (n+2)).find? (fun x => decide (mult w x < r))).getD 0

theorem progStep (a s k : ℕ) : prog a s (k+1) = a::prog (a+s) s k := by
  unfold prog
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [Function.comp_def,mul_zero,add_zero]
  congr 2
  funext i
  rw [Nat.succ_eq_add_one]
  ring

theorem progTake (a s k n : ℕ) (le : k≤n) : (prog a s n).take k = prog a s k := by
  rw [prog,←List.map_take,List.take_range,min_eq_left le,prog]

theorem progSum (a s k : ℕ) : (prog a s k).sum=s*(k*(k-1)/2)+k*a := by
  rw [←Nat.choose_two_right]
  induction k with
  | zero => simp [prog]
  | succ k ih =>
    have e : prog a s (k+1)=prog a s k++[a+s*k] := by simp [prog,List.range_succ]
    rw [e,List.sum_append,List.sum_singleton,ih,Nat.choose_succ_succ,Nat.choose_one_right]
    ring

-- The first missing value equals the initial term plus one step
-- for each initial segment whose multiplicities all reach r.
theorem missingValue (a s r n : ℕ) (w : Over) (stop : mult w (a+s*n) < r) :
    missing a s r n w = a+s*∑ j∈range n, paid a s r (j+1) w := by
  induction n generalizing a with
  | zero =>
    simp only [mul_zero,add_zero] at stop
    rw [missing,progStep]
    simp [stop]
  | succ n ih =>
    rw [missing,progStep a s (n+2),List.find?_cons]
    by_cases gap : mult w a < r
    · have z (j) : paid a s r (j+1) w=0 := by
        have no : ¬enough (prog a s (j+1)) r w := by
          intro h
          exact gap.not_ge (h a (by rw [progStep];simp))
        simp [paid,no]
      simp [gap,z]
    · have next : mult w (a+s+s*n) < r := by rwa [show a+s+s*n=a+s*(n+1) by ring]
      have new (j) : paid a s r (j+1) w=paid (a+s) s r j w := by
        have eq : enough (prog a s (j+1)) r w ↔ enough (prog (a+s) s j) r w := by
          rw [progStep]
          simp [enough,le_of_not_gt gap]
        simp only [paid,eq]
      rw [sum_range_succ',decide_eq_false gap]
      change missing (a+s) s r n w = _
      rw [ih _ next]
      simp only [new]
      have zero : paid (a+s) s r 0 w=1 := by simp [paid,enough,prog]
      rw [zero]
      ring

theorem missingRow (a s r n : ℕ) (ha : 1 ≤ a) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (w : Over) (hw : w∈overpartitionLists n n) :
    missing a s r n w=a+s*∑ j∈range n, paid a s r (j+1) w := by
  apply missingValue
  have eq : mult w (a+s*n) = 0 := by
    unfold mult
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro x hx
      have := boundParts hw x hx
      simp
      nlinarith
  omega

theorem totalMissing (a s r n : ℕ) (ha : 1 ≤ a) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (ws : List Over) (sub : ∀ w∈ws, w∈overpartitionLists n n) :
    (ws.map (missing a s r n)).sum = a*ws.length+
      s*∑ j∈range n, (ws.map (paid a s r (j+1))).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.length_cons,List.sum_cons,
      missingRow a s r n ha hs hr w (sub _ (by simp)),Finset.sum_add_distrib]
    rw [ih (fun u hu => sub u (List.mem_cons_of_mem _ hu))]
    ring

theorem tallyPaid (a s r k : ℕ) (ws : List Over) :
    (ws.map (paid a s r k)).sum =
      (ws.filter (fun w => decide (enough (prog a s k) r w))).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases ok : enough (prog a s k) r w <;> simp [paid,ok,Nat.add_comm]

theorem prove_claim_1 : Audit.A2354.claim_1 := by
  intro r s a n hr ha le
  have hs := ha.trans le
  let L := overpartitionLists n n
  let term := fun k => if n < r*(s*(k*(k-1)/2)+k*a) then 0 else
    2^k*countedWithRemovedMarks ((prog a s (n+2)).take k)
      (n-r*(s*(k*(k-1)/2)+k*a)) (n-r*(s*(k*(k-1)/2)+k*a))
  change (L.map (missing a s r n)).sum =
    a*countedWithRemovedMarks [] n n+s*(((List.range n).map (·+1)).map term).sum
  rw [totalMissing a s r n ha hs hr L (fun _ h => h),List.map_map,sumRange]
  unfold L
  rw [totalAll n r hr]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  let k := j+1
  have pos : ∀ x ∈ prog a s k, 0<x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    omega
  have nd : (prog a s k).Nodup := by
    apply List.Nodup.map _ List.nodup_range
    intro i l eq
    exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel eq)
  rw [tallyPaid,countAll _ r n hr pos nd,progSum]
  change _ = term k
  unfold term
  rw [progTake _ _ k _ (by unfold k;omega),show (prog a s k).length=k by simp [prog]]

end Sub.S8243

import Mathlib
import Audit.A1804

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8283

open Audit.A1804

open Finset

def sizes (m : ℕ) := (List.range m).map (·+1)

-- Coefficient of q^n after a shift by q^t. Keeping n fixed makes
-- every sum below finite, including when a shift exceeds n.
def shifted (n : ℕ) (L : List ℕ) (t : ℕ) :=
  if t ≤ n then coeff L (n-t) else 0

def box (n a b t : ℕ) := shifted n (sizes a ++ sizes b) t

theorem rangeList (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ range k, f i := by
  rw [← List.sum_toFinset f List.nodup_range,List.toFinset_range]

theorem shiftLarge {n t : ℕ} (L : List ℕ) (ht : n < t) : shifted n L t = 0 :=
  ite_eq_right (not_le.mpr ht)

theorem extendRange (n t d : ℕ) (hd : 0 < d) (L : ℕ → List ℕ) (ht : t ≤ n) :
    (∑ r ∈ range ((n-t)/d+1), coeff (L r) (n-t-r*d)) =
      ∑ r ∈ range (n+1), shifted n (L r) (t+r*d) := by
  have hh : (n-t)/d ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  apply Eq.trans (b:=∑ r ∈ range ((n-t)/d+1), shifted n (L r) (t+r*d))
  · apply sum_congr rfl
    intro r hr
    have he := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ (mem_range.mp hr))
    rw [shifted,ite_eq_left (by omega : t+r*d ≤ n),Nat.sub_sub]
  apply sum_subset (range_mono (by omega))
  intro r _ hr
  apply shiftLarge
  rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hd] at hr
  omega

theorem shiftCons (n t d : ℕ) (hd : 0 < d) (L : List ℕ) :
    shifted n (d::L) t = ∑ r ∈ range (n+1), shifted n L (t+r*d) := by
  by_cases ht : t ≤ n
  · rw [shifted,ite_eq_left ht,coeff,rangeList]
    exact extendRange n t d hd (fun _ => L) ht
  rw [shiftLarge _ (by omega : n<t)]
  exact (sum_eq_zero fun r _ => shiftLarge _ (by omega)).symm

theorem shiftInsert (n t d : ℕ) (hd : 0 < d) (L R : List ℕ) (hp : ∀ i ∈ L, 0 < i) :
    shifted n (L ++ d::R) t = ∑ r ∈ range (n+1), shifted n (L++R) (t+r*d) := by
  induction L generalizing t with
  | nil => exact shiftCons _ _ _ hd R
  | cons i L ih =>
    have hi := hp i List.mem_cons_self
    simp only [List.cons_append,shiftCons n _ i hi,ih _ (fun j hj => hp _ (List.mem_cons_of_mem _ hj))]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [add_right_comm]

theorem sizesPos (a : ℕ) : ∀ i ∈ sizes a, 0 < i := by
  intro i hi
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
  exact Nat.succ_pos _

theorem sizesSucc (a : ℕ) : sizes (a+1) = sizes a ++ [a+1] := by
  rw [sizes,sizes,List.range_succ,List.map_append,List.map_singleton]

theorem addFirst (n a b t : ℕ) :
    box n (a+1) b t = ∑ r ∈ range (n+1), box n a b (t+r*(a+1)) := by
  rw [box,sizesSucc,List.append_assoc,List.singleton_append]
  exact shiftInsert _ _ _ (Nat.succ_pos _) _ _ (sizesPos _)

theorem addSecond (n a b t : ℕ) :
    box n a (b+1) t = ∑ r ∈ range (n+1), box n a b (t+r*(b+1)) := by
  rw [box,sizesSucc,← List.append_assoc]
  have hp : ∀ i ∈ sizes a ++ sizes b, 0 < i :=
    fun i hi => (List.mem_append.mp hi).elim (sizesPos _ _) (sizesPos _ _)
  simpa only [box,List.append_nil] using shiftInsert n t (b+1) (Nat.succ_pos _) _ [] hp

theorem boxLarge {n t : ℕ} (a b : ℕ) (ht : n < t) : box n a b t = 0 := shiftLarge _ ht

theorem secondStep (n a b t : ℕ) :
    box n a (b+1) t = box n a b t + box n a (b+1) (t+(b+1)) := by
  rw [addSecond,addSecond n a b (t+(b+1)),sum_range_succ',
    sum_range_succ (fun r => box n a b (t+(b+1)+r*(b+1))) n]
  have he : n < t+(b+1)+n*(b+1) := by nlinarith
  rw [boxLarge _ _ he,add_zero,zero_mul,add_zero,add_comm (box n a b t)]
  apply congrArg (· + box n a b t)
  apply sum_congr rfl
  intro r _
  rw [Nat.succ_mul,add_assoc,add_comm (b+1)]

theorem secondSteps (n a b t L : ℕ) :
    box n a (b+L) t =
      box n a b t + ∑ j ∈ range L, box n a (b+j+1) (t+(b+j+1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← Nat.add_assoc,secondStep,ih,sum_range_succ,add_assoc]

theorem sumTail (n k : ℕ) (f : ℕ → ℕ) (hz : ∀ j, n < j → f j = 0) :
    (∑ j ∈ range (n+1), if k ≤ j then f j else 0) = ∑ r ∈ range (n+1), f (k+r) := by
  let g (j : ℕ) := if k ≤ j then f j else 0
  have he : ∑ j ∈ range (n+1), g j = ∑ j ∈ range (k+(n+1)), g j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw [mem_range] at hj
    simp [g,hz j (by omega)]
  have hlow : ∑ j ∈ range k, g j = 0 := by
    apply sum_eq_zero
    exact fun j hj => ite_eq_right (not_le.mpr (mem_range.mp hj))
  rw [sum_range_add g k (n+1),hlow,zero_add] at he
  simpa only [g,Nat.le_add_right,ite_true] using he

theorem sumCut (n r c : ℕ) (hr : r ≤ n) (f : ℕ → ℕ) :
    ∑ j ∈ range (r-c), f j =
      ∑ j ∈ range (n+1), if c+1+j ≤ r then f j else 0 := by
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext j
  rw [mem_range,mem_filter,mem_range]
  omega

-- A level counts partitions having at least s^2 rows of length at
-- least s. The summation variable is the number of extra rows.
def level (n s : ℕ) :=
  ∑ r ∈ range (n+1), box n (s-1) (s^2+r) (s^3+r*s)

def band (n s : ℕ) :=
  ∑ r ∈ range (n+1), box n (s-1) (s^2+min r (2*s)) (s^3+r*s)

def spill (n s j r : ℕ) :=
  box n (s-1) ((s+1)^2+j) ((s^3+r*s)+((s+1)^2+j))

-- Cap the number of excess parts at (s+1)^2-1. The discarded
-- contribution is grouped by the first index above that cap.
theorem splitLevel (n s r : ℕ) (hr : r ≤ n) :
    box n (s-1) (s^2+r) (s^3+r*s) =
      box n (s-1) (s^2+min r (2*s)) (s^3+r*s) +
      ∑ j ∈ range (n+1), if 2*s+1+j ≤ r then spill n s j r else 0 := by
  rw [← sumCut n r (2*s) hr (fun j => spill n s j r)]
  by_cases h : r ≤ 2*s
  · rw [min_eq_left h,Nat.sub_eq_zero_of_le h,range_zero,sum_empty,add_zero]
  rw [min_eq_right (le_of_not_ge h)]
  have he := secondSteps n (s-1) (s^2+2*s) (s^3+r*s) (r-2*s)
  rw [show s^2+2*s+(r-2*s)=s^2+r by omega] at he
  rw [he]
  refine congrArg (_+·) (sum_congr rfl ?_)
  intro j _
  rw [show s^2+2*s+j+1=(s+1)^2+j by ring]
  rfl

theorem collectSpill (n s j : ℕ) (hs : 0 < s) :
    (∑ r ∈ range (n+1), if 2*s+1+j ≤ r then spill n s j r else 0) =
      box n s ((s+1)^2+j) ((s+1)^3+j*(s+1)) := by
  have hz (r : ℕ) (hr : n < r) : spill n s j r = 0 := by
    unfold spill
    apply boxLarge
    have hu : r ≤ r*s := by simpa using Nat.mul_le_mul_left r (show 1 ≤ s from hs)
    omega
  rw [sumTail n (2*s+1+j) (spill n s j) hz]
  have he := addFirst n (s-1) ((s+1)^2+j) ((s+1)^3+j*(s+1))
  rw [Nat.sub_add_cancel hs] at he
  rw [he]
  apply sum_congr rfl
  intro r _
  unfold spill
  congr 1
  ring

theorem levelStep (n s : ℕ) (hs : 0 < s) : level n s = band n s + level n (s+1) := by
  unfold level band
  rw [sum_congr rfl (fun r hr => splitLevel n s r (Nat.le_of_lt_succ (mem_range.mp hr))),
    sum_add_distrib]
  refine congrArg (_+·) ?_
  rw [sum_comm,Nat.add_sub_cancel]
  exact sum_congr rfl fun j _ => collectSpill n s j hs

theorem allBands (n m : ℕ) :
    level n 1 = (∑ j ∈ range m, band n (j+1)) + level n (m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih,levelStep n (m+1) (by omega),sum_range_succ]
    simp only [add_assoc]

theorem atBottom (n : ℕ) :
    coeff (sizes n) n = (if n == 0 then 1 else 0) + level n 1 := by
  have he := secondSteps n 0 0 0 n
  simp only [zero_add] at he
  have htop : box n 0 n 0 = coeff (sizes n) n := by simp [box,shifted,sizes]
  have hzero : box n 0 0 0 = (if n == 0 then 1 else 0) := by simp [box,shifted,sizes,coeff]
  rw [← htop,he,hzero,level,sum_range_succ (fun r => box n (1-1) (1^2+r) (1^3+r*1)) n]
  simp only [Nat.sub_self,one_pow,mul_one,add_comm 1]
  rw [boxLarge _ _ (by omega : n < n+1),add_zero]

theorem bandFormula (n s : ℕ) (hs : 0 < s) :
    band n s = if s^3 > n then 0 else
      ((List.range ((n-s^3)/s+1)).map fun r =>
        coeff (sizes (s-1) ++ sizes (s^2+min r (2*s))) (n-s^3-r*s)).sum := by
  rw [band]
  split
  next h => exact sum_eq_zero (fun _ _ => boxLarge _ _ (by omega))
  next h =>
    rw [rangeList]
    exact (extendRange n (s^3) s hs (fun r => sizes (s-1) ++ sizes (s^2+min r (2*s)))
      (le_of_not_gt h)).symm

theorem lastLevel (n : ℕ) : level n (n+1) = 0 := by
  apply sum_eq_zero
  intro r _
  apply boxLarge
  have hh : n < (n+1)^3 := by
    rw [show (n+1)^3=n^3+3*n^2+3*n+1 by ring]
    omega
  omega

-- Coefficient identity for (7) in Theorem 3.1, with no degree cutoff.
theorem cubeCoefficient (n : ℕ) : check n = true := by
  unfold check
  dsimp only
  rw [beq_iff_eq,rangeList]
  have he := allBands n n
  rw [lastLevel,add_zero] at he
  change coeff (sizes n) n = _
  rw [atBottom,he]
  refine congrArg (_+·) (sum_congr rfl ?_)
  intro i _
  exact bandFormula n (i+1) (by omega)

theorem prove_claim_1 : Audit.A1804.claim_1 := fun n => cubeCoefficient n.val

end Sub.S8283

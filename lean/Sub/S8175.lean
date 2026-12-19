import Mathlib
import Audit.A2422

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8175

open Audit.A2422

private lemma in_cell (x y i t : ℕ) :
    (x,y) ∈ cell i t ↔
      (x = 4*i+t ∧ y = x+4) ∨ (x = 4*i+t+4 ∧ y = x+1) ∨
      (x = 4*i+t+1 ∧ y = x+4) ∨ (x = 4*i+t ∧ y = x+1) := by
  simp only [cell,edge,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

private lemma in_board (x y n : ℕ) :
    (x,y) ∈ board n ↔
    (∃ i < 2*n, (x,y) ∈ cell i 1) ∨
    (∃ i < n, (x,y) ∈ cell (2*i+1) 0 ∨ (x,y) ∈ cell (2*i+1) 2) := by
  simp only [board,List.mem_eraseDups,List.mem_append,List.mem_flatMap,List.mem_range]

private lemma vertical {n j r : ℕ} (hn : 0 < n) (hj : j ≤ 2*n) (hr : r ≤ 2) :
    (4*j+r,4*j+r+1) ∈ board n ↔ 0 < j ∨ r = 1 := by
  rw [in_board]
  constructor
  · rintro (⟨i,hi,h⟩ | ⟨i,hi,h | h⟩) <;> rw [in_cell] at h <;> omega
  intro h
  by_cases e : r = 1
  · exact Or.inl ⟨min j (2*n-1),by omega,(in_cell _ _ _ _).mpr (by omega)⟩
  refine Or.inr ⟨(j-1)/2,by omega,?_⟩
  rw [in_cell,in_cell]
  omega

private lemma horizontal {n j r : ℕ} (hr : r < 4) :
    (4*j+r,4*(j+1)+r) ∈ board n ↔ j < 2*n ∧ (j%2 = 1 ∨ r = 1 ∨ r = 2) := by
  rw [in_board]
  constructor
  · rintro (⟨i,hi,h⟩ | ⟨i,hi,h | h⟩) <;> rw [in_cell] at h <;> omega
  rintro ⟨hj,h⟩
  by_cases e : r = 1 ∨ r = 2
  · exact Or.inl ⟨j,hj,(in_cell _ _ _ _).mpr (by omega)⟩
  refine Or.inr ⟨j/2,by omega,?_⟩
  rw [in_cell,in_cell]
  omega

private lemma occupied {n j r : ℕ} (hn : 0 < n) (hj : j ≤ 2*n) (hr : r < 4) :
    (board n).any (fun (a,b) => a == 4*j+r || b == 4*j+r) = true ↔
      0 < j ∨ r = 1 ∨ r = 2 := by
  simp only [List.any_eq_true,Prod.exists,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨x,y,h,h'⟩
    rw [in_board] at h
    rcases h with ⟨i,hi,h⟩ | ⟨i,hi,h | h⟩ <;> rw [in_cell] at h <;> omega
  intro h
  let t := if r=0 then 0 else if r=3 then 2 else 1
  have ht : t ≤ 2 := by unfold t; split_ifs <;> omega
  exact ⟨4*j+t,4*j+t+1,(vertical hn hj ht).mpr (by unfold t; split_ifs <;> omega),
    by unfold t; split_ifs <;> omega⟩

private def fills (full : Bool) (s : ℕ) : Bool :=
  if s=0 then true
  else if s=3 then full
  else if s=6 then true
  else if s=12 then full
  else if s=15 then full && full
  else false

private def gate (full running wide : Bool) (a b : ℕ) : Bool :=
  let c := if full then 15 else 6
  let used := Nat.lor a b
  Nat.land a b == 0 && Nat.land used c == used &&
    (List.range 4).all (fun r => !b.testBit r || (running && (wide || r == 1 || r == 2))) &&
    fills full (Nat.xor used c)

private lemma fills_eq {n j : ℕ} (hn : 0 < n) (hj : j ≤ 2*n) (s : ℕ) :
    verticalFill (board n) j s = fills (decide (0 < j)) s := by
  have h (r : ℕ) (hr : r ≤ 2) :
      (board n).contains (4*j+r,4*j+r+1) = (decide (0 < j) || r == 1) := by
    rw [Bool.eq_iff_iff,List.contains_iff_mem,vertical hn hj hr]
    simp
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [show 4*j+1+1 = 4*j+2 by omega] at h1
  simp only [show 4*j+2+1 = 4*j+3 by omega] at h2
  simp only [verticalFill,fills,h0,h1,h2]
  simp

private lemma gate_eq {n j : ℕ} (hn : 0 < n) (hj : j ≤ 2*n) (a b : ℕ) :
    allowedTransition (board n) j a b =
      gate (decide (0 < j)) (decide (j < 2*n)) (decide (j%2=1)) a b := by
  have col : ((List.range 4).filter (fun r =>
      (board n).any (fun (x,y) => x == 4*j+r || y == 4*j+r))).foldl
        (fun m r => m + 2^r) 0 = if decide (0 < j) then 15 else 6 := by
    have e : (List.range 4).filter (fun r =>
        (board n).any (fun (x,y) => x == 4*j+r || y == 4*j+r)) =
        (List.range 4).filter (fun r => decide (0 < j) || r == 1 || r == 2) := by
      apply List.filter_congr
      intro r hr
      rw [Bool.eq_iff_iff,occupied hn hj (List.mem_range.mp hr)]
      simp [or_assoc]
    rw [e]
    cases decide (0 < j) <;> rfl
  have out : (List.range 4).all (fun r =>
      !b.testBit r || (board n).contains (4*j+r,4*(j+1)+r)) =
      (List.range 4).all (fun r =>
        !b.testBit r || (decide (j < 2*n) && (decide (j%2=1) || r == 1 || r == 2))) := by
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    rw [Bool.or_eq_true,Bool.or_eq_true,List.contains_iff_mem,horizontal (List.mem_range.mp hr)]
    simp [or_assoc]
  simp only [allowedTransition,gate,col,out,fills_eq hn hj]

private def lookup (X : List ℕ) (i : ℕ) : ℕ := X[i]?.getD 0

private def initial : List ℕ := 1 :: List.replicate 15 0

private def advance (g : ℕ → ℕ → Bool) (X : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((List.range 16).map fun i => if g i j then X i else 0).sum

private def states (n k : ℕ) : List ℕ :=
  (List.range k).foldl (fun row j =>
    (List.range 16).map (advance (allowedTransition (board n) j) (lookup row))) initial

private lemma next_row {n k t : ℕ} (hn : 0 < n) (hk : k ≤ 2*n) (ht : t < 16) :
    lookup (states n (k+1)) t =
      advance (gate (decide (0 < k)) (decide (k < 2*n)) (decide (k%2=1)))
        (lookup (states n k)) t := by
  have he : allowedTransition (board n) k =
      gate (decide (0 < k)) (decide (k < 2*n)) (decide (k%2=1)) :=
    funext fun a => funext fun b => gate_eq hn hk a b
  unfold states
  rw [@List.range_succ k,List.foldl_append,List.foldl_cons,List.foldl_nil,he]
  unfold lookup
  rw [List.getElem?_map,List.getElem?_range ht]
  rfl

private lemma advance_congr {X Y : ℕ → ℕ} (h : ∀ i < 16, X i = Y i)
    (g : ℕ → ℕ → Bool) (j : ℕ) :
    advance g X j = advance g Y j := by
  apply congrArg List.sum
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

private lemma advance_lin (g : ℕ → ℕ → Bool) (X Y : ℕ → ℕ) (a b j : ℕ) :
    advance g (fun i => a * X i + b * Y i) j =
      a * advance g X j + b * advance g Y j := by
  unfold advance
  generalize List.range 16 = L
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    split <;> ring

-- The frontier after each complete pair has only two attainable masks:
-- no edges going right (0), or the two central edges (6).
private def sparse (a b i : ℕ) : ℕ := if i = 0 then a else if i = 6 then b else 0
private def oddGate := gate true true true
private def evenGate := gate true true false

private lemma first_col (i : Fin 16) :
    advance (gate false true false) (lookup initial) i.val = sparse 1 1 i.val := by
  fin_cases i <;> decide +kernel

private lemma base_zero (i : Fin 16) :
    advance evenGate (advance oddGate (sparse 1 0)) i.val = sparse 5 1 i.val := by
  fin_cases i <;> decide +kernel

private lemma base_six (i : Fin 16) :
    advance evenGate (advance oddGate (sparse 0 1)) i.val = sparse 1 1 i.val := by
  fin_cases i <;> decide +kernel

private lemma advance_pair (a b i : ℕ) (hi : i < 16) :
    advance evenGate (advance oddGate (sparse a b)) i = sparse (5*a+b) (a+b) i := by
  have eq : sparse a b = fun t => a*sparse 1 0 t + b*sparse 0 1 t := by
    funext t
    unfold sparse
    split_ifs <;> simp
  rw [eq]
  have h := funext (advance_lin oddGate (sparse 1 0) (sparse 0 1) a b)
  rw [h,advance_lin,base_zero ⟨i,hi⟩,base_six ⟨i,hi⟩]
  unfold sparse
  split_ifs <;> ring

private def front : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 => (5*(front k).1+(front k).2, (front k).1+(front k).2)

-- At the right boundary only mask 0 is read, so deleting all outgoing
-- horizontal edges there does not change that entry.
private lemma terminal (running : Bool) (X : ℕ → ℕ) :
    advance (gate true running false) X 0 = advance evenGate X 0 := by
  have he (i : ℕ) : gate true running false i 0 = evenGate i 0 := by
    unfold evenGate gate
    cases running <;> rfl
  unfold advance
  simp only [he]

private lemma frontier (n k : ℕ) (hn : 0 < n) (hk : k ≤ n)
    (i : ℕ) (hi : i < 16) (hc : k < n ∨ i = 0) :
    lookup (states n (2*k+1)) i = sparse (front k).1 (front k).2 i := by
  induction k generalizing i with
  | zero =>
    have hp : 0 < 2*n := by omega
    rw [next_row hn hp.le hi,decide_eq_true hp]
    exact first_col ⟨i,hi⟩
  | succ k ih =>
    have hodd (t : ℕ) (ht : t < 16) :
        lookup (states n (2*(k+1))) t =
          advance oddGate (sparse (front k).1 (front k).2) t := by
      have h1 : 2*k+1 < 2*n := by omega
      have h2 : 0 < 2*k+1 := by omega
      have h3 : (2*k+1)%2 = 1 := by omega
      rw [show 2*(k+1) = 2*k+1+1 by omega,next_row hn h1.le ht,
        decide_eq_true h1,decide_eq_true h2,decide_eq_true h3]
      exact advance_congr (fun j hj => ih (by omega) j hj (.inl (by omega))) oddGate t
    have h1 : 2*(k+1) ≤ 2*n := by omega
    have h2 : 0 < 2*(k+1) := by omega
    have h3 : ¬ (2*(k+1))%2 = 1 := by omega
    rw [next_row hn h1 hi,decide_eq_true h2,decide_eq_false h3,advance_congr hodd]
    suffices he : advance (gate true (decide (2*(k+1) < 2*n)) false)
        (advance oddGate (sparse (front k).1 (front k).2)) i =
        advance evenGate (advance oddGate (sparse (front k).1 (front k).2)) i by
      rw [he,advance_pair _ _ _ hi]
      rfl
    rcases hc with h | rfl
    · rw [decide_eq_true (show 2*(k+1) < 2*n by omega)]
      rfl
    · exact terminal _ _

private lemma count_eq (n : ℕ) : transferCount n = (front n).1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide +kernel
  exact frontier n n hn le_rfl 0 (by decide) (Or.inr rfl)

theorem prove_claim_1 : Audit.A2422.claim_1 := by
  simp only [claim_1,count_eq]
  refine ⟨rfl,rfl,?_⟩
  rintro (_|_|k) hk
  · omega
  · omega
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,front]
  push_cast
  ring

end Sub.S8175

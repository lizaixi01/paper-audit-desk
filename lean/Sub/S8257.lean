import Mathlib
import Audit.A2359

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8257

open Audit.A2359

open Finset
abbrev Word := List ℕ

-- A walk has l intermediate symbols, all in range m. Its ends x,y
-- are fixed. Consecutive symbols satisfy exactly the allowed drop.
def walk (x y : ℕ) : Word → Bool
  | [] => decide (x≤y+1)
  | z::w => decide (x≤z+1) && walk z y w

def paths (m l x y : ℕ) := ((vectors m l).filter (walk x y)).length

theorem chainZip (x y : ℕ) (w : Word) :
    ((x::w).zip (w++[y])).all (fun p => decide (p.1 ≤ p.2+1)) = walk x y w := by
  induction w generalizing x with
  | nil => simp [walk]
  | cons z w ih =>
    rw [List.cons_append,List.zip_cons_cons,List.all_cons,ih,walk]

theorem circleWalk (x : ℕ) (w : Word) : circular (x::w)=walk x x w := by
  simpa only [circular,Audit.A2359.rotation,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,List.take_zero]
    using chainZip x x w

theorem countHead (f : Word → Bool) (m : ℕ) (ws : List Word) :
    ((ws.flatMap (fun w => (List.range m).map (fun x => x::w))).filter f).length =
      ∑ x∈range m, (ws.filter (fun w => f (x::w))).length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih]
    have first : (((List.range m).map fun x => x::w).filter f).length =
        ∑ x∈range m, if f (x::w) then 1 else 0 := by
      rw [List.filter_map,List.length_map,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rw [←List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1
      ext x
      simp [Function.comp_def]
    rw [first,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases eq : f (x::w) <;> simp [eq,Nat.add_comm]

theorem totalPaths (n : ℕ) :
    (areaSequences (n+1)).length=∑ i∈range (n+1), paths (n+1) n i i := by
  rw [areaSequences,vectors,countHead]
  exact sum_congr rfl fun x _ => congrArg List.length
    (List.filter_congr fun w _ => circleWalk x w)

theorem pathStep (m l x y : ℕ) :
    paths m (l+1) x y = ∑ i∈range m, if x ≤ i+1 then paths m l i y else 0 := by
  rw [paths,vectors,countHead]
  apply sum_congr rfl
  intro i _
  by_cases le : x ≤ i+1 <;> simp [walk,le,paths]

theorem impossible (m l x y : ℕ) (tooHigh : l+y+1 < x) : paths m l x y=0 := by
  induction l generalizing x with
  | zero => simp [paths,vectors,walk,show ¬x≤y+1 by omega]
  | succ l ih =>
    rw [pathStep]
    apply sum_eq_zero
    intro i _
    split
    · exact ih _ (by omega)
    · rfl

-- Difference of adjacent row sums. One term descends one level
-- and consumes a symbol, the other ascends without consuming one.
theorem recurrence (m l x y : ℕ) (le : x ≤ m) :
    paths m (l+1) x y =
      (if x=0 then 0 else paths m l (x-1) y) +
      (if x=m then 0 else paths m (l+1) (x+1) y) := by
  have up : (if x=m then 0 else paths m (l+1) (x+1) y)=paths m (l+1) (x+1) y := by
    split
    · subst x
      rw [pathStep]
      exact (sum_eq_zero fun i hi => ite_eq_right
        (show ¬ m+1 ≤ i+1 by have := mem_range.mp hi;omega)).symm
    · rfl
  rw [up,pathStep,pathStep]
  cases x with
  | zero => simp
  | succ x =>
    have hi : x∈range m := mem_range.mpr le
    rw [ite_eq_right (Nat.succ_ne_zero x),Nat.add_sub_cancel]
    conv_rhs => lhs;rw [←(sum_ite_eq' (range m) x (fun i => paths m l i y)).trans (ite_eq_left hi)]
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun i _ => by split_ifs <;> omega)

theorem zeroRow (m x y : ℕ) (le : x≤y+1) : paths m 0 x y=1 := by
  simp [paths,vectors,walk,le]

-- The binomial expression counts walks between two walls. Its two
-- correction terms cancel the contributions just outside the walls.
-- Verify the formula directly by Pascal's rule. The condition on l
-- and y keeps each correction invisible at the opposite wall.
theorem betweenWalls (m y : ℕ) (hy : y < m) (n l x : ℕ)
    (hx : x ≤ m) (hl : l ≤ m) (short : l+y+1 ≤ m+x)
    (clock : 2*l+y+1=n+x) :
    paths m l x y + n.choose (l+y+2) + n.choose (l+m+1-x) = n.choose l := by
  induction n generalizing l x with
  | zero =>
    rw [Nat.choose_eq_zero_of_lt (show 0 < l+y+2 by omega),
      Nat.choose_eq_zero_of_lt (show 0 < l+m+1-x by omega)]
    cases l with
    | zero => rw [zeroRow _ _ _ (by omega)];rfl
    | succ l =>
      rw [impossible _ _ _ _ (by omega),Nat.choose_eq_zero_of_lt (by omega)]
  | succ n ih =>
    cases l with
    | zero =>
      rw [zeroRow _ _ _ (by omega),Nat.choose_eq_zero_of_lt (show n+1 < 0+y+2 by omega),
        Nat.choose_eq_zero_of_lt (show n+1 < 0+m+1-x by omega)]
      simp
    | succ l =>
      have down : (if x=0 then 0 else paths m l (x-1) y) +
          n.choose (l+y+2) + n.choose (l+1+m+1-x) = n.choose l := by
        split
        · rename_i bottom
          rw [Nat.choose_eq_zero_of_lt (show n < l+1+m+1-x by omega),zero_add,add_zero]
          exact Nat.choose_symm_of_eq_add (by omega)
        · rw [show l+1+m+1-x=l+m+1-(x-1) by omega]
          exact ih l (x-1) (by omega) (by omega) (by omega) (by omega)
      have up : (if x=m then 0 else paths m (l+1) (x+1) y) +
          n.choose (l+1+y+2) + n.choose (l+1+m-x) = n.choose (l+1) := by
        split
        · rename_i top
          rw [Nat.choose_eq_zero_of_lt (show n < l+1+y+2 by omega),
            show l+1+m-x=l+1 by omega,zero_add,zero_add]
        · rw [show l+1+m-x=l+1+m+1-(x+1) by omega]
          exact ih (l+1) (x+1) (by omega) (by omega) (by omega) (by omega)
      have a : (n+1).choose (l+1+y+2) = n.choose (l+y+2)+n.choose (l+1+y+2) := by
        rw [show l+1+y+2=l+y+2+1 by omega,Nat.choose_succ_succ]
      have b : (n+1).choose (l+1+m+1-x)=n.choose (l+1+m-x)+n.choose (l+1+m+1-x) := by
        rw [show l+1+m+1-x=l+1+m-x+1 by omega,Nat.choose_succ_succ]
      rw [recurrence _ _ _ _ hx,a,b,Nat.choose_succ_succ,←down,←up]
      ac_rfl

theorem diagonal (n i : ℕ) (hi : i < n+1) :
    paths (n+1) n i i + (2*n+1).choose (n+i+2) +
      (2*n+1).choose (2*n+2-i)=(2*n+1).choose n := by
  rw [show 2*n+2-i=n+(n+1)+1-i by omega]
  exact betweenWalls (n+1) i hi (2*n+1) n i hi.le (by omega) (by omega) (by omega)

-- Each of the two correction sums is the same binomial tail.
-- The complete binomial row consists of two copies of this tail
-- and the two equal central coefficients.
theorem tailRight (n : ℕ) :
    ∑ i∈range (n+1), (2*n+1).choose (2*n+2-i) = ∑ i∈range n, (2*n+1).choose i := by
  rw [sum_range_succ',Nat.sub_zero,Nat.choose_eq_zero_of_lt (show 2*n+1 < 2*n+2 by omega),add_zero]
  exact sum_congr rfl (fun i hi => Nat.choose_symm_of_eq_add (by have := mem_range.mp hi;omega))

theorem tailLeft (n : ℕ) :
    ∑ i∈range (n+1), (2*n+1).choose (n+i+2) = ∑ i∈range n, (2*n+1).choose i := by
  rw [←tailRight]
  conv_lhs => rw [←sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+(n+1-1-i)+2=2*n+2-i by omega]

theorem splitRow (n : ℕ) :
    2^(2*n+1) = 2*((∑ i∈range n, (2*n+1).choose i)+(2*n+1).choose n) := by
  have half : ∑ i∈range (n+1), (2*n+1).choose (n+1+i) =
      ∑ i∈range (n+1), (2*n+1).choose i := by
    conv_rhs => rw [←sum_range_reflect]
    exact sum_congr rfl (fun i hi => Nat.choose_symm_of_eq_add (by have := mem_range.mp hi;omega))
  rw [←Nat.sum_range_choose,show 2*n+1+1=n+1+(n+1) by omega,sum_range_add,half,
    sum_range_succ]
  exact (two_mul _).symm

theorem prove_claim_3 : Audit.A2359.claim_3 := by
  intro m pm
  cases m with
  | zero => omega
  | succ n =>
    have h := sum_congr (s₁:=range (n+1)) rfl (fun i hi => diagonal n i (mem_range.mp hi))
    rw [sum_add_distrib,sum_add_distrib,tailLeft,tailRight,←totalPaths,
      sum_const,card_range,nsmul_eq_mul] at h
    have a := congrArg (Nat.cast : ℕ → ℤ) h
    have b := congrArg (Nat.cast : ℕ → ℤ) (splitRow n)
    rw [show 2*(n+1)-1=2*n+1 by omega,Nat.add_sub_cancel]
    push_cast at a b ⊢
    linarith only [a,b]

end Sub.S8257

import Mathlib
import Audit.A1820

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8292

open Audit.A1820

-- Keep the coefficients in ascending degree. Empty lists are zero,
-- so a branch missing the target contributes no inversion test.
def joinCounts : List ℕ → List ℕ → List ℕ
  | [],v => v
  | u,[] => u
  | a::u,b::v => (a+b)::joinCounts u v

def markStep (p t : List ℕ) : List ℕ → List ℕ
  | [] => []
  | a::u => if inversions t < inversions p then 0::a::u else a::u

def chainCounts (target : List ℕ) (pairs : List (ℕ × ℕ)) : ℕ → List ℕ → List ℕ
  | 0,p => if p == target then [1] else []
  | f+1,p =>
    (pairs.map fun (i,j) =>
      let t := (p.set i p[j]!).set j p[i]!
      markStep p t (chainCounts target pairs f t)).foldr joinCounts []

def chainRow (n : ℕ) : List ℕ :=
  let id := List.range (n+1)
  chainCounts (id.tail ++ [0]) (swaps (n+1)) n id

def asValue (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::u => a+q*asValue q u

theorem joinValue (q : ℕ) (u v : List ℕ) :
    asValue q (joinCounts u v) = asValue q u + asValue q v := by
  induction u generalizing v with
  | nil => simp [joinCounts,asValue]
  | cons a u ih =>
    cases v with
    | nil => simp [joinCounts,asValue]
    | cons b v =>
      rw [joinCounts,asValue,ih,asValue,asValue]
      ring

theorem markValue (q : ℕ) (p t u : List ℕ) :
    asValue q (markStep p t u) =
      (if inversions t < inversions p then q else 1) * asValue q u := by
  cases u with
  | nil => simp [markStep,asValue]
  | cons =>
    rw [markStep]
    split <;> simp [asValue]

theorem sumValues (q : ℕ) (U : List (List ℕ)) :
    asValue q (U.foldr joinCounts []) = (U.map (asValue q)).sum := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    rw [List.foldr_cons,joinValue,ih,List.map_cons,List.sum_cons]

theorem chainValue (q : ℕ) (target : List ℕ) (pairs : List (ℕ × ℕ))
    (f : ℕ) (p : List ℕ) :
    asValue q (chainCounts target pairs f p) = weight q target pairs f p := by
  induction f generalizing p with
  | zero =>
    rw [chainCounts,weight]
    split <;> simp [asValue]
  | succ f ih =>
    rw [chainCounts,weight,sumValues,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨i,j⟩ _
    simp only [Function.comp_apply,markValue,ih]

theorem valueCriterion (n q : ℕ) :
    check n q = true ↔ asValue q (chainRow n) = recurrence q n n := by
  unfold check chainRow
  dsimp only
  rw [beq_iff_eq,chainValue]

theorem firstRow : chainRow 1 = [1] := by decide +kernel
theorem secondRow : chainRow 2 = [2,1] := by decide +kernel
theorem thirdRow : chainRow 3 = [6,8,2] := by decide +kernel
theorem fourthRow : chainRow 4 = [24,58,37,6] := by decide +kernel

-- The recurrence gives exactly these four polynomials. No upper
-- bound on the value of q is required for the comparison.
theorem smallRanks (n : ℕ) (hn : n ≤ 4) (q : ℕ) : check n q = true := by
  rw [valueCriterion]
  interval_cases n
  · rfl
  · rw [firstRow]
    simp [asValue,recurrence,List.range_succ]
  · rw [secondRow]
    norm_num [asValue,recurrence,List.range_succ,Nat.choose]
    ring
  · rw [thirdRow]
    norm_num [asValue,recurrence,List.range_succ,Nat.choose]
    ring
  · rw [fourthRow]
    norm_num [asValue,recurrence,List.range_succ,Nat.choose]
    ring

theorem prove_claim_1 : Audit.A1820.claim_1 := by
  intro n q
  exact smallRanks (n.val+1) (by omega) q.val

end Sub.S8292

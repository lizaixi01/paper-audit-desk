import Mathlib
import Audit.A1767

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8095

open Audit.A1767 PellTile

theorem weightedSingles (L : List ℕ) (W : List (List PellTile)) :
    ((L.flatMap fun i => W.map (single i :: ·)).map tileSign).sum =
      (L.map (fun i => (-1:ℤ)^i)).sum * (W.map tileSign).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_map]
    change (W.map fun w => (-1:ℤ)^i * tileSign w).sum + _ = _
    rw [List.sum_map_mul_left,List.map_cons,List.sum_cons,add_mul]

theorem weightedDouble (W : List (List PellTile)) :
    ((W.map (doubled :: ·)).map tileSign).sum = -(W.map tileSign).sum := by
  induction W with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,tileSign]
    ring

theorem prove_claim_1 : Audit.A1767.claim_1 := by
  intro k _
  refine ⟨by simp [pellImbalance,pellWords,tileSign],?_,?_⟩
  · simp [pellImbalance,pellWords,List.map_map,Function.comp_def,tileSign,alphabetSign]
  · intro n
    unfold pellImbalance alphabetSign
    rw [pellWords,List.map_append,List.sum_append,weightedSingles,weightedDouble]
    rfl

theorem alternating (k : ℕ) :
    alphabetSign (2*k)=0 ∧ alphabetSign (2*k+1)=1 := by
  have step (k : ℕ) : alphabetSign (k+1)=alphabetSign k+(-1:ℤ)^k := by
    simp [alphabetSign,List.range_succ]
  induction k with
  | zero => simp [alphabetSign,List.range_succ]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,step (2*k+1+1),step (2*k+1),ih.2]
    simp [pow_succ,pow_mul]

theorem patternRec (n : ℕ) : oddPattern (n+2)=oddPattern (n+1)-oddPattern n := by
  unfold oddPattern
  split_ifs <;> omega

theorem prove_claim_2 : Audit.A1767.claim_2 := by
  intro k hk
  obtain ⟨zero,one,recur⟩ := prove_claim_1 k hk
  constructor
  · intro even n
    have eq : alphabetSign k=0 := by
      rw [show k=2*(k/2) by omega];exact (alternating _).1
    induction n with
    | zero => simp [zero,one,eq]
    | succ n ih =>
      rw [show 2*(n+1)=2*n+2 by omega,show 2*n+2+1=2*n+1+2 by omega,recur,recur (2*n+1),eq,
        pow_succ]
      simp [ih.1,ih.2]
  · intro odd n
    have eq : alphabetSign k=1 := by
      rw [show k=2*(k/2)+1 by omega];exact (alternating _).2
    induction n using Nat.twoStepInduction with
    | zero => norm_num [zero,oddPattern]
    | one => norm_num [one,eq,oddPattern]
    | more n p q => rw [recur,eq,one_mul,p,q,patternRec]

end Sub.S8095

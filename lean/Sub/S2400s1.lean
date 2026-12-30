import Mathlib
import Audit.A2400
import Audit.A2400s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2400s1

open Audit.A2400 Audit.A2400s1

private theorem relation (a b : ℕ) (x y : SubdivisionVertex (a+1) (b+1)) :
    (subdividedCompleteBipartite a b).Adj x y ↔ subdivisionAdj x y = true := by
  have z {n : ℕ} (k : Fin (n+1)) : k.val = 0 ↔ k = 0 := by simp
  rcases x with (_ | i | j) <;> rcases y with (_ | k | l) <;>
    simp [subdividedCompleteBipartite,SimpleGraph.fromRel_adj,subdivisionAdj,
      z,and_comm] <;> tauto

private theorem sameMatrix (a b : ℕ) :
    adjacencyMatrixReal (subdividedCompleteBipartite a b) =
      subdivisionMatrix (a+1) (b+1) := by
  ext i j
  unfold adjacencyMatrixReal subdivisionMatrix
  simp only [relation]

private theorem sameRadius (a b : ℕ) :
    lambda1 (subdividedCompleteBipartite a b) = radius (a+1) (b+1) := by
  unfold lambda1 radius
  rw [sameMatrix]
  apply congrArg sSup
  ext z
  simp only [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not,Set.mem_ofPred_eq]

private theorem bound (s t n : ℕ) (hn : 7 ≤ n) :
    (let a := (n-1)/2
     let b := n/2
     radius (s+2) (t+2) ≤ radius a b ∧
       (radius a b = radius (s+2) (t+2) ↔ (s,t) = (a,b))) ↔
    (lambda1 (subdividedCompleteBipartite ((n - 1) / 2 - 1) (n / 2 - 1)) ≥
      lambda1 (subdividedCompleteBipartite (s + 1) (t + 1)) ∧
      (lambda1 (subdividedCompleteBipartite ((n - 1) / 2 - 1) (n / 2 - 1)) =
        lambda1 (subdividedCompleteBipartite (s + 1) (t + 1)) ↔
        s = (n - 1) / 2 ∧ t = n / 2)) := by
  simp only [sameRadius,Prod.mk.injEq,
    Nat.sub_add_cancel (show 1 ≤ (n-1)/2 by omega),
    Nat.sub_add_cancel (show 1 ≤ n/2 by omega)]
theorem solution : Audit.A2400.claim_1 ↔ Audit.A2400s1.claim_1 := by
  constructor
  · intro h s t n hs hst hsum
    exact (bound s t n (by omega)).mp (h s t n hs hst (by omega))
  · intro h s t n hs hst hsum
    exact (bound s t n (by omega)).mpr (h s t n hs hst (by omega))

end Sub.S2400s1

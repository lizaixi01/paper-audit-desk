import Mathlib
import Audit.A3636
import Audit.A3636s72

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s72

open Audit.A3636 Audit.A3636s72 Finset
variable {n m r s : ℕ}

private theorem step (i j : Fin n) :
    (i.val + 1) % n = j.val ↔ i.val + 1 = j.val ∨ (j.val = 0 ∧ i.val + 1 = n) := by
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with h|h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · change i.val + 1 = n at h
    rw [h,Nat.mod_self]
    omega

private theorem diag (hn : 3 ≤ n) (i : Fin n) : cycleAdj n i i = false := by
  simp only [cycleAdj,decide_eq_false_iff_not,step]
  omega

private theorem cycleMask (hn : 3 ≤ n) (i j : Fin n) :
    (if cycleAdj n i j = true then (1:ℝ) else 0) = sgNext i j + sgNext j i +
      (if i.val = 0 ∧ j.val + 1 = n then 1 else 0) +
      (if j.val = 0 ∧ i.val + 1 = n then 1 else 0) := by
  simp only [cycleAdj,decide_eq_true_eq,step,sgNext]
  split_ifs <;> first | omega | norm_num

private noncomputable def positiveCycle (n : ℕ) : SgM (Fin n) :=
  Matrix.of fun i j => if cycleAdj n i j = true then 1 else 0

private theorem witness (hn : 3 ≤ n) : sgRing (positiveCycle n) 0 := by
  have entries (i j : Fin n) : positiveCycle n i j = 0 ∨ positiveCycle n i j = 1 := by
    simp only [positiveCycle,Matrix.of_apply]
    split <;> simp
  refine ⟨hn,Nat.zero_le _,⟨fun i => ?_,fun i j => ?_,fun i j => ?_⟩,?_,fun i j => ?_⟩
  · simp [positiveCycle,diag hn]
  · have h : cycleAdj n i j = cycleAdj n j i := by simp [cycleAdj,or_comm]
    simp only [positiveCycle,Matrix.of_apply,h]
  · exact (entries i j).imp_right Or.inl
  · have h (i j : Fin n) : positiveCycle n i j ≠ -1 := by rcases entries i j with h|h <;> norm_num [h]
    simp [sgNegEdges,h]
  · rw [← cycleMask hn]
    change |positiveCycle n i j| = positiveCycle n i j
    rcases entries i j with h|h <;> simp [h]

private theorem count {A : SgM (Fin m)} {B : SgM (Fin n)} (ha : sgRing A r) (hb : sgRing B s)
    (x : Fin m × Fin n) : sgDeg (sgCartesian A B) x = (degreeOf (torusAdj m n) x : ℝ) := by
  have a (i j : Fin m) := (ha.2.2.2.2 i j).trans (cycleMask ha.1 i j).symm
  have b (i j : Fin n) := (hb.2.2.2.2 i j).trans (cycleMask hb.1 i j).symm
  have pulse (y : Fin m × Fin n) :
      |sgCartesian A B x y| = if torusAdj m n x y = true then (1:ℝ) else 0 := by
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    by_cases hi : i=k
    · subst k
      simp [sgCartesian,torusAdj,diag ha.1,b]
    · by_cases hj : j=l
      · subst l
        simp [sgCartesian,torusAdj,hi,a]
      · simp [sgCartesian,torusAdj,hi,hj]
  simp only [sgDeg,degreeOf,pulse,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem solution : Audit.A3636.claim_72 ↔ Audit.A3636s72.claim_1 := by
  constructor
  · intro h m n r s hm hn _ _ v
    have e := h m n 0 0 _ _ (witness hm) (witness hn) v
    rw [count (witness hm) (witness hn)] at e
    exact_mod_cast e
  · intro h m n r s A B ha hb v
    rw [count ha hb,h m n r s ha.1 hb.1 ha.2.1 hb.2.1 v]
    norm_num

end Sub.S3636s72

import Mathlib
import Audit.A3895
import Audit.A3895s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3895s3

set_option maxHeartbeats 1000000 in
theorem dag_bridge {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (hb : Audit.A3895.ntearsBinary B) :
    Audit.A3895.ntearsDAG B ↔ Audit.A3895s3.IsDAGBinary B := by
  let R : Fin d → Fin d → Prop := fun i j => B i j ≠ 0
  constructor
  · intro hd
    have hn (i j : Fin d) : 0 ≤ B i j := by
      rcases hb i j with h | h <;> rw [h] <;> norm_num
    have hp (i j : Fin d) (h : Relation.TransGen R i j) :
        ∃ k : ℕ, 1 ≤ k ∧ 0 < (B ^ k) i j := by
      induction h with
      | single e =>
        refine ⟨1, le_rfl, ?_⟩
        rw [pow_one]
        exact lt_of_le_of_ne (hn _ _) (Ne.symm e)
      | @tail b c _ e ih =>
        obtain ⟨k, hk, hk'⟩ := ih
        refine ⟨k + 1, Nat.succ_pos _, ?_⟩
        rw [pow_succ, Matrix.mul_apply]
        exact lt_of_lt_of_le (mul_pos hk' (lt_of_le_of_ne (hn b c) (Ne.symm e)))
          (Finset.single_le_sum (f := fun x => (B ^ k) i x * B x c)
            (fun x _ => mul_nonneg (Matrix.pow_apply_nonneg hn k i x) (hn x c))
            (Finset.mem_univ b))
    intro i hi
    obtain ⟨k, hk, hki⟩ := hp i i hi
    exact (ne_of_gt hki) (hd k hk i)
  · intro hd k hk
    have hp : ∀ i j, (B ^ k) i j ≠ 0 → Relation.TransGen R i j := by
      induction k, hk using Nat.le_induction with
      | base =>
        rw [pow_one]
        exact fun i j h => Relation.TransGen.single h
      | succ k _ ih =>
        intro i j h
        rw [pow_succ, Matrix.mul_apply] at h
        obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        exact (ih i x (left_ne_zero_of_mul hx)).tail (right_ne_zero_of_mul hx)
    intro i
    exact not_ne_iff.mp fun h => hd i (hp i i h)

set_option maxHeartbeats 1000000 in
theorem solution : Audit.A3895.claim_3 ↔ Audit.A3895s3.claim_1 := by
  unfold Audit.A3895.claim_3 Audit.A3895s3.claim_1
  refine forall_congr' fun d => forall_congr' fun B => ?_
  constructor
  · intro h hb
    exact (dag_bridge B hb).symm.trans (h hb)
  · intro h hb
    exact (dag_bridge B hb).trans (h hb)

end Sub.S3895s3

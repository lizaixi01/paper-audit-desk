import Mathlib
import Audit.A10219
import Audit.A10219s74

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s74

open Audit.A10219 Audit.A10219s74

private lemma ratio (n r m : ℕ) (hm : 0 < m) :
    (d_r n r : ℝ) / (m : ℝ) > 1 ↔ m < r * (2*n-r) := by
  rw [gt_iff_lt, lt_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m), one_mul]
  unfold d_r
  exact_mod_cast Iff.rfl

private lemma without_observations {n r : ℕ} (X : RMat n n) (hr : 0 < r)
    (hx : X.rank = r) :
    Set.Infinite {Y : RMat n n | Y.rank = r ∧ agrees ∅ Y X} := by
  have nz : X ≠ 0 := by
    intro h
    rw [h, Matrix.rank_zero] at hx
    exact hr.ne hx
  let f : ℕ → RMat n n := fun k => ((k : ℝ) + 1) • X
  have inj : Function.Injective f := by
    intro a b e
    have eq : (a : ℝ) + 1 = (b : ℝ) + 1 := smul_left_injective ℝ nz e
    exact_mod_cast add_right_cancel eq
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨k,rfl⟩
  refine ⟨?_, by simp [agrees]⟩
  exact (Matrix.rank_smul_of_mem_nonZeroDivisors X
    (mem_nonZeroDivisors_iff_ne_zero.mpr (by positivity : (k : ℝ) + 1 ≠ 0))).trans hx

theorem solution : Audit.A10219.claim_74 ↔ Audit.A10219s74.claim_1 := by
  constructor
  · intro h n r m _ hr hm hdim X hx S card
    have rn : r ≤ n := by simpa [hx] using X.rank_le_card_width
    exact h n r X S hr rn hx (card ▸ (ratio n r m hm).mp hdim)
  · intro h n r X S hr rn hx bound
    by_cases empty : S = ∅
    · subst S
      exact without_observations X hr hx
    have hs := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    exact h n r S.card (hr.trans_le rn) hr hs ((ratio n r S.card hs).mpr bound) X hx S rfl

end Sub.S10219s74

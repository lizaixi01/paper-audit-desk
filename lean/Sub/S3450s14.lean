import Mathlib
import Audit.A3450
import Audit.A3450s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s14

open Audit.A3450s14 MeasureTheory ProbabilityTheory

private theorem varianceSum {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (Y : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (Y i)) :
    (∑ i, claimVar P (Y i)) = ∑ i, variance (Y i) P := by
  apply Finset.sum_congr rfl
  intro i _
  exact (variance_eq_integral (hm i).aemeasurable).symm

theorem solution : Audit.A3450.claim_14 ↔ Audit.A3450s14.claim_1 := by
  constructor
  · intro h Ω _ P _ n M t Y ht hm hi hY
    change P.real _ ≤ _
    rcases ht.eq_or_lt with he | ht
    · subst t
      exact measureReal_le_one.trans (by norm_num)
    by_cases hM : 0 < M
    · rw [varianceSum P Y hm]
      exact h Ω P n M t hM ht Y hi hm hY
    · have hy : ∀ (i : Fin n) (x : Ω), Y i x = 0 :=
        fun i x => le_antisymm ((hY i x).2.trans (le_of_not_gt hM)) (hY i x).1
      have hz : claimSum n Y = fun _ => 0 := by
        funext x
        simp [claimSum, hy]
      have hE : {x | t ≤ |claimSum n Y x - claimExpect P (claimSum n Y)|} = ∅ := by
        simp [hz, claimExpect, not_le.mpr ht]
      rw [hE, measureReal_empty]
      exact mul_nonneg (by norm_num) (Real.exp_pos _).le
  · intro h Ω _ P _ n M t _ ht Y hi hm hY
    have ha := h Ω P n M t Y ht.le hm hi hY
    rw [varianceSum P Y hm] at ha
    exact ha

end Sub.S3450s14

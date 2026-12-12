import Mathlib
import Audit.A2546
import Audit.A2546s1

set_option autoImplicit false

namespace Sub.S2546s1

theorem solution : Audit.A2546.claim_1 ↔ Audit.A2546s1.claim_1 := by
  constructor
  · intro H d S hS
    by_cases hd : d = 0
    · subst hd
      exfalso
      have hdiam : Metric.diam S ≤ 0 := by
        refine Metric.diam_le_of_forall_dist_le ?_ ?_
        · norm_num
        · intro x _ y _
          have hx : x = (0 : EuclideanSpace ℝ (Fin 0)) := by
            apply norm_eq_zero.mp
            simp [EuclideanSpace.norm_eq]
          have hy : y = (0 : EuclideanSpace ℝ (Fin 0)) := by
            apply norm_eq_zero.mp
            simp [EuclideanSpace.norm_eq]
          rw [hx, hy]
          simp
      rw [hS] at hdiam
      norm_num at hdiam
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
      obtain ⟨P, hpart, hclosed⟩ := H d hdpos S hS
      unfold Audit.A2546.Partition at hpart
      obtain ⟨hcover, hdisj, hdiamlt⟩ := hpart
      refine ⟨P, hclosed, ?_, hdisj, hcover.symm, hdiamlt⟩
      intro i x hx
      rw [hcover]
      exact Set.mem_iUnion.mpr ⟨i, hx⟩
  · intro H d hd S hS
    obtain ⟨P, hclosed, hsub, hdisj, hcover, hdiamlt⟩ := H d S hS
    refine ⟨P, ?_, hclosed⟩
    unfold Audit.A2546.Partition
    exact ⟨hcover.symm, hdisj, hdiamlt⟩

end Sub.S2546s1

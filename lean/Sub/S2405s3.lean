import Mathlib
import Audit.A2405
import Audit.A2405s3

set_option autoImplicit false

namespace Sub.S2405s3

theorem solution : Audit.A2405.claim_3 ↔ Audit.A2405s3.claim_1 := by
  have h0 : (Audit.A2405s3.kStarGraph 4 2).neighborSet 0 = {1, 2, 3} := by
    ext x
    fin_cases x <;> simp [Audit.A2405s3.kStarGraph] <;> decide
  have h1 : (Audit.A2405s3.kStarGraph 4 2).neighborSet 1 = {0, 2, 3} := by
    ext x
    fin_cases x <;> simp [Audit.A2405s3.kStarGraph] <;> decide
  have h2 : (Audit.A2405s3.kStarGraph 4 2).neighborSet 2 = {0, 1} := by
    ext x
    fin_cases x <;> simp [Audit.A2405s3.kStarGraph] <;> decide
  have h3 : (Audit.A2405s3.kStarGraph 4 2).neighborSet 3 = {0, 1} := by
    ext x
    fin_cases x <;> simp [Audit.A2405s3.kStarGraph] <;> decide
  have e0 : ({1, 2, 3} : Set (Fin 4)) = ↑({1, 2, 3} : Finset (Fin 4)) := by
    ext x
    simp
  have e1 : ({0, 2, 3} : Set (Fin 4)) = ↑({0, 2, 3} : Finset (Fin 4)) := by
    ext x
    simp
  have e2 : ({0, 1} : Set (Fin 4)) = ↑({0, 1} : Finset (Fin 4)) := by
    ext x
    simp
  have e3 : ({0, 1} : Set (Fin 4)) = ↑({0, 1} : Finset (Fin 4)) := by
    ext x
    simp
  have d0 : ((Audit.A2405s3.kStarGraph 4 2).neighborSet 0).ncard = 3 := by
    rw [h0, e0]; simp <;> decide
  have d1 : ((Audit.A2405s3.kStarGraph 4 2).neighborSet 1).ncard = 3 := by
    rw [h1, e1]; simp <;> decide
  have d2 : ((Audit.A2405s3.kStarGraph 4 2).neighborSet 2).ncard = 2 := by
    rw [h2, e2]; simp <;> decide
  have d3 : ((Audit.A2405s3.kStarGraph 4 2).neighborSet 3).ncard = 2 := by
    rw [h3, e3]; simp <;> decide
  have hprod : Audit.A2405s3.prod2 (Audit.A2405s3.kStarGraph 4 2) = 11664 := by
    unfold Audit.A2405s3.prod2
    rw [Fin.prod_univ_four, d0, d1, d2, d3] <;> norm_num
  have hfalse3 : ¬ Audit.A2405.claim_3 := Audit.A2405.refute_claim_3
  have hfalse1 : ¬ Audit.A2405s3.claim_1 := by
    intro hc
    have heq := hc 4 2 (by decide) (by decide) (by decide)
    rw [hprod] at heq
    norm_num at heq
  exact ⟨fun h => absurd h hfalse3, fun h => absurd h hfalse1⟩

end Sub.S2405s3

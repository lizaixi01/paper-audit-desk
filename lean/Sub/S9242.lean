import Mathlib
import Audit.A7667

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9242

open MeasureTheory Set
open Audit.A7667

theorem prove_claim_5 : Audit.A7667.claim_5 := by
  intro d D C T w _ _ _ hw_meas hw
  have hwf : Measurable (fun y => ENNReal.ofReal (w y)) :=
    ENNReal.measurable_ofReal.comp hw_meas

  have key : ∀ (S : Score D), scoring univ univ S → ∀ μ ∈ weightedFamily w C,
      ∀ x : D, risk (weightedScore w S) μ x
        = weightMass w μ * risk S (weightLaw w μ) x := by
    intro S hscoring μ hμ x
    obtain ⟨-, hpos, hfin, -⟩ := hμ
    have hmeas : Measurable (fun y => ENNReal.ofReal (S x y)) :=
      ENNReal.measurable_ofReal.comp (hscoring x (mem_univ x)).1
    have hsplit : ∀ y : D, ENNReal.ofReal (weightedScore w S x y)
        = ENNReal.ofReal (w y) * ENNReal.ofReal (S x y) := by
      intro y
      unfold weightedScore
      rw [ENNReal.ofReal_mul (hw y)]
    unfold risk weightLaw
    rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul μ hwf hmeas]
    simp only [smul_eq_mul, Pi.mul_apply]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hpos.ne' hfin.ne, one_mul]
    exact lintegral_congr hsplit

  have transfer : ∀ S : Score D, scoring univ univ S →
      (consistent univ C T S →
        consistent univ (weightedFamily w C) (fun μ => T (weightLaw w μ))
          (weightedScore w S)) ∧
      (strictScore univ C T S →
        strictScore univ (weightedFamily w C) (fun μ => T (weightLaw w μ))
          (weightedScore w S)) := by
    intro S hscoring
    constructor
    · intro hcons μ hμ t ht x _
      rw [key S hscoring μ hμ t, key S hscoring μ hμ x]
      gcongr
      exact hcons (weightLaw w μ) hμ.2.2.2 t ht x (mem_univ x)
    · intro hstrict
      constructor
      · intro μ hμ t ht x _
        rw [key S hscoring μ hμ t, key S hscoring μ hμ x]
        gcongr
        exact hstrict.1 (weightLaw w μ) hμ.2.2.2 t ht x (mem_univ x)
      · intro μ hμ t ht x _ heq
        rw [key S hscoring μ hμ t, key S hscoring μ hμ x] at heq
        have heq' := (ENNReal.mul_right_inj hμ.2.1.ne' hμ.2.2.1.ne).mp heq
        exact hstrict.2 (weightLaw w μ) hμ.2.2.2 t ht x (mem_univ x) heq'
  have hel_part : elicitable univ univ C T →
      elicitable univ univ (weightedFamily w C) (fun μ => T (weightLaw w μ)) := by
    intro hel
    obtain ⟨hfunc, S, hscoring, hstrict⟩ := hel
    refine ⟨?_, weightedScore w S, ?_, (transfer S hscoring).2 hstrict⟩
    · intro μ hμ
      exact hfunc (weightLaw w μ) hμ.2.2.2
    · intro x _
      constructor
      · exact hw_meas.mul (hscoring x (mem_univ x)).1
      · intro y _
        exact mul_nonneg (hw y) ((hscoring x (mem_univ x)).2 y (mem_univ y))
  exact ⟨hel_part, fun S hscoring => transfer S hscoring⟩

end Sub.S9242

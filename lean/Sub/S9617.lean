import Mathlib
import Audit.A8959

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9617

theorem prove_claim_1 : Audit.A8959.claim_1 := by
  intro Ω _ P _ X hX h01 l
  have hchord : ∀ᵐ ω ∂P, Real.exp (l * X ω) ≤ (1 - X ω) + X ω * Real.exp l := by
    filter_upwards [h01] with ω hω
    have h0 : (0:ℝ) ≤ X ω := hω.1
    have h1 : X ω ≤ 1 := hω.2
    have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ l) (by linarith : (0:ℝ) ≤ 1 - X ω) h0 (by ring : (1 - X ω) + X ω = 1)
    simp only [smul_eq_mul] at h
    have heq : (1 - X ω) * (0:ℝ) + X ω * l = l * X ω := by ring
    rw [heq] at h
    simpa using h
  have hintX : MeasureTheory.Integrable X P := by
    apply MeasureTheory.Integrable.of_bound (hX.aestronglyMeasurable) 1
    filter_upwards [h01] with ω hω
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hω.1, hω.2]
  have hintexp : MeasureTheory.Integrable (fun ω => Real.exp (l * X ω)) P := by
    refine MeasureTheory.Integrable.of_bound ?_ (Real.exp |l|) ?_
    · exact (Real.continuous_exp.measurable.comp (measurable_const.mul hX)).aestronglyMeasurable
    · filter_upwards [h01] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      have : l * X ω ≤ |l| := by
        calc l * X ω ≤ |l| * X ω := by
              apply mul_le_mul_of_nonneg_right (le_abs_self l) hω.1
          _ ≤ |l| * 1 := mul_le_mul_of_nonneg_left hω.2 (abs_nonneg l)
          _ = |l| := mul_one _
      exact this
  have hintrhs : MeasureTheory.Integrable (fun ω => (1 - X ω) + X ω * Real.exp l) P :=
    ((MeasureTheory.integrable_const 1).sub hintX).add (hintX.mul_const _)
  calc ∫ ω, Real.exp (l * X ω) ∂P
      ≤ ∫ ω, ((1 - X ω) + X ω * Real.exp l) ∂P :=
        MeasureTheory.integral_mono_ae hintexp hintrhs hchord
    _ = 1 - (∫ ω, X ω ∂P) + (∫ ω, X ω ∂P) * Real.exp l := by
        rw [MeasureTheory.integral_add (f := fun ω => 1 - X ω) (g := fun ω => X ω * Real.exp l) ((MeasureTheory.integrable_const 1).sub hintX) (hintX.mul_const _),
          MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hintX,
          MeasureTheory.integral_const, MeasureTheory.integral_mul_const]
        simp

end Sub.S9617

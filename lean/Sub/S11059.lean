import Audit.A10907
import Audit.A10907s8
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11059

open Audit.A10907 Audit.A10907s8
open MeasureTheory ProbabilityTheory Filter
open scoped Real Topology ENNReal NNReal

private def splitSamples {N : ℕ} (z : Fin N → ℝ × ℝ) : Samples N :=
  fun k => if k.2 then (z k.1).2 else (z k.1).1

private theorem splitLaw (N : ℕ) :
    MeasurePreserving (@splitSamples N) (branches N) (sourceLaw N) := by
  have hm : Measurable (@splitSamples N) := by
    apply Measurable.of_eval
    rintro ⟨i,b⟩
    cases b
    · exact (measurable_pi_apply i).fst
    · exact (measurable_pi_apply i).snd
  refine ⟨hm, Eq.symm ?_⟩
  unfold sourceLaw
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (@splitSamples N) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => (s (i,false)) ×ˢ (s (i,true)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h i
      exact ⟨h (i,false),h (i,true)⟩
    · rintro h ⟨i,b⟩
      cases b
      · exact (h i).1
      · exact (h i).2
  rw [he, branches, Measure.pi_pi, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  simp [Measure.prod_prod, mul_comm]

private theorem readProbability (L : ℕ) (Γ γ : ℝ) (hΓ : 0 < Γ) :
    mrcOut L (γ/Γ) = mrcBelow L Γ γ := by
  let S := {z : Samples L | (∑ i : Fin L, ((z (i,false))^2 + (z (i,true))^2)) < γ/Γ}
  have hm : MeasurableSet S := by
    apply measurableSet_lt _ measurable_const
    fun_prop
  have he : (@splitSamples L) ⁻¹' S =
      {z : Fin L → ℝ × ℝ | Γ * (∑ i : Fin L, ((z i).1^2 + (z i).2^2)) < γ} := by
    ext z
    simp only [Set.mem_preimage,S,Set.mem_ofPred,splitSamples, Bool.false_eq_true,
      ite_false, ite_true,lt_div_iff₀ hΓ]
    rw [mul_comm]
  change (sourceLaw L S).toReal = _
  rw [← (splitLaw L).measure_preimage hm.nullMeasurableSet, he]
  rfl

private theorem readRHS (L : ℕ) (q : ℝ) :
    1 - Real.exp (-q) * (∑ k ∈ Finset.range L, q^k / (k.factorial : ℝ)) = formula25 L q := by
  simp only [formula25,div_eq_mul_inv,one_mul]
  simp_rw [mul_comm (q^_ : ℝ)]

theorem solution : Audit.A10907.claim_8 ↔ Audit.A10907s8.claim_1 := by
  constructor
  · intro h L Γ γ hL hΓ hγ
    let _ : NeZero L := ⟨hL.ne'⟩
    rw [← readProbability L Γ γ hΓ, ← readRHS]
    exact h L γ Γ hγ hΓ
  · intro h L hz γ Γ hγ hΓ
    dsimp only
    rw [readProbability L Γ γ hΓ, readRHS]
    exact h L Γ γ (NeZero.pos _) hΓ hγ

end Sub.S11059

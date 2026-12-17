import Mathlib
import Audit.A3847
import Audit.A3847s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3847s1

open MeasureTheory
open scoped ENNReal
universe u

private theorem loss_measurable (m : ℝ) : Measurable (Audit.A3847s1.mapeLoss m) := by
  unfold Audit.A3847s1.mapeLoss
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).abs.div measurable_id.abs))

private theorem loss_map {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {T : Ω → ℝ} (hT : Measurable T) (m : ℝ) :
    Audit.A3847.J_ennreal μ T m = Audit.A3847s1.jFun (μ.map T) m := by
  unfold Audit.A3847.J_ennreal Audit.A3847s1.jFun
  rw [lintegral_map (loss_measurable m) hT]
  rfl

private theorem condition_map {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {T : Ω → ℝ} (hT : Measurable T) :
    Audit.A3847.prop1Cond μ T ↔
      (μ.map T) {0} = 0 ∧ Audit.A3847s1.mapeCondPos (μ.map T) ∧ Audit.A3847s1.mapeCondNeg (μ.map T) := by
  unfold Audit.A3847.prop1Cond Audit.A3847s1.mapeCondPos Audit.A3847s1.mapeCondNeg
  have hz : (μ.map T) ({0} : Set ℝ) = μ {ω | T ω = 0} := Measure.map_apply hT (measurableSet_singleton 0)
  have eq1 (k : ℕ) : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one k
  have eq2 (k : ℕ) : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by
    rw [Nat.cast_add]
    rfl
  have pos : (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) *
    μ {ω | T ω ∈ Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) (1 / ((k + 1 : ℕ) : ℝ))}) =
    ∑' k : ℕ, ((k : ENNReal) + 1) * (μ.map T) (Set.Ioc (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1))) := by
    apply tsum_congr
    intro k
    rw [Nat.cast_add, Nat.cast_one, eq1 k, eq2 k, Measure.map_apply hT measurableSet_Ioc]
    rfl
  have neg : (∑' k : ℕ, ((k + 1 : ℕ) : ENNReal) *
    μ {ω | T ω ∈ Set.Ico (-1 / ((k + 1 : ℕ) : ℝ)) (-1 / ((k + 2 : ℕ) : ℝ))}) =
    ∑' k : ℕ, ((k : ENNReal) + 1) * (μ.map T) (Set.Ico (-1 / ((k : ℝ) + 1)) (-1 / ((k : ℝ) + 2))) := by
    apply tsum_congr
    intro k
    rw [Nat.cast_add, Nat.cast_one, eq1 k, eq2 k, Measure.map_apply hT measurableSet_Ico]
    rfl
  rw [hz, pos, neg, lt_top_iff_ne_top, lt_top_iff_ne_top]

private theorem transport {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {T : Ω → ℝ} (hT : Measurable T) :
    ((∀ m : ℝ, Audit.A3847.J_ennreal μ T m < ⊤) ↔ Audit.A3847.prop1Cond μ T) ∧
    (¬ Audit.A3847.prop1Cond μ T → ∀ m : ℝ, m ≠ 0 → Audit.A3847.J_ennreal μ T m = ⊤) ↔
    ((∀ m : ℝ, Audit.A3847s1.jFun (μ.map T) m < ⊤) ↔
      ((μ.map T) {0} = 0 ∧ Audit.A3847s1.mapeCondPos (μ.map T) ∧ Audit.A3847s1.mapeCondNeg (μ.map T))) ∧
    (¬ ((μ.map T) {0} = 0 ∧ Audit.A3847s1.mapeCondPos (μ.map T) ∧ Audit.A3847s1.mapeCondNeg (μ.map T)) →
      ∀ m : ℝ, m ≠ 0 → Audit.A3847s1.jFun (μ.map T) m = ⊤) := by
  let Q := (μ.map T) {0} = 0 ∧ Audit.A3847s1.mapeCondPos (μ.map T) ∧ Audit.A3847s1.mapeCondNeg (μ.map T)
  have hCond : Audit.A3847.prop1Cond μ T ↔ Q := condition_map μ hT
  have eq : Audit.A3847.J_ennreal μ T = Audit.A3847s1.jFun (μ.map T) :=
    funext (loss_map μ hT)
  rw [eq, hCond]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3847.claim_1.{u} ↔ Audit.A3847s1.claim_1 := by
  unfold Audit.A3847.claim_1 Audit.A3847s1.claim_1
  constructor
  · intro first μ _
    let e : ULift.{u} ℝ ≃ᵐ ℝ := MeasurableEquiv.ulift
    let lifted : Measure (ULift.{u} ℝ) := μ.map e.symm
    letI : IsProbabilityMeasure lifted :=
      (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
    have h := (transport lifted e.measurable).mp (first _ lifted e e.measurable)
    have eMap : lifted.map e = μ := by
      unfold lifted
      rw [Measure.map_map e.measurable e.symm.measurable]
      have he : (e ∘ e.symm : ℝ → ℝ) = id := funext e.apply_symm_apply
      rw [he, Measure.map_id]
    rw [eMap] at h
    exact h
  · intro second Ω _ μ _ T hT
    letI : IsProbabilityMeasure (μ.map T) :=
      (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
    exact (transport μ hT).mpr (second (μ.map T))

end Sub.S3847s1

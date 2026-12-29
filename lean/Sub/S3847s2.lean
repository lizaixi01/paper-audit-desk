import Mathlib
import Audit.A3847
import Audit.A3847s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3847s2

open Audit.A3847 Audit.A3847s2 MeasureTheory
universe u v

private theorem reindex (f : ℕ → ENNReal) (h : f 0 = 0) :
    ∑' i, f i = ∑' i : ℕ, f (i+1) := by
  symm
  apply Function.Injective.tsum_eq Nat.succ_injective
  rintro (_ | i) hi
  · exact (hi h).elim
  · exact ⟨i,rfl⟩

private theorem conditions {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → ℝ) :
    prop1Cond μ T ↔ mapeFiniteConditions μ T := by
  unfold prop1Cond mapeFiniteConditions
  apply and_congr Iff.rfl
  apply and_congr
  · apply iff_of_eq
    congr 1
    symm
    refine (reindex _ (by simp)).trans ?_
    apply tsum_congr
    intro k
    have r : ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 := by ring
    simp [Nat.cast_add,Set.preimage,r]
  · apply iff_of_eq
    congr 1
    symm
    refine (reindex _ (by simp)).trans ?_
    apply tsum_congr
    intro k
    have r : ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 := by ring
    simp [Nat.cast_add,Set.preimage,r,neg_div]

private theorem transport : Audit.A3847.claim_2.{u} → Audit.A3847.claim_2.{v} := by
  intro h Ω _ μ _ T mt hT
  let f : Ω → ULift.{u} ℝ := fun x => ULift.up (T x)
  have mf : Measurable f := measurable_up.comp mt
  let ν : Measure (ULift.{u} ℝ) := μ.map f
  let U : ULift.{u} ℝ → ℝ := ULift.down
  have mU : Measurable U := measurable_down
  haveI : IsProbabilityMeasure ν := ⟨by
    unfold ν
    rw [Measure.map_apply mf MeasurableSet.univ]
    simp⟩
  have e (A : Set ℝ) (a : MeasurableSet A) :
      ν {x | U x ∈ A} = μ {x | T x ∈ A} :=
    Measure.map_apply mf (mU a)
  have cond : prop1Cond ν U := by
    unfold prop1Cond at *
    refine ⟨?_,?_,?_⟩
    · exact (e {0} (measurableSet_singleton _)).trans hT.1
    · refine lt_of_eq_of_lt ?_ hT.2.1
      apply tsum_congr
      intro k
      rw [e _ measurableSet_Ioc]
    · refine lt_of_eq_of_lt ?_ hT.2.2
      apply tsum_congr
      intro k
      rw [e _ measurableSet_Ico]
  have eq : J_ennreal ν U = J_ennreal μ T := by
    funext m
    exact lintegral_map ((measurable_mape m).comp mU) mf
  have r := h _ ν U mU cond
  rw [eq] at r
  exact r

private theorem compareZero : Audit.A3847.claim_2.{0} ↔ Audit.A3847s2.claim_1 := by
  constructor
  · intro h Ω _ μ _ T mt c
    exact h Ω μ T mt ((conditions μ T).mpr c)
  · intro h Ω _ μ _ T mt c
    exact h μ T mt ((conditions μ T).mp c)

theorem solution : Audit.A3847.claim_2.{u} ↔ Audit.A3847s2.claim_1 :=
  (Iff.intro transport.{u,0} transport.{0,u}).trans compareZero

end Sub.S3847s2

import Audit.A10236
import Audit.A10236s31
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10753

open MeasureTheory Audit.A10236s31
open Audit.A10236 (coverAt)
private def bS : Fin 5 → ℝ := ![1,0,0,0,0]
private def eS : Fin 3 → ℝ := ![0,2,-2]
private def sisWitnessRows (u v : ℝ) (k : Fin 3) (i : Fin 5) : ℝ :=
  ![![1,1,1,1,1], ![-1,0,0,u,v], ![0,-1,-1,-1-u,-1-v]] k i
private theorem supp (i : Fin 5) : i ∈ trueModel bS ↔ i = 0 := by
  fin_cases i <;> norm_num [trueModel,bS]
private theorem test (u v : ℝ) (d : ℕ) :
    sisIncluded bS d (sisWitnessRows u v) eS ↔
      sisRank (sisOmega (sisWitnessRows u v) (linearResponse (sisWitnessRows u v) bS eS)) 0 < d := by
  constructor
  · intro h
    exact h ((supp 0).mpr rfl)
  · intro h i hi
    rw [(supp i).mp hi]
    exact h
private noncomputable def rS (u v : ℝ) :=
  sisRank (sisOmega (sisWitnessRows u v) (linearResponse (sisWitnessRows u v) bS eS)) 0
private theorem calcR (u v : ℝ) :
    sisOmega (sisWitnessRows u v) (linearResponse (sisWitnessRows u v) bS eS) =
      ![0,3,3,3+3*u,3+3*v] := by
  funext i
  fin_cases i <;> norm_num [sisOmega,linearResponse,bS,eS,sisWitnessRows,Fin.sum_univ_succ] <;> ring
private theorem rvals : rS (-1) (-1) = 2 ∧ rS 0 (-1) = 3 ∧ rS 0 0 = 4 := by
  norm_num [rS, calcR,sisRank, Finset.card_filter, Fin.sum_univ_succ]
private theorem sizes : sisSize 3 1 = 3 ∧ sisSize 3 (4/3) = 4 := by
  norm_num [sisSize]
private theorem transfer {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : Set Ω) (ha : MeasurableSet A) (hb : MeasurableSet B) (hab : A ⊆ B)
    (h : Audit.A10236s31.claim_1) : μ A ≤ μ B := by
  classical
  let f (ω : Ω) : ℝ := if ω ∈ A then -1 else 0
  let g (ω : Ω) : ℝ := if ω ∈ B then -1 else 0
  have mf : Measurable f := Measurable.ite ha measurable_const measurable_const
  have mg : Measurable g := Measurable.ite hb measurable_const measurable_const
  let X := fun ω => sisWitnessRows (f ω) (g ω)
  have mx : ∀ k i, Measurable (fun ω => X ω k i) := by
    intro k i
    fin_cases k <;> fin_cases i <;> first
      | exact measurable_const
      | exact mf
      | exact mg
      | exact (measurable_const (a:=(-1:ℝ))).sub mf
      | exact (measurable_const (a:=(-1:ℝ))).sub mg
  have ms (d : ℕ) : {ω | sisIncluded bS d (X ω) eS} = {ω | rS (f ω) (g ω) < d} := by
    ext ω
    exact test _ _ _
  obtain ⟨r2,r3,r4⟩ := rvals
  have pair : {ω | rS (f ω) (g ω) < 3} = A ∧ {ω | rS (f ω) (g ω) < 4} = B := by
    constructor <;> ext ω <;> by_cases i : ω ∈ A
    all_goals
      first
      | have j := hab i
        simp [f,g,i,j,r2]
      | by_cases j : ω ∈ B <;> simp [f,g,i,j,r3,r4]
  have m := h 3 5 bS 1 (4/3) (by decide) (by decide) le_rfl (by norm_num)
    (by rw [sizes.1,sizes.2]; decide) μ inferInstance X (fun _ => eS) mx (fun _ => measurable_const)
  rwa [sizes.1,sizes.2,ms,ms,pair.1,pair.2] at m
theorem solution : Audit.A10236.claim_31 ↔ Audit.A10236s31.claim_1 := by
  classical
  constructor
  · intro h n p β a b _ _ _ _ hd Ω m μ hμ X e _ _
    let r := fun ω => sisRank (sisOmega (X ω) (linearResponse (X ω) β (e ω)))
    let S := Finset.univ.filter (fun i => β i ≠ 0)
    have he (k : ℕ) : {ω | sisIncluded β k (X ω) (e ω)} = coverAt r S k := by
      ext ω
      simp [coverAt, S, r, sisIncluded, trueModel,sisModel,Set.subset_def]
    rw [he, he]
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp (h Ω μ p r S _ _ hd)
  · intro h Ω m μ hμ p r S a b hab
    let A := coverAt r S a
    let B := coverAt r S b
    have hin : A ⊆ B := fun ω hA i hi => lt_of_lt_of_le (hA i hi) hab
    let V := toMeasurable μ B
    have hv : MeasurableSet V := measurableSet_toMeasurable _ _
    have hsub : A ⊆ V := hin.trans (subset_toMeasurable μ B)
    have hh := transfer μ (toMeasurable μ A ∩ V) V
      ((measurableSet_toMeasurable _ _).inter hv) hv Set.inter_subset_right h
    rw [Measure.measure_toMeasurable_inter hv (measure_ne_top μ A),
      Set.inter_eq_self_of_subset_left hsub,show μ V = μ B from measure_toMeasurable B] at hh
    exact ENNReal.toReal_mono (measure_ne_top μ B) hh

end Sub.S10753

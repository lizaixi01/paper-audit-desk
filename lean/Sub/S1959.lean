import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Audit.A1640

set_option autoImplicit false

namespace Sub.S1959

open Audit.A1640

noncomputable def schubertWitness (i : Fin 3) : ℝ :=
  if i = 0 then 2 else 0

theorem solution : ¬ Audit.A1640.claim_4 := by
  classical
  intro printed
  let S : Finset (Fin 3) := {1, 2}
  have hcard : S.card = 2 := by decide +kernel
  have hpoly : schubertWitness ∈ matroidPolytope (schubertMatroid 3 S) := by
    rw [printed 3 S]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [schubertWitness]
    · norm_num [Fin.sum_univ_three, schubertWitness, hcard]
    · intro j
      have hj : j.val < 2 := by simpa only [hcard] using j.isLt
      change (j.val : ℝ) + 1 ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i ≤ S.orderEmbOfFin rfl j),
          schubertWitness i
      simp [Finset.sum_filter, Fin.sum_univ_three, schubertWitness, Fin.zero_le]
      exact_mod_cast (show j.val + 1 ≤ 2 by omega)
  let half : Set (Fin 3 → ℝ) := {x | x 0 ≤ 1}
  have hsub : {x : Fin 3 → ℝ |
      ∃ B : Finset (Fin 3), isBasis (schubertMatroid 3 S) B ∧ x = basisVec B} ⊆ half := by
    rintro x ⟨B, _, rfl⟩
    change basisVec B 0 ≤ 1
    unfold basisVec
    split <;> norm_num
  have hconv : Convex ℝ half := by
    intro x hx y hy a b ha hb hab
    change x 0 ≤ 1 at hx
    change y 0 ≤ 1 at hy
    change (a • x + b • y) 0 ≤ 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hle : schubertWitness 0 ≤ 1 := convexHull_min hsub hconv hpoly
  norm_num [schubertWitness] at hle

end Sub.S1959

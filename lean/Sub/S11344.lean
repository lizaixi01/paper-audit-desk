import Audit.A8979
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11344

open Audit.A8979 Polynomial

private theorem face_degree (n r : ℕ) : (pa_hDelta n r).natDegree ≤ n := by
  have h : natDegree (1 - X : ℤ[X]) ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hp (a : ℕ) : natDegree ((1 - X : ℤ[X]) ^ a) ≤ a := by
    simpa using natDegree_pow_le_of_le a h
  unfold pa_hDelta
  refine (natDegree_add_le _ _).trans (max_le (hp n) ?_)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' := Finset.mem_range.mp hi
  refine (natDegree_mul_le).trans ?_
  have hl : natDegree ((pa_faceCount n r (i+1) : ℤ[X]) * X^(i+1)) ≤ i + 1 :=
    natDegree_mul_le.trans (by simp)
  exact (Nat.add_le_add hl (hp (n-(i+1)))).trans (by omega)

private theorem collision_zero (n r : ℕ) :
    pa_wordCol n r 0 = n + 1 := by
  classical
  unfold pa_wordCol
  have h : (Finset.univ.filter fun i : Fin (n+2) =>
      if h : i.val + 1 < n + 2 then (0 : Fin (n+2) → Fin (r+1)) i =
        (0 : Fin (n+2) → Fin (r+1)) ⟨i.val+1,h⟩ else False) =
        Finset.univ.erase (pa_lastIdx n) := by
    ext i
    simp [pa_lastIdx, Fin.ext_iff]
    omega
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

private theorem word_coeff (n r : ℕ) (hr : 1 ≤ r) :
    0 < (pa_wordSum n r).coeff (n+1) := by
  classical
  have hw : (0 : Fin (n+2) → Fin (r+1)) ∈ pa_wordSet n r := by
    unfold pa_wordSet
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, fun _ => Nat.lt_of_succ_le hr⟩
  have ha : pa_wordAsc n r 0 = 0 := by simp [pa_wordAsc]
  unfold pa_wordSum
  rw [finsetSum_coeff]
  apply Finset.sum_pos'
  · intro w _
    rw [coeff_mul_X_pow']
    split
    · rw [coeff_one_add_X_pow]
      exact Int.natCast_nonneg _
    · exact le_rfl
  · refine ⟨0, hw, ?_⟩
    rw [ha, pow_zero, mul_one, collision_zero, coeff_one_add_X_pow]
    simp

private theorem unequal_by_degree (n r : ℕ) (hr : 1 ≤ r) :
    pa_hDelta n r ≠ pa_wordSum n r := by
  intro h
  have hz := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (face_degree n r))
  rw [h] at hz
  exact (word_coeff n r hr).ne' hz

theorem solution : ¬ Audit.A8979.claim_1 := by
  intro h
  exact unequal_by_degree 2 2 (by decide) (h 2 2 (by decide) (by decide)).1

end Sub.S11344

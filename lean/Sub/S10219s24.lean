import Mathlib
import Audit.A10219
import Audit.A10219s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s24

open Audit.A10219 Audit.A10219s24
open scoped Matrix.Norms.L2Operator

private theorem vector_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = vecNorm x.ofLp := by
  simp [EuclideanSpace.norm_eq, vecNorm, Real.norm_eq_abs, sq_abs]

private theorem spec_norm {m n : ℕ} (A : RMat m n) : Audit.A10219s24.spectralNorm A = ‖A‖ := by
  unfold Audit.A10219s24.spectralNorm
  rw [Matrix.l2_opNorm_def, ← ContinuousLinearMap.sSup_sphere_eq_norm]
  apply congrArg sSup
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_image, mem_sphere_zero_iff_norm, vector_norm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨WithLp.toLp 2 x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.ofLp, hx, rfl⟩

private theorem row_norm {m k : ℕ} (hm : 0 < m) (X : RMat m k) :
    cNorm X = rowSize X := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hr : Set.Nonempty (Set.range (rowE X)) := Set.range_nonempty _
  obtain ⟨i,hi⟩ := hr.csSup_mem (Set.finite_range _)
  unfold cNorm rowSize
  rw [← hi]
  have hub (j : Fin m) : rowNorm X j ≤ Real.sqrt (rowE X i) := by
    rw [hi]
    exact Real.sqrt_le_sqrt (le_csSup (Finite.bddAbove_range (rowE X)) (Set.mem_range_self j))
  apply le_antisymm
  · refine csSup_le ⟨_, i, rfl⟩ ?_
    rintro _ ⟨j,rfl⟩
    exact hub j
  · refine le_csSup ⟨Real.sqrt (rowE X i), ?_⟩ ⟨i,rfl⟩
    rintro _ ⟨j,rfl⟩
    exact hub j

private theorem cost_norm {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (B : RMat m n) :
    nu B = fNorm B := by
  unfold nu fNorm factorCosts
  apply congrArg sInf
  ext t
  constructor
  · rintro ⟨k, X, Y, he, ht⟩
    refine ⟨k, X, Y, ?_, ?_⟩
    · ext i j
      exact (he i j).symm
    · rwa [row_norm hm, row_norm hn] at ht
  · rintro ⟨k, X, Y, he, ht⟩
    refine ⟨k, X, Y, ?_, ?_⟩
    · intro i j
      rw [he]
      rfl
    · rwa [row_norm hm, row_norm hn]

theorem solution : Audit.A10219.claim_24 ↔ Audit.A10219s24.claim_1 := by
  constructor
  · intro h m n hm hn A B
    rw [spec_norm, spec_norm, cost_norm hm hn]
    exact h m n A B hm hn
  · intro h m n A B hm hn
    have t := h m n hm hn A B
    rw [spec_norm, spec_norm, cost_norm hm hn] at t
    exact t

end Sub.S10219s24

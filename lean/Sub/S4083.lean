import Mathlib
import Audit.A3464
import Audit.A3464s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4083

lemma norm_cv_eq_colL2Norm {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ‖Audit.A3464.cv W j‖ = Audit.A3464s1.colL2Norm W j := by
  rw [Audit.A3464s1.colL2Norm, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Audit.A3464.cv, Real.norm_eq_abs, sq_abs]

lemma l21_eq {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Audit.A3464.l21 W = Audit.A3464s1.l21Norm W := by
  unfold Audit.A3464.l21 Audit.A3464s1.l21Norm
  apply Finset.sum_congr rfl
  intro j _
  exact norm_cv_eq_colL2Norm W j

lemma fsq_eq_frob {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Audit.A3464.fsq W = Audit.A3464s1.frobeniusNormSq W := by
  unfold Audit.A3464.fsq Audit.A3464s1.frobeniusNormSq
  simp only [Audit.A3464.cv, EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm]

lemma obj_eq {m n : ℕ} (a : ℝ) (Q W : Matrix (Fin m) (Fin n) ℝ) :
    Audit.A3464.obj a Q W =
      a * Audit.A3464s1.l21Norm W + (1 / 2 : ℝ) * Audit.A3464s1.frobeniusNormSq (W - Q) := by
  rw [Audit.A3464.obj, l21_eq, fsq_eq_frob]

theorem solution : Audit.A3464.claim_1 ↔ Audit.A3464s1.claim_1 := by
  constructor
  · intro hA
    intro m n α Q hα Wstar hmin i
    have hmin' : ∀ W, Audit.A3464.obj α Q Wstar ≤ Audit.A3464.obj α Q W := by
      intro W
      rw [obj_eq, obj_eq]
      exact hmin W
    have hv := hA (m := m) (n := n) α hα Q Wstar hmin' i
    have hnorm := norm_cv_eq_colL2Norm Q i
    constructor
    · intro hi j
      have hlt : α < ‖Audit.A3464.cv Q i‖ := by rw [hnorm]; exact hi
      have hv' := hv
      rw [if_pos hlt] at hv'
      rw [hnorm] at hv'
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v j) hv'
      simpa [Audit.A3464.cv] using hcoord
    · intro hi j
      have hge : ¬ α < ‖Audit.A3464.cv Q i‖ := by rw [hnorm]; exact not_lt.mpr hi
      have hv' := hv
      rw [if_neg hge] at hv'
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v j) hv'
      simpa [Audit.A3464.cv] using hcoord
  · intro hB
    intro m n α hα Q Wstar hmin i
    have hmin' : ∀ W, α * Audit.A3464s1.l21Norm Wstar + (1 / 2 : ℝ) * Audit.A3464s1.frobeniusNormSq (Wstar - Q) ≤
        α * Audit.A3464s1.l21Norm W + (1 / 2 : ℝ) * Audit.A3464s1.frobeniusNormSq (W - Q) := by
      intro W
      rw [← obj_eq, ← obj_eq]
      exact hmin W
    have hBv := hB m n α Q hα Wstar hmin' i
    have hnorm := norm_cv_eq_colL2Norm Q i
    by_cases hlt : α < ‖Audit.A3464.cv Q i‖
    · rw [if_pos hlt, hnorm]
      ext j
      have hi : α < Audit.A3464s1.colL2Norm Q i := by rwa [← hnorm]
      have hcoord := hBv.1 hi j
      simpa [Audit.A3464.cv] using hcoord
    · rw [if_neg hlt]
      ext j
      have hle : Audit.A3464s1.colL2Norm Q i ≤ α := by
        rw [← hnorm]
        exact le_of_not_gt hlt
      have hcoord := hBv.2 hle j
      simpa [Audit.A3464.cv] using hcoord

end Sub.S4083

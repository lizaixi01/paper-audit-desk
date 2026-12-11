import Mathlib
import Audit.A2192
import Audit.A2192s15

set_option autoImplicit false

namespace Sub.S2192s15

lemma rho_singleton_one : Audit.A2192s15.rhoAAlphaPath 1 1 = 0 := by
  have hM : Audit.A2192s15.aAlphaPath 1 1 = 0 := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp [Audit.A2192s15.aAlphaPath, Audit.A2192s15.pathDeg,
      Audit.A2192s15.pathDegree, Matrix.diagonal_apply]
  unfold Audit.A2192s15.rhoAAlphaPath
  rw [hM]
  have hc :
      Matrix.charpoly
        (Matrix.map (0 : Matrix (Fin 1) (Fin 1) ℝ) fun x : ℝ => (x : ℂ)) =
        Polynomial.X := by
    simp [Matrix.charpoly_zero]
  rw [hc]
  simp

lemma refute_s15_claim_1 : ¬ Audit.A2192s15.claim_1 := by
  intro h
  have hiff := (h 1 1 (by norm_num) (by norm_num) (by norm_num)).2.2
  have hα : (1 : ℝ) = 1 / 2 := hiff.mp (by
    rw [rho_singleton_one]
    norm_num [Real.cos_pi, Real.cos_pi_div_two])
  norm_num at hα

theorem solution : Audit.A2192.claim_15 ↔ Audit.A2192s15.claim_1 := by
  constructor
  · intro h
    exact (Audit.A2192.refute_claim_15 h).elim
  · intro h
    exact (refute_s15_claim_1 h).elim

end Sub.S2192s15

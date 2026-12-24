import Mathlib
import Audit.A8423

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9651

lemma aux634_cycleH3 (e : Fin 3 → Fin 3) :
    Audit.A8423.cycleH 3 e =
      !![0, Audit.A8423.edgeVal (e 0), star (Audit.A8423.edgeVal (e 2));
        star (Audit.A8423.edgeVal (e 0)), 0, Audit.A8423.edgeVal (e 1);
        Audit.A8423.edgeVal (e 2), star (Audit.A8423.edgeVal (e 1)), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Audit.A8423.cycleH, Matrix.of_apply]

lemma aux634_det_cycleH3 (e : Fin 3 → Fin 3) :
    (Audit.A8423.cycleH 3 e).det =
      Audit.A8423.edgeVal (e 0) * Audit.A8423.edgeVal (e 1) *
          Audit.A8423.edgeVal (e 2) +
        star (Audit.A8423.edgeVal (e 0)) * star (Audit.A8423.edgeVal (e 1)) *
          star (Audit.A8423.edgeVal (e 2)) := by
  rw [aux634_cycleH3, Matrix.det_fin_three]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma aux634_coeff0 (e : Fin 3 → Fin 3) :
    (Audit.A8423.cycleH 3 e).charpoly.coeff 0 =
      -((Audit.A8423.cycleH 3 e).det) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.charpoly]
  have h := RingHom.map_det (Polynomial.evalRingHom (0 : ℂ))
    (Audit.A8423.cycleH 3 e).charmatrix
  simp [Matrix.charmatrix, Matrix.map_sub, Matrix.map_map, Function.comp_def, Matrix.det_neg] at h
  norm_num at h
  exact h

theorem refute_claim_1 : ¬ Audit.A8423.claim_1 := by
  intro h
  obtain h | h | ⟨heven, -⟩ | ⟨-, h⟩ :=
    h 3 (by norm_num) (Audit.A8423.patCtp 3)
  · have h0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
    rw [aux634_coeff0, aux634_coeff0, aux634_det_cycleH3,
      aux634_det_cycleH3] at h0
    norm_num [Audit.A8423.patCtp, Audit.A8423.patCn, Audit.A8423.edgeVal,
      Complex.ext_iff] at h0
  · have h0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
    rw [aux634_coeff0, aux634_coeff0, aux634_det_cycleH3,
      aux634_det_cycleH3] at h0
    norm_num [Audit.A8423.patCtp, Audit.A8423.patCt, Audit.A8423.edgeVal,
      Complex.ext_iff] at h0
  · exact absurd heven (by decide)
  · have h0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
    rw [aux634_coeff0, aux634_coeff0, aux634_det_cycleH3,
      aux634_det_cycleH3] at h0
    norm_num [Audit.A8423.patCtp, Audit.A8423.patCtpp, Audit.A8423.edgeVal,
      Complex.ext_iff] at h0

end Sub.S9651

import Mathlib
import Audit.A10234
import Audit.A10234s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s21

private lemma cd_eq_c (d : ℕ) : Audit.A10234.cd d = Audit.A10234s21.c d := by
  unfold Audit.A10234.cd Audit.A10234s21.c
  rw [add_comm (1 : ℝ) (d : ℝ)]

private lemma norm_eq_euclidNorm {d : ℕ} (x : Audit.A10234.Vec d) :
    ‖x‖ = Audit.A10234s21.euclidNorm d x.ofLp := by
  rw [EuclideanSpace.norm_eq]
  unfold Audit.A10234s21.euclidNorm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_scalarProduct {d : ℕ} (x t : Audit.A10234.Vec d) :
    inner ℝ x t = Audit.A10234s21.scalarProduct d t.ofLp x.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold Audit.A10234s21.scalarProduct dotProduct
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

private lemma onePV_eq_restrictedIntegral {d : ℕ} (x : Audit.A10234.Vec d) (e : ℝ) :
    Audit.A10234.onePV x e =
      Audit.A10234s21.restrictedIntegral d e
        (fun t : Fin d → ℝ =>
          (1 - Complex.exp (Complex.I * (Audit.A10234s21.scalarProduct d t x.ofLp : ℂ))) /
            ((Audit.A10234s21.euclidNorm d t : ℝ) : ℂ) ^ (d + 1)) := by
  unfold Audit.A10234.onePV Audit.A10234s21.restrictedIntegral
  have hmp : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm MeasureTheory.volume MeasureTheory.volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hmeas_shell : MeasurableSet (Audit.A10234.shell d e) := by
    unfold Audit.A10234.shell
    exact (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  rw [← MeasureTheory.integral_indicator hmeas_shell]
  have heq :
      (Set.indicator (Audit.A10234.shell d e) (Audit.A10234.kernel x)) =
      (fun t : Audit.A10234.Vec d =>
        Set.indicator (Audit.A10234s21.annulus d e)
          (fun u : Fin d → ℝ =>
            (1 - Complex.exp (Complex.I * (Audit.A10234s21.scalarProduct d u x.ofLp : ℂ))) /
              ((Audit.A10234s21.euclidNorm d u : ℝ) : ℂ) ^ (d + 1))
          ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm t)) := by
    ext t
    have hmem : t ∈ Audit.A10234.shell d e ↔
        ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm t) ∈ Audit.A10234s21.annulus d e := by
      simp [Audit.A10234.shell, Audit.A10234s21.annulus, norm_eq_euclidNorm, one_div]
    by_cases ht : t ∈ Audit.A10234.shell d e
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mp ht)]
      unfold Audit.A10234.kernel Audit.A10234.ph Audit.A10234.invK
      change (1 - Complex.exp (Complex.I * (inner ℝ x t : ℂ))) *
          ((1 / ‖t‖ ^ ((d : ℝ) + 1) : ℝ) : ℂ) = _
      have hrp : ‖t‖ ^ ((d : ℝ) + 1) = ‖t‖ ^ (d + 1) := by
        rw [show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [hrp, inner_eq_scalarProduct, norm_eq_euclidNorm]
      push_cast
      change (1 - Complex.exp (Complex.I * (Audit.A10234s21.scalarProduct d t.ofLp x.ofLp : ℂ))) *
          (1 / ((Audit.A10234s21.euclidNorm d t.ofLp : ℝ) : ℂ) ^ (d + 1)) =
        (1 - Complex.exp (Complex.I * (Audit.A10234s21.scalarProduct d t.ofLp x.ofLp : ℂ))) /
          ((Audit.A10234s21.euclidNorm d t.ofLp : ℝ) : ℂ) ^ (d + 1)
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hmem.mpr ht)]
  rw [heq]
  exact hmp.integral_comp' _

theorem solution : Audit.A10234.claim_21 ↔ Audit.A10234s21.claim_1 := by
  constructor
  · intro h p q hp hq
    constructor
    · intro X
      let X' : Audit.A10234.Vec p := WithLp.toLp 2 X
      have h1 := (h p q hp hq X' 0).1
      unfold Audit.A10234s21.pvLimit
      have hfn : Audit.A10234.onePV X' =
          fun ε => Audit.A10234s21.restrictedIntegral p ε
            (fun t => (1 - Complex.exp (Complex.I * (Audit.A10234s21.scalarProduct p t X : ℂ))) /
              ((Audit.A10234s21.euclidNorm p t : ℝ) : ℂ) ^ (p + 1)) := by
        ext ε; exact onePV_eq_restrictedIntegral X' ε
      rw [hfn, cd_eq_c, norm_eq_euclidNorm] at h1
      exact h1
    · intro Y
      let Y' : Audit.A10234.Vec q := WithLp.toLp 2 Y
      have h2 := (h p q hp hq 0 Y').2
      unfold Audit.A10234s21.pvLimit
      have hfn : Audit.A10234.onePV Y' =
          fun ε => Audit.A10234s21.restrictedIntegral q ε
            (fun s => (1 - Complex.exp (Complex.I * (Audit.A10234s21.scalarProduct q s Y : ℂ))) /
              ((Audit.A10234s21.euclidNorm q s : ℝ) : ℂ) ^ (q + 1)) := by
        ext ε; exact onePV_eq_restrictedIntegral Y' ε
      rw [hfn, cd_eq_c, norm_eq_euclidNorm] at h2
      exact h2
  · intro h p q hp hq X Y
    constructor
    · have h1 := (h p q hp hq).1 X.ofLp
      unfold Audit.A10234s21.pvLimit at h1
      have hfn : Audit.A10234.onePV X =
          fun ε => Audit.A10234s21.restrictedIntegral p ε
            (fun t => (1 - Complex.exp (Complex.I * (Audit.A10234s21.scalarProduct p t X.ofLp : ℂ))) /
              ((Audit.A10234s21.euclidNorm p t : ℝ) : ℂ) ^ (p + 1)) := by
        ext ε; exact onePV_eq_restrictedIntegral X ε
      rw [hfn, cd_eq_c, norm_eq_euclidNorm]
      exact h1
    · have h2 := (h p q hp hq).2 Y.ofLp
      unfold Audit.A10234s21.pvLimit at h2
      have hfn : Audit.A10234.onePV Y =
          fun ε => Audit.A10234s21.restrictedIntegral q ε
            (fun s => (1 - Complex.exp (Complex.I * (Audit.A10234s21.scalarProduct q s Y.ofLp : ℂ))) /
              ((Audit.A10234s21.euclidNorm q s : ℝ) : ℂ) ^ (q + 1)) := by
        ext ε; exact onePV_eq_restrictedIntegral Y ε
      rw [hfn, cd_eq_c, norm_eq_euclidNorm]
      exact h2

end Sub.S10234s21

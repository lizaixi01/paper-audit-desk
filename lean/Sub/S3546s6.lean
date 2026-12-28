import Mathlib
import Audit.A3546
import Audit.A3546s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3546s6

open Audit.A3546 Audit.A3546s6 MeasureTheory Set
open scoped ENNReal

private abbrev U (k : ℕ) := Fin k → ℝ
private noncomputable def logs {k} (x : U k) : U k := fun i => Real.log (x i)
private noncomputable def exps {k} (x : U k) : U k := fun i => Real.exp (x i)
private noncomputable def diag {k} (x : U k) : U k →L[ℝ] U k :=
  ContinuousLinearMap.pi (fun i => (x i)⁻¹ • (ContinuousLinearMap.proj i : U k →L[ℝ] ℝ))

private theorem diagDet {k} (x : U k) : (diag x).det = ∏ i, (x i)⁻¹ := by
  change LinearMap.det (diag x).toLinearMap = _
  rw [← LinearMap.det_toMatrix']
  have e : LinearMap.toMatrix' (diag x).toLinearMap = Matrix.diagonal (fun i => (x i)⁻¹) := by
    ext i j
    by_cases h : i = j <;> simp [diag,LinearMap.toMatrix'_apply,Matrix.diagonal_apply,Pi.single_apply,h]
  rw [e, Matrix.det_diagonal]

private theorem coordMeasure (k) :
    haarProd k = (volume.restrict (posSet k)).withDensity
      (fun x : U k => ENNReal.ofReal |∏ i, (x i)⁻¹|) := by
  have mapEq : haarProd k = Measure.map (exps (k := k)) volume := by
    haveI : SigmaFinite (Measure.map Real.exp volume) := sigmaFinite_haarPos
    have eq := Measure.pi_map_pi (μ := fun _ : Fin k => (volume : Measure ℝ))
      (f := fun _ : Fin k => Real.exp) (fun _ => Real.continuous_exp.measurable.aemeasurable)
    exact eq.symm
  have me : Measurable (exps (k := k)) := by unfold exps; fun_prop
  have pos : MeasurableSet (posSet k) := by
    have eq : posSet k = ⋂ i : Fin k, (fun x : U k => x i) ⁻¹' Ioi (0:ℝ) := by
      ext x; simp [posSet]
    rw [eq]
    exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) measurableSet_Ioi)
  ext s hs
  rw [mapEq,Measure.map_apply me hs, withDensity_apply _ hs,Measure.restrict_restrict hs]
  have left (x : U k) (hx : x ∈ posSet k) : exps (logs x) = x :=
    funext fun i => Real.exp_log (hx i)
  have image : exps ⁻¹' s = logs '' (s ∩ posSet k) := by
    ext x
    constructor
    · intro h
      exact ⟨exps x,⟨h,fun _ => Real.exp_pos _⟩,funext fun i => Real.log_exp _⟩
    · rintro ⟨y,⟨hy,py⟩,rfl⟩
      exact show exps (logs y) ∈ s from (left y py).symm ▸ hy
  have inj : InjOn logs (s ∩ posSet k) := by
    intro x hx y hy h
    exact (left x hx.2).symm.trans ((congrArg exps h).trans (left y hy.2))
  have der (x) (hx : x ∈ s ∩ posSet k) : HasFDerivWithinAt logs (diag x) (s ∩ posSet k) x := by
    apply HasFDerivAt.hasFDerivWithinAt
    unfold logs diag
    apply hasFDerivAt_pi.mpr
    intro i
    exact (Real.hasDerivAt_log (hx.2 i).ne').comp_hasFDerivAt x
      (ContinuousLinearMap.proj i : U k →L[ℝ] ℝ).hasFDerivAt
  rw [image,← lintegral_abs_det_fderiv_eq_addHaar_image volume (hs.inter pos) der inj]
  simp only [diagDet]

private theorem changeBase {k} (f : U k → ℝ) (hf : Measurable f) :
    (haarProd k).withDensity (fun x => ENNReal.ofReal (f x)) =
      (volume.restrict (posSet k)).withDensity
        (fun x => ENNReal.ofReal (f x * ∏ i, (x i)⁻¹)) := by
  have pos : MeasurableSet (posSet k) := by
    have eq : posSet k = ⋂ i : Fin k, (fun x : U k => x i) ⁻¹' Ioi (0:ℝ) := by
      ext x; simp [posSet]
    rw [eq]
    exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) measurableSet_Ioi)
  have h : Measurable (fun x : U k => ENNReal.ofReal |∏ i, (x i)⁻¹|) := by fun_prop
  rw [coordMeasure,← withDensity_mul _ h hf.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem pos] with x hx
  have le : 0 ≤ ∏ i, (x i)⁻¹ := Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hx i).le
  simp only [Pi.mul_apply,abs_of_nonneg le,ENNReal.ofReal_mul' le,mul_comm]

private theorem eqP (k) (γ y : U k) : Pker k γ y = pKer k γ y := by
  have h : Measurable (PkerDensity k γ y) := by unfold PkerDensity;fun_prop
  unfold Pker pKer
  rw [changeBase _ h]
  congr 1
  funext x
  simp only [PkerDensity,Finset.prod_mul_distrib,neg_div,mul_assoc]

private theorem eqLa (n) (hn : 2 ≤ n) (θ y : U n) : Laker n θ y = lambdaKer n hn θ y := by
  have h : Measurable (LakerDensity n θ y) := by
    unfold LakerDensity
    simp only [dif_pos (show 0 < n by omega)]
    fun_prop
  unfold Laker lambdaKer
  rw [changeBase _ h]
  simp only [LakerDensity,dif_pos (show 0 < n by omega)]

private theorem oneBase (f : ℝ → ℝ) (hf : Measurable f) :
    haarPos.withDensity (fun x => ENNReal.ofReal (f x)) =
    (volume.restrict (Ioi (0:ℝ))).withDensity (fun x => ENNReal.ofReal (f x * x⁻¹)) := by
  have eq : haarPos = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun x => ENNReal.ofReal x⁻¹) := by
    ext s hs
    have eqSet : Real.exp ⁻¹' s = Real.log '' (s ∩ Ioi (0:ℝ)) := by
      ext x
      constructor
      · exact fun h => ⟨_,⟨h,Real.exp_pos x⟩,Real.log_exp x⟩
      · rintro ⟨y,⟨hy,py⟩,rfl⟩
        exact show Real.exp (Real.log y) ∈ s from (Real.exp_log py).symm ▸ hy
    rw [haarPos,Measure.map_apply Real.continuous_exp.measurable hs,eqSet,withDensity_apply _ hs,
      Measure.restrict_restrict hs]
    exact (lintegral_deriv_eq_volume_image_of_monotoneOn (hs.inter (measurableSet_Ioi (a := (0:ℝ))))
      (fun x hx => (Real.hasDerivAt_log (show 0 < x from hx.2).ne').hasDerivWithinAt)
      (Real.strictMonoOn_log.monotoneOn.mono inter_subset_right)).symm
  have h : Measurable (fun x : ℝ => ENNReal.ofReal x⁻¹) := by fun_prop
  rw [eq,← withDensity_mul _ h hf.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have le := inv_nonneg.mpr (show 0 < t from ht).le
  simp only [Pi.mul_apply,ENNReal.ofReal_mul' le,mul_comm]

private theorem eqL (n) (hn : 2 ≤ n) (g : ℝ) (x : U (n-1)) (y : U n) (t : U (n-1)) :
    Lker n g x y t = lKer n hn g x y t := by
  let f (r : ℝ) := (Real.Gamma g)⁻¹ *
    ((y ⟨0,by omega⟩ + t ⟨0,by omega⟩) / r) ^ g *
    Real.exp (-((y ⟨0,by omega⟩ + t ⟨0,by omega⟩) / r))
  have hf : Measurable f := by unfold f;fun_prop
  have b := oneBase f hf
  unfold f at b
  unfold Lker lKer
  simp only [dif_pos hn,neg_div]
  rw [b]
  apply congrArg (fun F => Measure.map F _)
  funext r j
  unfold LkerMap
  by_cases h : j.val = 0
  · simp [h]
  by_cases mid : j.val+1 < n
  · simp [h,mid,show j.val < n-1 by omega]
  have last : j = ⟨n-1,by omega⟩ := Fin.ext (by simp;omega)
  rw [dif_neg h,dif_neg mid,dif_neg h,dif_neg (show ¬ j.val < n-1 by omega)]
  have e : (⟨j.val-1,by omega⟩ : Fin (n-1)) = ⟨n-2,by omega⟩ := Fin.ext (by simp;omega)
  have e' : (⟨j.val-1,by omega⟩ : Fin n) = ⟨n-2,by omega⟩ := Fin.ext (by simp;omega)
  rw [e,e',congrArg y last]

private theorem eqR (n) (hn : 2 ≤ n) (γ : U n) (x : U (n-1)) (y : U n) :
    Rker n γ (x,y) = rKer n hn γ x y := by
  unfold Rker rKer
  simp only [dif_pos hn,eqP,eqL n hn]

theorem solution : Audit.A3546.claim_6 ↔ Audit.A3546s6.claim_1 := by
  constructor
  · intro H n hn θ t p k pos y hy
    have a := H n hn t θ p k pos y hy
    simp only [eqP,eqLa n hn,eqR n hn] at a
    exact a
  · intro H n hn t θ p k pos y hy
    simp only [eqP,eqLa n hn,eqR n hn]
    exact H n hn θ t p k pos y hy

end Sub.S3546s6

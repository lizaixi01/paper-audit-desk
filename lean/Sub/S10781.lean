import Audit.A3728
import Audit.A3728s27
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Module

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10781

open Audit.A3728 Audit.A3728s27
open scoped InnerProductSpace ContDiff
private theorem proxGradient {d : ℕ} (F : ClientVector d → ℝ)
    (df : Differentiable ℝ F) (μ : ℝ) (z x : ClientVector d) :
    gradient (proxObj d F μ z) x = gradient F x + μ • (x-z) := by
  have hd : fedGradient F (gradient F) := fun y => (df y).hasGradientAt.hasFDerivAt
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  exact fedProxDerivative F _ hd μ z x

private theorem hessian_grad {d : ℕ} (F : ClientVector d → ℝ) (k : ℝ)
    (diff : ContDiff ℝ 2 F) (lower : HessianLowerBound d F k) :
    fedLowerHessian (gradient F) k := by
  intro x
  let T := (InnerProductSpace.toDual ℝ (ClientVector d)).symm
  have H : Differentiable ℝ (fderiv ℝ F) :=
    (diff.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)
  refine ⟨T.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ F) x),
    T.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x (H x).hasFDerivAt,?_⟩
  intro v
  change -k * ‖v‖^2 ≤ ⟪v,T ((fderiv ℝ (fderiv ℝ F) x) v)⟫_ℝ
  rw [real_inner_comm]
  let R := InnerProductSpace.toDual ℝ (ClientVector d)
  change -k * ‖v‖^2 ≤ R (R.symm ((fderiv ℝ (fderiv ℝ F) x) v)) v
  rw [R.apply_symm_apply]
  exact lower x v

private noncomputable def witnessF {d : ℕ} (a x : ClientVector d) : ℝ :=
  (InnerProductSpace.toDual ℝ _ a) x + (-1:ℝ) / 2 * ‖x - 0‖ ^ 2

private theorem witness_smooth {d : ℕ} (a : ClientVector d) :
    ContDiff ℝ 2 (witnessF a) := by
  unfold witnessF
  exact (InnerProductSpace.toDual ℝ _ a).contDiff.add
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))

private theorem witness_gradient {d : ℕ} (a x : ClientVector d) :
    gradient (witnessF a) x = a - x := by
  have dh : fedGradient (fun y => (InnerProductSpace.toDual ℝ _ a) y) (fun _ => a) :=
    fun _ => (InnerProductSpace.toDual ℝ _ a).hasFDerivAt
  have h := fedProxDerivative _ _ dh (-1) 0 x
  change HasFDerivAt (witnessF a) (innerSL ℝ (a + (-1:ℝ) • (x-0))) x at h
  simp only [sub_zero,neg_one_smul,← sub_eq_add_neg] at h
  exact (hasGradientAt_iff_hasFDerivAt.mpr h).gradient

private theorem witness_lower {d : ℕ} (a : ClientVector d) :
    HessianLowerBound d (witnessF a) 1 := by
  let R := InnerProductSpace.toDual ℝ (ClientVector d)
  have de : fderiv ℝ (witnessF a) = fun y => R (a-y) := by
    funext y
    rw [← witness_gradient]
    exact ((R.apply_symm_apply _) : R (R.symm _) = _).symm
  intro x v
  rw [de]
  have hh : HasFDerivAt (fun y => R (a-y))
      (R.toContinuousLinearEquiv.toContinuousLinearMap.comp (-(ContinuousLinearMap.id ℝ _))) x :=
    R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_sub a)
  rw [hh.fderiv]
  change -(1:ℝ)*‖v‖^2 ≤ R (-v) v
  rw [map_neg]
  change -(1:ℝ)*‖v‖^2 ≤ -⟪v,v⟫_ℝ
  simp

private theorem witness_lip {d : ℕ} (a : ClientVector d) :
    LipschitzSmooth d (witnessF a) 1 := by
  intro x y
  rw [witness_gradient,witness_gradient,sub_sub_sub_cancel_left,norm_sub_rev,one_mul]

theorem solution : Audit.A3728.claim_27 ↔ Audit.A3728s27.claim_1 := by
  constructor
  · intro h d N F L m μ γ w _ hm hF _ hess t k x good
    have df := (hF k).differentiable (by norm_num)
    refine h d (gradient (F k)) μ m γ (w t) x (hessian_grad _ _ (hF k) (hess k)) hm ?_
    simpa only [gammaInexact,proxGradient _ df, fedInexact,fedProxGrad] using good
  · intro h d g μ m γ z w lower hm hi
    let r := fedProxGrad g μ z w
    let a := g z
    have df := (witness_smooth a).differentiable (by norm_num)
    have hi' : gammaInexact d (witnessF a) 2 γ 0 (r-a) := by
      refine ⟨hi.1,hi.2.1,?_⟩
      have eq : (a-(r-a)) + (2:ℝ) • (r-a) = r := by module
      rw [proxGradient _ df,proxGradient _ df,witness_gradient,witness_gradient,sub_zero,eq]
      simpa only [a,r,sub_zero,sub_self,smul_zero,add_zero,fedProxGrad] using hi.2.2
    have hv := h d 1 (fun _ => witnessF a) 1 1 2 γ (fun _ => 0)
      one_pos (by norm_num [barMu]) (fun _ => witness_smooth a)
      (fun _ => witness_lip a) (fun _ => witness_lower a) 0 0 (r-a) hi'
    have ub : ‖r-a‖ ≤ (1+γ)*‖g z‖ := by
      rw [sub_zero,witness_gradient,sub_zero] at hv
      norm_num [barMu] at hv
      exact hv
    have hd := fedStrongDistance hm (fedProxMonotone (μ:=μ) lower z) z w
    rw [fedProxGradBase] at hd
    exact hd.trans ((div_le_div_of_nonneg_right ub hm.le).trans_eq (div_mul_eq_mul_div _ _ _).symm)

end Sub.S10781

import Audit.A3728
import Audit.A3728s26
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
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10783

open Audit.A3728 Audit.A3728s26
open scoped InnerProductSpace
private theorem radial {d : ℕ} {m : ℝ} (pos : 0 < m) (v r : ClientVector d)
    (sec : m * ‖v‖^2 ≤ ⟪v,r⟫_ℝ) :
    ∃ α : ℝ, m ≤ α ∧ ‖α • v‖ ≤ ‖r‖ := by
  by_cases h : v = 0
  · exact ⟨m,le_rfl,by simp [h]⟩
  have hv := norm_pos_iff.mpr h
  let α := ⟪v,r⟫_ℝ / ‖v‖^2
  have ha : m ≤ α := (le_div_iff₀ (by positivity)).mpr sec
  refine ⟨α,ha,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pos.trans_le ha)]
  apply le_of_mul_le_mul_right _ hv
  calc
    _ = ⟪v,r⟫_ℝ := by unfold α; field_simp
    _ ≤ _ := by rw [mul_comm ‖r‖]; exact real_inner_le_norm v r

private theorem lower_model (h : Audit.A3728.claim_26)
    {d : ℕ} (m γ : ℝ) (a v : ClientVector d) (hm : 0 < m)
    (hc : 0 ≤ γ) (hc' : γ ≤ 1) (α : ℝ) (ha : m ≤ α) (ineq : ‖α • v‖ ≤ γ * ‖a‖) :
    ‖v‖ ≤ γ / m * ‖a‖ := by
  let z := (1/α) • a
  have hap := hm.trans_le ha
  have hz : α • z = a := by simp [z,smul_smul,hap.ne']
  have low : fedLowerHessian (fun _ : ClientVector d => a) (α-m) := by
    intro x
    refine ⟨0,hasFDerivAt_const _ _,fun y => ?_⟩
    change -(α-m) * ‖y‖^2 ≤ ⟪y,(0:ClientVector d)⟫_ℝ
    rw [inner_zero_right]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have grad (u : ClientVector d) : fedProxGrad (fun _ => a) α z u = α • u := by
    simp only [fedProxGrad,smul_sub,hz]
    abel
  have hi : fedInexact (fun _ => a) α γ z v := by
    refine ⟨hc,hc',?_⟩
    rw [grad,grad,hz]
    exact ineq
  have res := (h d (fun _ => a) α (α-m) γ z v 0 low (by linarith) hi
    (by rw [grad,smul_zero])).1
  simpa only [sub_sub_cancel,zero_sub,norm_neg] using res

private theorem fderiv_to_vec {d : ℕ} (F : ClientVector d → ℝ) (x : ClientVector d) :
    fderiv ℝ F x = InnerProductSpace.toDual ℝ _ (gradient F x) :=
  ((InnerProductSpace.toDual ℝ _).apply_symm_apply _).symm

private theorem from_strong (h : Audit.A3728.claim_26) : Audit.A3728s26.claim_1 := by
  intro d N F k μ l γ z w u _ hm low opt hi
  let g := gradient (F k)
  let R := InnerProductSpace.toDual ℝ (ClientVector d)
  have fg : fedGradient (F k) g := fun x => (low.1 x).hasGradientAt.hasFDerivAt
  have hp (x : ClientVector d) : fderiv ℝ (proximalObjective (F k) μ z) x =
      R (fedProxGrad g μ z x) := (fedProxDerivative _ _ fg μ z x).fderiv
  have minp : IsLocalMin (proximalObjective (F k) μ z) u :=
    Filter.Eventually.of_forall opt
  have hu : fedProxGrad g μ z u = 0 := by
    apply R.injective
    rw [← hp,minp.fderiv_eq_zero,map_zero]
  have sec : (μ-l)*‖w-u‖^2 ≤ ⟪w-u,fedProxGrad g μ z w⟫_ℝ := by
    have ht := low.2 w u
    rw [fderiv_to_vec _ w,fderiv_to_vec _ u] at ht
    change -l * ‖w-u‖^2 ≤ ⟪g w,w-u⟫_ℝ - ⟪g u,w-u⟫_ℝ at ht
    have eq : fedProxGrad g μ z w = g w-g u + μ • (w-u) := by
      rw [← sub_zero (fedProxGrad g μ z w),← hu]
      simp only [fedProxGrad,smul_sub]
      abel
    rw [eq,real_inner_comm,inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith
  obtain ⟨α,ha,hr⟩ := radial hm _ _ sec
  have hb := hi.2.2
  rw [hp,hp,fedProxGradBase,R.norm_map,R.norm_map] at hb
  rw [norm_sub_rev, fderiv_to_vec (F k) z,LinearIsometryEquiv.norm_map]
  exact lower_model h (μ-l) γ (g z) (w-u) hm hi.1 hi.2.1 α ha (hr.trans hb)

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

private theorem upper_model (h : Audit.A3728s26.claim_1)
    {d : ℕ} (m γ : ℝ) (a v : ClientVector d) (hm : 0 < m)
    (hc : 0 ≤ γ) (hc' : γ ≤ 1) (α : ℝ) (ha : m ≤ α) (ineq : ‖α • v‖ ≤ γ * ‖a‖) :
    ‖v‖ ≤ γ / m * ‖a‖ := by
  let z := (1/α) • a
  let b := a+z
  let F := witnessF b
  let R := InnerProductSpace.toDual ℝ (ClientVector d)
  have hap := hm.trans_le ha
  have hz : α • z = a := by simp [z,smul_smul,hap.ne']
  have hb : b = (α+1) • z := by rw [add_smul,one_smul,hz]
  have df : Differentiable ℝ F := (witness_smooth b).differentiable (by norm_num)
  have deriv (x : ClientVector d) : fderiv ℝ F x = R (b-x) := by
    rw [fderiv_to_vec]
    exact congrArg R (witness_gradient _ _)
  have low : HessianLowerBound (α+1-m) F := by
    refine ⟨df,fun x y => ?_⟩
    rw [deriv,deriv,← ContinuousLinearMap.sub_apply,← map_sub,sub_sub_sub_cancel_left]
    rw [show y-x = -(x-y) by abel,map_neg]
    change _ ≤ -⟪x-y,x-y⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg ‖x-y‖)]
  have fg : fedGradient F (gradient F) := fun x => (df x).hasGradientAt.hasFDerivAt
  have hprox (x : ClientVector d) :
      fderiv ℝ (proximalObjective F (α+1) z) x = R (α • x) := by
    have e : fedProxGrad (gradient F) (α+1) z x = α • x := by
      unfold fedProxGrad F
      rw [witness_gradient,hb]
      module
    rw [← e]
    exact (fedProxDerivative F _ fg (α+1) z x).fderiv
  have opt : IsExactMinimizer (proximalObjective F (α+1) z) 0 := by
    intro x
    unfold proximalObjective F witnessF
    simp only [hb,sub_zero,zero_sub,norm_neg,norm_zero,map_zero]
    have hi : InnerProductSpace.toDual ℝ _ ((α+1) • z) x = (α+1)*⟪x,z⟫_ℝ := by
      change ⟪(α+1) • z,x⟫_ℝ = _
      rw [real_inner_smul_left,real_inner_comm]
    rw [hi,norm_sub_sq_real]
    nlinarith [mul_nonneg hap.le (sq_nonneg ‖x‖)]
  have hi : IsGammaInexact F (α+1) γ z v := by
    refine ⟨hc,hc',?_⟩
    rw [hprox,hprox,hz,R.norm_map,R.norm_map]
    exact ineq
  have bound := h (d:=d) (N:=1) (fun _ => F) 0 (α+1) (α+1-m) γ z v 0
    (by linarith) (by linarith) low opt hi
  rw [deriv,R.norm_map,show b-z = a from add_sub_cancel_right _ _,zero_sub,norm_neg,
    sub_sub_cancel] at bound
  exact bound

theorem solution : Audit.A3728.claim_26 ↔ Audit.A3728s26.claim_1 := by
  refine ⟨from_strong,?_⟩
  intro h d g μ l γ z w u low hm hi root
  have transfer (x : ClientVector d) (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
      (hh : ‖fedProxGrad g μ z x‖ ≤ c * ‖g z‖) :
      ‖u-x‖ ≤ c / (μ-l) * ‖g z‖ := by
    have sec := fedProxMonotone (μ:=μ) low z u x
    rw [root,sub_zero] at sec
    obtain ⟨α,ha,hs⟩ := radial hm _ _ sec
    rw [norm_sub_rev]
    exact upper_model h (μ-l) c (g z) (x-u) hm hc hc' α ha (hs.trans hh)
  exact ⟨transfer w γ hi.1 hi.2.1 (by simpa only [fedProxGradBase] using hi.2.2),
    transfer z 1 zero_le_one le_rfl (by simp only [fedProxGradBase,one_mul,le_refl])⟩

end Sub.S10783

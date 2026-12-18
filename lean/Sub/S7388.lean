import Mathlib
import Audit.A3728

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7388

open Audit.A3728
open scoped BigOperators RealInnerProductSpace InnerProductSpace

theorem solution : Audit.A3728.claim_30 := by
  intro N d p F g L Lm μ γ B w u hF hS hH hL hLm hμ hγ hB hi hb
  have hpos : 0 < μ := by linarith
  let c := fedMean p (fun i => g i w)
  let y := fedMean p u
  let e := fun i => fedProxGrad (g i) μ w (u i)
  let M := fedMean p (fun i => g i (u i) - g i w - e i)
  change fedGlobal p F y ≤ fedGlobal p F w + ⟪c,y-w⟫_ℝ + L/2*‖y-w‖^2 ∧
    fedGlobal p F w + ⟪c,y-w⟫_ℝ + L/2*‖y-w‖^2 ≤
      fedGlobal p F w - 1/μ*‖c‖^2 - 1/μ*⟪c,M⟫_ℝ + L*(1+γ)^2*B^2/(2*(μ-Lm)^2)*‖c‖^2 ∧
    fedGlobal p F w - 1/μ*‖c‖^2 - 1/μ*⟪c,M⟫_ℝ + L*(1+γ)^2*B^2/(2*(μ-Lm)^2)*‖c‖^2 ≤
      fedGlobal p F w - fedRhoBase L Lm μ γ B * ‖c‖^2
  have globalSmooth : fedGradSmooth (fun z => fedMean p (fun i => g i z)) L := by
    refine ⟨hL,?_⟩
    intro v x
    rw [← fedMeanSub]
    apply (fedMeanNorm p _).trans
    have hz := fedExpectMono p (fun i => (hS i).2 v x)
    rw [fedExpectConst] at hz
    exact hz
  have h1 : fedGlobal p F y ≤ fedGlobal p F w + ⟪c,y-w⟫_ℝ + L/2*‖y-w‖^2 :=
    fedTaylorFromSmooth (fedGlobalDerivative p F g hF) globalSmooth w y
  let A : ℝ := (1+γ)/(μ-Lm)
  have hA : 0 ≤ A := by positivity
  have hμLm : 0 ≤ μ - Lm := by linarith
  have localSize (i : Fin N) : ‖u i - w‖ ≤ A*‖g i w‖ :=
    fedLocalDisplacement (hH i) hμ (hi i)
  have err (i : Fin N) : ‖e i‖ ≤ γ*‖g i w‖ := by
    have h := (hi i).2.2
    rwa [fedProxGradBase] at h
  have dg (i : Fin N) : ‖g i (u i) - g i w‖ ≤ L*‖u i - w‖ := (hS i).2 w (u i)
  have client (i : Fin N) : ‖g i (u i) - g i w - e i‖ ≤ (L*A+γ)*‖g i w‖ := by
    have h1 : ‖g i (u i) - g i w - e i‖ ≤ ‖g i (u i) - g i w‖ + ‖e i‖ := norm_sub_le _ _
    have h2 : ‖g i (u i) - g i w‖ ≤ L*(A*‖g i w‖) :=
      (dg i).trans (mul_le_mul_of_nonneg_left (localSize i) hL)
    have h3 : ‖e i‖ ≤ γ*‖g i w‖ := err i
    have h4 : L*(A*‖g i w‖) + γ*‖g i w‖ = (L*A+γ)*‖g i w‖ := by ring
    linarith [h1, h2, h3, h4]
  have hMnorm : ‖M‖ ≤ (L*A+γ)*B*‖c‖ := by
    have h1 : ‖M‖ ≤ fedExpect p (fun i => ‖g i (u i) - g i w - e i‖) := fedMeanNorm p _
    have h2 : fedExpect p (fun i => ‖g i (u i) - g i w - e i‖) ≤
        fedExpect p (fun i => (L*A+γ)*‖g i w‖) := fedExpectMono p client
    have h3 : fedExpect p (fun i => (L*A+γ)*‖g i w‖) = (L*A+γ)*fedExpect p (fun i => ‖g i w‖) :=
      fedExpectScale p _ _
    have h4 : fedExpect p (fun i => ‖g i w‖) ≤ B*‖c‖ := fedScaleBound p _ hB hb
    have h5 : 0 ≤ L*A+γ := by positivity
    calc ‖M‖ ≤ fedExpect p (fun i => ‖g i (u i) - g i w - e i‖) := h1
      _ ≤ fedExpect p (fun i => (L*A+γ)*‖g i w‖) := h2
      _ = (L*A+γ)*fedExpect p (fun i => ‖g i w‖) := h3
      _ ≤ (L*A+γ)*(B*‖c‖) := mul_le_mul_of_nonneg_left h4 h5
      _ = (L*A+γ)*B*‖c‖ := by ring
  have hyw : y - w = fedMean p (fun i => u i - w) := by rw [fedMeanSub, fedMeanConst]
  have hdisp : ‖y-w‖ ≤ A*B*‖c‖ := by
    rw [hyw]
    have h1 : ‖fedMean p (fun i => u i - w)‖ ≤ fedExpect p (fun i => ‖u i - w‖) := fedMeanNorm p _
    have h2 : fedExpect p (fun i => ‖u i - w‖) ≤ fedExpect p (fun i => A*‖g i w‖) := fedExpectMono p localSize
    have h3 : fedExpect p (fun i => A*‖g i w‖) = A*fedExpect p (fun i => ‖g i w‖) := fedExpectScale p _ _
    have h4 : fedExpect p (fun i => ‖g i w‖) ≤ B*‖c‖ := fedScaleBound p _ hB hb
    calc ‖fedMean p (fun i => u i - w)‖ ≤ fedExpect p (fun i => ‖u i - w‖) := h1
      _ ≤ fedExpect p (fun i => A*‖g i w‖) := h2
      _ = A*fedExpect p (fun i => ‖g i w‖) := h3
      _ ≤ A*(B*‖c‖) := mul_le_mul_of_nonneg_left h4 hA
      _ = A*B*‖c‖ := by ring
  have hM : M = -c - μ • (y-w) := by
    have hfun : (fun i => g i (u i) - g i w - e i) = (fun i => -(g i w) - μ • (u i - w)) := by
      funext i
      simp only [e, fedProxGrad]
      abel
    have hneg : fedMean p (fun i => -(g i w)) = -c := by
      rw [show (fun i => -(g i w)) = (fun i => (-1:ℝ) • g i w) from by funext i; simp]
      rw [fedMeanScale]
      simp [c]
    dsimp only [M, c]
    rw [hyw, hfun, fedMeanSub, fedMeanScale, hneg]
  have hinnerM : ⟪c,M⟫_ℝ = -‖c‖^2 - μ*⟪c,y-w⟫_ℝ := by
    rw [hM, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hident : fedGlobal p F w - 1/μ*‖c‖^2 - 1/μ*⟪c,M⟫_ℝ = fedGlobal p F w + ⟪c,y-w⟫_ℝ := by
    rw [hinnerM]
    field_simp [hpos.ne']
    ring
  have hsq : L/2*‖y-w‖^2 ≤ L*(1+γ)^2*B^2/(2*(μ-Lm)^2)*‖c‖^2 := by
    have h1 : ‖y-w‖^2 ≤ (A*B*‖c‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hdisp 2
    have h2 : L/2*‖y-w‖^2 ≤ L/2*(A*B*‖c‖)^2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : L/2*(A*B*‖c‖)^2 = L*(1+γ)^2*B^2/(2*(μ-Lm)^2)*‖c‖^2 := by
      dsimp only [A]
      field_simp
    linarith [h2, h3]
  have h2 : fedGlobal p F w + ⟪c,y-w⟫_ℝ + L/2*‖y-w‖^2 ≤
      fedGlobal p F w - 1/μ*‖c‖^2 - 1/μ*⟪c,M⟫_ℝ + L*(1+γ)^2*B^2/(2*(μ-Lm)^2)*‖c‖^2 := by
    rw [hident]
    linarith [hsq]
  have hMlower : -(‖c‖*‖M‖) ≤ ⟪c,M⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm c M)).1
  have hupper : μ*⟪c,y-w⟫_ℝ ≤ (‖M‖ - ‖c‖)*‖c‖ := by
    nlinarith [hinnerM, hMlower]
  have hbound3 : ⟪c,y-w⟫_ℝ ≤ ((L*A+γ)*B - 1)/μ*‖c‖^2 := by
    have h1 : μ*⟪c,y-w⟫_ℝ ≤ ((L*A+γ)*B - 1)*‖c‖^2 := by
      have h2 : (‖M‖ - ‖c‖)*‖c‖ ≤ ((L*A+γ)*B*‖c‖ - ‖c‖)*‖c‖ :=
        mul_le_mul_of_nonneg_right (by linarith [hMnorm]) (norm_nonneg _)
      have h3 : ((L*A+γ)*B*‖c‖ - ‖c‖)*‖c‖ = ((L*A+γ)*B - 1)*‖c‖^2 := by ring
      linarith [hupper, h2, h3]
    rw [show ((L*A+γ)*B - 1)/μ*‖c‖^2 = ((L*A+γ)*B - 1)*‖c‖^2/μ from by ring]
    rw [le_div_iff₀ hpos]
    linarith [h1]
  have hbase : ((L*A+γ)*B - 1)/μ + L*(1+γ)^2*B^2/(2*(μ-Lm)^2) = -fedRhoBase L Lm μ γ B := by
    dsimp only [A, fedRhoBase]
    field_simp
    ring_nf
  have hbase2 : ((L*A+γ)*B - 1)/μ*‖c‖^2 + L*(1+γ)^2*B^2/(2*(μ-Lm)^2)*‖c‖^2 =
      -fedRhoBase L Lm μ γ B * ‖c‖^2 := by
    rw [← add_mul, hbase]
  have h3 : fedGlobal p F w - 1/μ*‖c‖^2 - 1/μ*⟪c,M⟫_ℝ + L*(1+γ)^2*B^2/(2*(μ-Lm)^2)*‖c‖^2 ≤
      fedGlobal p F w - fedRhoBase L Lm μ γ B * ‖c‖^2 := by
    rw [hident]
    linarith [hbound3, hbase2]
  exact ⟨h1, h2, h3⟩

end Sub.S7388

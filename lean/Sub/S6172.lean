import Mathlib
import Audit.A3679

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6172

open Audit.A3679
open scoped RealInnerProductSpace

private lemma mean_norm_estimate {N d : ℕ} (p : FedWeights (Fin N))
    (v z : Fin N → ClientVector d) {B K : ℝ} (hB : 0 ≤ B) (hb : fedBLocal p v B)
    (hK : 0 ≤ K) (hz : ∀ i, ‖z i‖ ≤ K * ‖v i‖) :
    ‖fedMean p z‖ ≤ K * (B * ‖fedMean p v‖) := by
  have hm := (fedMeanNorm p z).trans (fedExpectMono p hz)
  rw [fedExpectScale] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (fedScaleBound p v hB hb) hK)

private lemma combine_descent (f a m C D L Lm μ γ B : ℝ)
    (hL : 0 ≤ L) (hμ : 0 < μ) (hgap : 0 < μ - Lm) (hD : 0 ≤ D)
    (hd : D ≤ (1+γ)/(μ-Lm) * (B*C)) (he : m = -C^2 - μ*a)
    (hm : -m ≤ C * ((L*((1+γ)/(μ-Lm)) + γ) * (B*C))) :
    let second := f - 1/μ*C^2 - 1/μ*m + L*(1+γ)^2*B^2/(2*(μ-Lm)^2)*C^2
    f + a + L/2*D^2 ≤ second ∧ second ≤ f - fedRhoBase L Lm μ γ B * C^2 := by
  intro second
  constructor
  · refine add_le_add (le_of_eq ?_) ?_
    · rw [he]
      field_simp
      <;> ring
    · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hd 2)
        (show 0 ≤ L/2 by positivity)).trans (le_of_eq ?_)
      field_simp
      <;> ring
  · have ht := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1/μ by positivity)
    dsimp [second]
    rw [sub_eq_add_neg (f - _), ← mul_neg]
    refine (add_le_add_left (add_le_add_right ht (f - 1/μ*C^2)) _).trans (le_of_eq ?_)
    unfold fedRhoBase
    field_simp
    <;> ring

theorem solution : Audit.A3679.claim_30 := by
  intro N d p F g L Lm μ γ B w u hF hS hH hL hLm hμ hγ hB hi hb
  intro c y e M stepOne stepTwo
  constructor
  · have hg : fedGradSmooth (fun z => fedMean p (fun i => g i z)) L := by
      refine ⟨hL, ?_⟩
      intro x z
      rw [← fedMeanSub]
      have h := fedExpectMono p (fun i => (hS i).2 x z)
      rw [fedExpectConst] at h
      exact (fedMeanNorm p _).trans h
    exact fedTaylorFromSmooth (fedGlobalDerivative p F g hF) hg w y
  let A := (1 + γ) / (μ - Lm)
  have hA : 0 ≤ A := by unfold A; positivity
  have hd (i : Fin N) : ‖u i - w‖ ≤ A * ‖g i w‖ :=
    fedLocalDisplacement (hH i) hμ (hi i)
  have hy : ‖y - w‖ ≤ A * (B * ‖c‖) := by
    have h := mean_norm_estimate p (fun i => g i w) (fun i => u i - w) hB hb hA hd
    rw [fedMeanSub, fedMeanConst] at h
    exact h
  have hm : ‖M‖ ≤ (L*A + γ) * (B * ‖c‖) := by
    apply mean_norm_estimate p (fun i => g i w) _ hB hb (by positivity)
    intro i
    have herr : ‖e i‖ ≤ γ * ‖g i w‖ := by
      simpa only [e, fedProxGradBase] using (hi i).2.2
    have hg := ((hS i).2 w (u i)).trans (mul_le_mul_of_nonneg_left (hd i) hL)
    refine (norm_sub_le _ _).trans ((add_le_add hg herr).trans (le_of_eq ?_))
    ring
  have he : M = (0 - c) - μ • (y - w) := by
    calc
      M = fedMean p (fun i => (0 - g i w) - μ • (u i - w)) := by
        apply congrArg (fedMean p)
        funext i
        dsimp [e, fedProxGrad]
        abel
      _ = _ := by rw [fedMeanSub, fedMeanSub, fedMeanConst, fedMeanScale, fedMeanSub, fedMeanConst]
  have hiM : ⟪c,M⟫ = -‖c‖^2 - μ*⟪c,y-w⟫ := by
    rw [he, inner_sub_right, inner_sub_right, inner_zero_right, zero_sub,
      real_inner_self_eq_norm_sq, real_inner_smul_right]
  exact combine_descent (fedGlobal p F w) ⟪c,y-w⟫ ⟪c,M⟫ ‖c‖ ‖y-w‖ L Lm μ γ B
    hL (by linarith) hμ (norm_nonneg _) hy hiM
    ((neg_le_abs _).trans ((abs_real_inner_le_norm c M).trans
      (mul_le_mul_of_nonneg_left hm (norm_nonneg _))))

end Sub.S6172

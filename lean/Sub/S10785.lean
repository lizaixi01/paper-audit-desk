import Audit.A3728
import Audit.A3728s28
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
namespace Sub.S10785

open Filter Topology
private theorem linearGradient {d : ℕ} (a x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y => (InnerProductSpace.toDual ℝ _ a) y) x = a := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ _ a).hasFDerivAt

open Audit.A3728 Audit.A3728s28 Finset
open scoped InnerProductSpace
private theorem fullGrad {N d : ℕ} (p : Fin N → ℝ) (F : Fin N → ClientVector d → ℝ)
    (w : ClientVector d) (h : ∀ k, DifferentiableAt ℝ (F k) w) :
    gradient (globalObjective p F) w = ∑ k, p k • gradient (F k) w := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt,map_sum]
  simp only [map_smul]
  have he : globalObjective p F = ∑ k, p k • F k := by
    funext x
    simp [globalObjective, Finset.sum_apply]
  rw [he]
  exact HasFDerivAt.sum (fun k _ => (h k).hasGradientAt.hasFDerivAt.const_smul _)

private theorem displacement {d : ℕ} {μ m γ : ℝ} {F : ClientVector d → ℝ}
    {z u : ClientVector d} (lower : hasLowerHessianBound m F) (hm : 0 < μ-m)
    (hi : isGammaInexact μ γ F z u) :
    ‖u-z‖ ≤ (1+γ)/(μ-m) * ‖gradient F z‖ := by
  have mono : fedMonotonicity (fedProxGrad (gradient F) μ z) (μ-m) := by
    intro x y
    have l := lower y x
    have eq : fedProxGrad (gradient F) μ z y - fedProxGrad (gradient F) μ z x =
        (gradient F y-gradient F x) + μ • (y-x) := by
      simp only [fedProxGrad,smul_sub]; abel
    rw [eq,real_inner_comm,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith
  have dist := fedStrongDistance hm mono z u
  rw [fedProxGradBase] at dist
  have bound : ‖fedProxGrad (gradient F) μ z u‖ ≤ γ * ‖gradient F z‖ := hi
  apply dist.trans
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hm.le
  exact (norm_sub_le _ _).trans (by linarith)

private theorem fed_to_chain (h : Audit.A3728.claim_28) : Audit.A3728s28.claim_1 := by
  intro N d F p μ L l γ B w u _ hp ht sm low _ hm hg he _ hb sq
  let q : FedWeights (Fin N) := ⟨p,hp,ht⟩
  let v := fun i => gradient (F i) w
  have eq : gradient (globalObjective p F) w = fedMean q v := fullGrad p F w (fun k => (sm k).1 w)
  rw [eq,mul_comm (B^2)] at sq
  rw [eq]
  exact h N d q v u w (μ-l) γ B hm hg.1 hb (fun i => displacement (low i) hm (he i)) sq

private theorem transfer (h : Audit.A3728s28.claim_1)
    {N d : ℕ} (p : FedWeights (Fin N)) (g : Fin N → ClientVector d)
    {B : ℝ} (hb : 0 ≤ B) (bd : fedBLocal p g B) :
    fedExpect p (fun k => ‖g k‖) ≤ Real.sqrt (fedSquare p g) ∧
    Real.sqrt (fedSquare p g) ≤ B * ‖fedMean p g‖ := by
  by_cases hx : fedMean p g = 0
  · refine ⟨fedExpectedNormSqrt p g,?_⟩
    have nonpos : fedSquare p g ≤ 0 := by simpa [fedBLocal,hx] using bd
    rw [Real.sqrt_eq_zero_of_nonpos nonpos,hx,norm_zero,mul_zero]
  have hn : 0 < N := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    simpa using p.total
  let F : Fin N → ClientVector d → ℝ :=
    fun k x => InnerProductSpace.toDual ℝ _ (g k) x
  let u : Fin N → ClientVector d := fun i => (-1/2:ℝ) • g i
  have diff (k) : Differentiable ℝ (F k) :=
    (InnerProductSpace.toDual ℝ _ (g k)).differentiable
  have ge (i) (x) : gradient (F i) x = g i := linearGradient _ _
  have sm (k) : isLLipschitzSmooth 1 (F k) :=
    ⟨diff k,fun x y => by simp [ge]⟩
  have he (k) : hasLowerHessianBound 1 (F k) := by
    intro x y
    rw [ge,ge,sub_self,inner_zero_left]
    simp
  have hi (k) : isGammaInexact 2 0 (F k) 0 (u k) := by
    unfold isGammaInexact u
    rw [ge,sub_zero,smul_smul]
    norm_num
  have hg : gradient (globalObjective p.weight F) 0 = fedMean p g := by
    rw [fullGrad p.weight F 0 (fun k => diff k _)]
    simp only [ge,fedMean]
  have arg : weightedExpect p.weight (fun k => ‖gradient (F k) 0‖^2) ≤
      B^2 * ‖gradient (globalObjective p.weight F) 0‖^2 := by
    simp only [hg,ge,mul_comm (B^2)]
    exact bd
  have z := (h N d F p.weight 2 1 1 0 B 0 u hn p.nonnegative p.total sm he one_pos
    (by norm_num) ⟨le_rfl,zero_le_one⟩ hi (by rw [hg];exact hx) hb arg).2.2
  norm_num [ge,hg] at z
  exact z

theorem solution : Audit.A3728.claim_28 ↔ Audit.A3728s28.claim_1 := by
  refine ⟨fed_to_chain,?_⟩
  intro h N d p g u w m γ B hm hc hb hu hg
  obtain ⟨hx,hy⟩ := transfer h p g hb hg
  have pos : 0 ≤ (1+γ)/m := by positivity
  refine ⟨?_,?_,mul_le_mul_of_nonneg_left hx pos,?_⟩
  · have ht := fedMeanNorm p (fun i => u i-w)
    rw [fedMeanSub,fedMeanConst] at ht
    exact ht
  · rw [← fedExpectScale]
    exact fedExpectMono p hu
  · apply (mul_le_mul_of_nonneg_left hy pos).trans_eq
    ring

end Sub.S10785

import Mathlib
import Audit.A3728
import Audit.A3728s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3728s36

open Audit.A3728 Audit.A3728s36
private theorem mean_grad {N d : ℕ} (p : FedWeights (Fin N)) (F : Fin N → ClientVector d → ℝ)
    (w : ClientVector d) (h : ∀ i, DifferentiableAt ℝ (F i) w) :
    gradient (globalObjective N d p.weight F) w = fedMean p (fun i => gradient (F i) w) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  let f := fun i => p.weight i • F i
  let g := fun i => p.weight i • (InnerProductSpace.toDual ℝ (ClientVector d) (gradient (F i) w))
  have eq : globalObjective N d p.weight F = ∑ i, f i := by
    funext x
    simp only [globalObjective,weightedExpectation,Finset.sum_apply,f,Pi.smul_apply,smul_eq_mul]
  have ed : InnerProductSpace.toDual ℝ (ClientVector d) (fedMean p (fun i => gradient (F i) w)) =
      ∑ i, g i := by
    ext x
    simp only [fedMean,InnerProductSpace.toDual_apply_apply,sum_inner,real_inner_smul_left,g,
      sum_apply,smul_apply,smul_eq_mul]
  rw [eq,ed]
  apply HasFDerivAt.sum
  intro i _
  exact (hasGradientAt_iff_hasFDerivAt.mp (h i).hasGradientAt).const_smul (p.weight i)

theorem solution : Audit.A3728.claim_36 ↔ Audit.A3728s36.claim_1 := by
  constructor
  · intro h N d p F w hp hsum hd
    let P : FedWeights (Fin N) := ⟨p,hp,hsum⟩
    have hm := mean_grad P F w hd
    change gradient (globalObjective N d p F) w = _ at hm
    rw [hm]
    exact h N d P (fun i => gradient (F i) w)
  · intro h N d p v
    let F := fun i (x : ClientVector d) => (InnerProductSpace.toDual ℝ (ClientVector d) (v i)) x
    have hd (i) : HasGradientAt (F i) (v i) 0 :=
      hasGradientAt_iff_hasFDerivAt.mpr (ContinuousLinearMap.hasFDerivAt _)
    have hf (i) : DifferentiableAt ℝ (F i) 0 :=
      (hasGradientAt_iff_hasFDerivAt.mp (hd i)).differentiableAt
    have he := h N d p.weight F 0 p.nonnegative p.total hf
    rw [mean_grad p F 0 hf] at he
    simp only [fun i => (hd i).gradient] at he
    exact he

end Sub.S3728s36

import Mathlib
import Audit.A2678
import Audit.A2678s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2678s15

private theorem polyDiff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    DifferentiableAt ℂ (fun t : ℂ => (A + t • B).det) 0 := by
  have entries (i j : Fin n) :
      DifferentiableAt ℂ (fun t : ℂ => (A + t • B) i j) 0 := by
    change DifferentiableAt ℂ (fun t : ℂ => A i j + t * B i j) 0
    have hc : DifferentiableAt ℂ (fun _ : ℂ => A i j) 0 := differentiableAt_const _
    have hi : DifferentiableAt ℂ (fun t : ℂ => t) 0 := differentiableAt_id
    exact hc.add (hi.mul_const (B i j))
  have prod_diff (σ : Equiv.Perm (Fin n)) :
      DifferentiableAt ℂ (fun t : ℂ => ∏ i, (A + t • B) (σ i) i) 0 :=
    DifferentiableAt.fun_finsetProd (fun i _ => entries (σ i) i)
  have hu : (fun t : ℂ => (A + t • B).det) =
      (fun t : ℂ => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, (A + t • B) (σ i) i) :=
    funext fun t => Matrix.det_apply' (A + t • B)
  rw [hu]
  exact DifferentiableAt.fun_sum fun σ _ => (prod_diff σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2678.claim_15 ↔ Audit.A2678s15.claim_1 := by
  constructor
  · intro h n A B hA
    exact (h n A B hA).deriv
  · intro h n A B hA
    have hd := (polyDiff A B).hasDerivAt
    rw [h n A B hA] at hd
    exact hd

end Sub.S2678s15

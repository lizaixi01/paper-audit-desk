import Audit.A6050
import Audit.A6050s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6547

open scoped BigOperators Classical

private lemma l1Norm_addConv_eq {p : ℕ} [NeZero p] (A B : Finset (ZMod p)) :
    Audit.A6050s10.l1Norm (Audit.A6050s10.addConv (Audit.A6050s10.indFun A) (Audit.A6050s10.indFun B)) =
      ((∑ x : ZMod p,
        Audit.A6050.helfConvolution
          (fun y => if y ∈ A then 1 else (0 : ℕ))
          (fun y => if y ∈ B then 1 else 0) x : ℕ) : ℝ) := by
  unfold Audit.A6050s10.l1Norm Audit.A6050s10.addConv Audit.A6050s10.indFun
    Audit.A6050.helfConvolution
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcast : (∑ y : ZMod p,
      (if y ∈ A then (1 : ℂ) else 0) * (if x - y ∈ B then (1 : ℂ) else 0)) =
      ((∑ y : ZMod p,
        (if y ∈ A then (1 : ℕ) else 0) * (if x - y ∈ B then (1 : ℕ) else 0) : ℕ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ A <;> by_cases hxy : x - y ∈ B <;> simp [hy, hxy]
  rw [hcast, Complex.norm_natCast]

theorem solution : Audit.A6050.claim_10 ↔ Audit.A6050s10.claim_1 := by
  constructor
  · intro h p hp A B
    haveI : NeZero p := ⟨hp.ne_zero⟩
    rw [l1Norm_addConv_eq]
    have hnat := h p hp A B
    exact_mod_cast hnat
  · intro h p hp A B
    haveI : NeZero p := ⟨hp.ne_zero⟩
    have hreal := h p hp A B
    rw [l1Norm_addConv_eq] at hreal
    exact_mod_cast hreal

end Sub.S6547

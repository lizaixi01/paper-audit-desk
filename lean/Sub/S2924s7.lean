import Mathlib
import Audit.A2924
import Audit.A2924s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2924s7

open Audit.A2924
open Audit.A2924s7

private theorem shift (t : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 t, f i) = ∑ i ∈ Finset.range t, f (i+1) := by
  symm
  apply Finset.sum_bij (fun i _ => i + 1)
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro i _ j _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    rfl

theorem solution : Audit.A2924.claim_7 ↔ Audit.A2924s7.claim_1 := by
  have hb : b_seq = fun t : ℕ => stA t * ∑ i ∈ Finset.range t, stA (i+1) := by
    funext t
    unfold b_seq
    rw [shift]
    rfl
  have hc : c_seq = fun t : ℕ => ∑ i ∈ Finset.range t, stA (i+1)^2 := by
    funext t
    unfold c_seq
    rw [shift]
    rfl
  unfold Audit.A2924.claim_7 Audit.A2924s7.claim_1
  rw [hb, hc]

end Sub.S2924s7

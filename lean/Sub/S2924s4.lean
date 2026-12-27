import Mathlib
import Audit.A2924
import Audit.A2924s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2924s4

open Audit.A2924
open Audit.A2924s4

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

private theorem twice (t : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 2 t, f i) = ∑ i ∈ Finset.Ico 1 t, f (i+1) := by
  symm
  apply Finset.sum_bij (fun i _ => i + 1)
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro i _ j _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro i _
    rfl

theorem solution : Audit.A2924.claim_4 ↔ Audit.A2924s4.claim_1 := by
  have scale (x : ℝ) : (1 / 3 : ℝ) * x = x / 3 := by ring
  unfold Audit.A2924.claim_4 Audit.A2924s4.claim_1
  simp only [stEstimate, shift, twice, scale]
  exact ⟨fun h n t hn ht => h n hn t ht, fun h n hn t ht => h n t hn ht⟩

end Sub.S2924s4

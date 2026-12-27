import Mathlib
import Audit.A2924
import Audit.A2924s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2924s5

open Audit.A2924
open Audit.A2924s5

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

private theorem same (n t : ℕ) : xseq n t = stSize n t := by
  unfold xseq stSize
  congr 1
  ring

theorem solution : Audit.A2924.claim_5 ↔ Audit.A2924s5.claim_1 := by
  unfold Audit.A2924.claim_5 Audit.A2924s5.claim_1
  simp only [shift, same, ge_iff_le]
  constructor
  · intro h n hn t ht
    exact ⟨(h n hn).1 t ht, (h n hn).2⟩
  · intro h n hn
    exact ⟨fun t ht => (h n hn t ht).1, (h n hn 1 le_rfl).2⟩

end Sub.S2924s5

import Mathlib
import Audit.A2687
import Audit.A2687s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2687s12

theorem solution : Audit.A2687.claim_12 ↔ Audit.A2687s12.claim_1 := by
  have aux (x t c : ℝ) (hx : 1 ≤ x) :
      {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ x ∧
          c ≤ ∑ p ∈ (Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ p ∣ n ∧ Nat.ceil t ≤ p), (1 : ℝ) / p} =
        ↑((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ =>
          c ≤ ∑ p ∈ n.primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)), (1 : ℝ) / p)) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
      Nat.le_floor_iff (by linarith : 0 ≤ x), and_assoc]
    by_cases hn : 1 ≤ n
    · have he : (Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ p ∣ n ∧ Nat.ceil t ≤ p) =
          n.primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors, Nat.ceil_le]
        exact ⟨fun h => ⟨⟨h.2.1, h.2.2.1, by omega⟩, h.2.2.2⟩,
          fun h => ⟨⟨h.1.1.pos, Nat.le_of_dvd hn h.1.2.1⟩, h.1.1, h.1.2.1, h.2⟩⟩
      rw [he]
    · simp [hn]
  constructor <;> rintro ⟨C, hC, h⟩ <;> refine ⟨C, hC, ?_⟩ <;> intro x t c hx ht hc hc'
  · rw [aux x t c hx, Set.ncard_coe_finset]
    exact h x t c hx ht hc hc'
  · have hh := h x t c hx ht hc hc'
    rw [aux x t c hx, Set.ncard_coe_finset] at hh
    exact hh

end Sub.S2687s12

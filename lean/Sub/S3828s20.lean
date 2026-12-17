import Mathlib
import Audit.A3828
import Audit.A3828s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3828s20

open Finset
open scoped Classical

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3828.claim_20 ↔ Audit.A3828s20.claim_1 := by
  unfold Audit.A3828.claim_20 Audit.A3828.bsPrintedChernoffCentralWindow
    Audit.A3828s20.claim_1 Audit.A3828.bsProbability
    Audit.A3828.bsSupportedFrequencyWindow Audit.A3828.bsFrequencyCount
    Audit.A3828s20.occurrences Audit.A3828.bsOutputFrequencyMean Audit.A3828.bsIndependentOutputWeight
  constructor
  · intro first d out m n hd ho hm hn P ρ x j δ₁ δ hP hρ hδ₁ hδ hx
    dsimp only
    rw [Finset.sum_filter]
    exact first d out m n hd ho hm hn P ρ x j δ₁ δ hP hρ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x,hx⟩) hδ₁ hδ
  · intro second d out m n hd ho hm hn P ρ x j δ₁ δ hP hρ hx hδ₁ hδ
    have h := second d out m n hd ho hm hn P ρ x j δ₁ δ hP hρ hδ₁ hδ (Finset.mem_filter.mp hx).2
    dsimp only at h
    rw [Finset.sum_filter] at h
    exact h

end Sub.S3828s20

import Mathlib
import Audit.A1718
import Audit.A1718s1

set_option autoImplicit false

namespace Sub.S1718s1

theorem solution : Audit.A1718.claim_1 ↔ Audit.A1718s1.claim_1 := by
  unfold Audit.A1718.claim_1 Audit.A1718s1.claim_1
  constructor
  · intro h N hN
    have hh := h N hN
    unfold Audit.A1718.heptagonalPrintedGamma at hh
    obtain ⟨h1, h2, h3, h4, h5⟩ := hh
    unfold Audit.A1718s1.printedGammaMem
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · exact h2
    · exact h3
    · show (0 : Int) % (N : Int) = (0 : Int) % (N : Int)
      rfl
    · show (1 : Int) % (N : Int) = (0 : Int) % (N : Int)
      have hz : (0 : Int) % (N : Int) = 0 := by simp
      rw [hz]
      exact h5
  · intro h N hN
    have hh := h N hN
    unfold Audit.A1718s1.printedGammaMem at hh
    obtain ⟨h1, h2, h3, h4, h5⟩ := hh
    unfold Audit.A1718.heptagonalPrintedGamma
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · exact h2
    · exact h3
    · simp
    · show (1 : Int) % Int.ofNat N = 0
      have h5' : (1 : Int) % (N : Int) = (0 : Int) % (N : Int) := h5
      have hz : (0 : Int) % (N : Int) = 0 := by simp
      rw [hz] at h5'
      exact h5'

end Sub.S1718s1

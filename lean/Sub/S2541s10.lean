import Mathlib
import Audit.A2541
import Audit.A2541s10

set_option autoImplicit false

namespace Sub.S2541s10

theorem solution : Audit.A2541.claim_10 ↔ Audit.A2541s10.claim_1 := by
  constructor
  · intro _
    unfold Audit.A2541s10.claim_1
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩
    · intro c
      have hc : Audit.A2541s10.cubesOf Audit.A2541s10.figTree = [[5, 3, 7], [5, 3, -7], [5, -3], [-5, 2], [-5, -2, 3, 6], [-5, -2, 3, -6], [-5, -2, -3]] := rfl
      rw [hc]
      simp only [Audit.A2541s10.printedCubes, List.mem_cons, List.mem_singleton] <;> tauto
    · intro v
      cases h5 : v 5
      · cases h2 : v 2
        · cases h3 : v 3
          · exact ⟨[-5, -2, -3], by simp [Audit.A2541s10.printedCubes], by simp [Audit.A2541s10.cubeHolds, Audit.A2541s10.litHolds, h5, h2, h3]⟩
          · cases h6 : v 6
            · exact ⟨[-5, -2, 3, -6], by simp [Audit.A2541s10.printedCubes], by simp [Audit.A2541s10.cubeHolds, Audit.A2541s10.litHolds, h5, h2, h3, h6]⟩
            · exact ⟨[-5, -2, 3, 6], by simp [Audit.A2541s10.printedCubes], by simp [Audit.A2541s10.cubeHolds, Audit.A2541s10.litHolds, h5, h2, h3, h6]⟩
        · exact ⟨[-5, 2], by simp [Audit.A2541s10.printedCubes], by simp [Audit.A2541s10.cubeHolds, Audit.A2541s10.litHolds, h5, h2]⟩
      · cases h3 : v 3
        · exact ⟨[5, -3], by simp [Audit.A2541s10.printedCubes], by simp [Audit.A2541s10.cubeHolds, Audit.A2541s10.litHolds, h5, h3]⟩
        · cases h7 : v 7
          · exact ⟨[5, 3, -7], by simp [Audit.A2541s10.printedCubes], by simp [Audit.A2541s10.cubeHolds, Audit.A2541s10.litHolds, h5, h3, h7]⟩
          · exact ⟨[5, 3, 7], by simp [Audit.A2541s10.printedCubes], by simp [Audit.A2541s10.cubeHolds, Audit.A2541s10.litHolds, h5, h3, h7]⟩
    · intro v c1 hc1 c2 hc2 h1 h2
      simp [Audit.A2541s10.printedCubes] at hc1 hc2
      rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [Audit.A2541s10.cubeHolds, Audit.A2541s10.litHolds]
  · intro _
    exact Audit.A2541.prove_claim_10

end Sub.S2541s10

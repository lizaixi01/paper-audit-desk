import Mathlib
import Audit.A2532
import Audit.A2532s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2532s12

theorem solution : Audit.A2532.claim_12 ↔ Audit.A2532s12.claim_1 := by
  constructor
  · intro hA
    have h := (hA 0 0 0 1).1
    have hL : Audit.A2532.eg (Audit.A2532.degenerateDaehee 0 0 0) 0 = 1 := by
      simp [Audit.A2532.eg, Audit.A2532.degenerateDaehee, Audit.A2532.binP]
    have hR : Audit.A2532.firstLine34 0 0 0 1 = 0 := by
      have hempty : Finset.piAntidiag (Finset.univ : Finset (Fin 0)) 1 = ∅ := by
        ext l
        simp
      simp [Audit.A2532.firstLine34, hempty]
    have h10 : (1 : ℝ) = 0 := hL.symm.trans (h.trans hR)
    have hall : ∀ x y : ℝ, x = y := by
      intro x y
      linear_combination (x - y) * h10
    intro n r m lam
    exact ⟨hall _ _, hall _ _⟩
  · intro hB
    have h := (hB 0 0 1 0).1
    have hL : Audit.A2532s12.DdegOrd 0 0 0 = 1 := by
      simp [Audit.A2532s12.DdegOrd, Audit.A2532s12.vectors, Audit.A2532s12.multinomReal]
    have hR : (∑ l ∈ Audit.A2532s12.vectors 0 1, Audit.A2532s12.multinomReal 0 0 l * ∏ i, Audit.A2532s12.Ddeg 0 (l i)) = 0 := by
      simp [Audit.A2532s12.vectors]
    have h10 : (1 : ℝ) = 0 := hL.symm.trans (h.trans hR)
    have hall : ∀ x y : ℝ, x = y := by
      intro x y
      linear_combination (x - y) * h10
    intro a n r freeM
    exact ⟨hall _ _, hall _ _⟩

end Sub.S2532s12

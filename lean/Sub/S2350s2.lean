import Mathlib
import Audit.A2350
import Audit.A2350s2

set_option autoImplicit false

namespace Sub.S2350s2

theorem solution : Audit.A2350.claim_2 ↔ Audit.A2350s2.claim_1 := by
  have hA : ¬ Audit.A2350.claim_2 := by
    intro h
    have h2 : Audit.A2350.block (Audit.A2350.landmarks.filter (fun a => a != 0b00110)) 0b01100 = [0b10100] := h.2
    have hmem : (0b10100 : Audit.A2350.Word) ∈ Audit.A2350.block (Audit.A2350.landmarks.filter (fun a => a != 0b00110)) 0b01100 := by
      rw [h2]
      simp
    have heq : Audit.A2350.equivalentAt (Audit.A2350.landmarks.filter (fun a => a != 0b00110)) 0b10100 0b01100 = true := by
      have hm := hmem
      simp only [Audit.A2350.block, List.mem_filter] at hm
      exact hm.2
    have hfalse : Audit.A2350.equivalentAt (Audit.A2350.landmarks.filter (fun a => a != 0b00110)) 0b10100 0b01100 = false := by
      rfl
    rw [hfalse] at heq
    simp at heq
  have hB : ¬ Audit.A2350s2.claim_1 := by
    intro h
    obtain ⟨_, hvB, _, _, _, _, _, _, _, hclass, _⟩ := h
    have hmem : Audit.A2350s2.v01100 ∈ Audit.A2350s2.classZ Audit.A2350s2.rowZ Audit.A2350s2.v01100 := by
      refine ⟨hvB, ?_⟩
      intro z _
      exact Iff.rfl
    rw [hclass] at hmem
    simp only [Set.mem_singleton_iff] at hmem
    have ht : ¬ (Audit.A2350s2.v01100 0 = Audit.A2350s2.v10100 0) := by
      decide
    exact ht (congrFun hmem 0)
  exact ⟨fun h => (hA h).elim, fun h => (hB h).elim⟩

end Sub.S2350s2

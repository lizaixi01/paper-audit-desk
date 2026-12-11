import Mathlib
import Audit.A2192
import Audit.A2192s1

set_option autoImplicit false

namespace Sub.S2192s1

theorem solution : Audit.A2192.claim_1 ↔ Audit.A2192s1.claim_1 := by
  have hA : ¬ Audit.A2192.claim_1 := Audit.A2192.refute_claim_1
  have hB : ¬ Audit.A2192s1.claim_1 := by
    intro h
    let T : SimpleGraph (Fin 1) := ⊥
    letI : DecidableRel T.Adj := fun _ _ => Classical.propDecidable _
    have hT : T.IsTree := SimpleGraph.IsTree.of_subsingleton
    have hD : Audit.A2192s1.treeMaxDegreeEq T 0 := by
      constructor
      · intro v
        simp [Audit.A2192s1.graphDegNat, T]
      · exact ⟨0, by simp [Audit.A2192s1.graphDegNat, T]⟩
    have hz : Audit.A2192s1.aAlphaRealMat T 0 = 0 := by
      ext i j
      simp [Audit.A2192s1.aAlphaRealMat, Audit.A2192s1.degDiagRealMat,
        Audit.A2192s1.adjRealMat, Audit.A2192s1.graphDegNat, T]
    have hs : Audit.A2192s1.specRadReal (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      simp [Audit.A2192s1.specRadReal]
    have hb := (h 0 0 (by norm_num)).1 (Fin 1) T hT hD
    rw [hz, hs] at hb
    norm_num at hb
  constructor
  · intro ha
    exact (hA ha).elim
  · intro hb
    exact (hB hb).elim

end Sub.S2192s1

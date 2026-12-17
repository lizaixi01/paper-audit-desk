import Mathlib
import Audit.A5277
import Audit.A5277s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5826

theorem solution : Audit.A5277.claim_13 ↔ Audit.A5277s13.claim_1 := by
  constructor
  · intro h m n hm hn A b hA hb alphaHat hHat x hbox htot
    let P : Audit.A5277.DataA :=
      ⟨m, n, hm, hn, A, b, fun i j => ⟨(hA i j).1, (hA i j).2⟩, hb⟩
    have hsol : P.sol x := ⟨hbox, htot⟩
    have hHatEq : ∀ j, alphaHat j = P.upper j := by
      intro j
      apply le_antisymm
      · obtain ⟨i, hi⟩ := (hHat j).2
        rw [← hi]
        exact P.a_le_upper i j
      · obtain ⟨i, hi⟩ := P.upper_attained j
        rw [← hi]
        exact (hHat j).1 i
    constructor
    · intro hmin
      have hminP : P.minSol x := ⟨⟨hmin.1, hmin.2.1⟩,
        fun y hy hle => hmin.2.2 y ⟨hy.1, hy.2⟩ hle⟩
      have hle : x ≤ P.upper := (h P x hsol).mp hminP
      intro j
      exact (hle j).trans_eq (hHatEq j).symm
    · intro hle
      have hleP : x ≤ P.upper := fun j => (hle j).trans_eq (hHatEq j)
      have hminP : P.minSol x := (h P x hsol).mpr hleP
      exact ⟨hminP.1.1, hminP.1.2, fun y hy hle2 =>
        hminP.2 y ⟨hy.1, hy.2⟩ hle2⟩
  · intro h P x hsol
    have hHat : ∀ j, (∀ i, P.a i j ≤ P.upper j) ∧ ∃ i, P.a i j = P.upper j := by
      intro j
      exact ⟨fun i => P.a_le_upper i j, P.upper_attained j⟩
    have hiff := h P.m P.n P.hm P.hn P.a P.b
      (fun i j => ⟨(P.ha i j).1, (P.ha i j).2⟩) P.hb P.upper hHat x hsol.1 hsol.2
    constructor
    · intro hmin
      have hle := hiff.mp ⟨hmin.1.1, hmin.1.2, fun y hy hle2 =>
        hmin.2 y ⟨hy.1, hy.2⟩ hle2⟩
      intro j
      exact hle j
    · intro hle
      have hmin := hiff.mpr (fun j => hle j)
      exact ⟨⟨hmin.1, hmin.2.1⟩, fun y hy hle2 =>
        hmin.2.2 y ⟨hy.1, hy.2⟩ hle2⟩

end Sub.S5826

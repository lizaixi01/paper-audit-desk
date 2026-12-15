import Mathlib
import Audit.A4068
import Audit.A4068s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4169

theorem solution : Audit.A4068.claim_13 ↔ Audit.A4068s13.claim_1 := by
  constructor
  · intro hOrig n F hF hanti
    have hanti' : IsAntichain (· ⊆ ·) (F : Set (Finset ℕ)) := by
      intro A hA B hB hne hsub
      exact hne (hanti A hA B hB hsub)
    have hF' : F ⊆ (Audit.A4068.initialN n).powerset := hF
    exact (hOrig n).1 F hF' hanti'
  · intro hMine n
    constructor
    · intro F hF hanti
      have hanti2 : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B := by
        intro A hA B hB hsub
        by_contra hne
        exact hanti hA hB hne hsub
      exact hMine n F hF hanti2
    · let r := (n + 1) / 2
      refine ⟨(Audit.A4068.initialN n).powersetCard r, ?_, ?_, ?_⟩
      · intro A hA
        exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hA).1
      · intro A hA B hB hne hsub
        have hA' := Finset.mem_powersetCard.mp hA
        have hB' := Finset.mem_powersetCard.mp hB
        exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hA'.2, hB'.2]))
      · rw [Finset.card_powersetCard]
        have hcard : (Audit.A4068.initialN n).card = n := by
          unfold Audit.A4068.initialN
          simp
        rw [hcard]

end Sub.S4169

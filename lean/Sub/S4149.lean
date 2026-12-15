import Mathlib
import Audit.A4068
import Audit.A4068s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4149

theorem solution : Audit.A4068.claim_10 ↔ Audit.A4068s10.claim_1 := by
  have hU : ∀ n k F, Audit.A4068.uniformFam n k F ↔ F ⊆ Audit.A4068s10.ksets n k := by
    intro n k F; rfl
  have hM : ∀ F, Audit.A4068.meetsFam F ↔ Audit.A4068s10.isInter F := by
    intro F
    unfold Audit.A4068.meetsFam Audit.A4068s10.isInter
    simp only [Finset.not_disjoint_iff_nonempty_inter]
  have hD : ∀ n F, Audit.A4068.diversityX n F = Audit.A4068s10.diversity n F := by
    intro n F
    unfold Audit.A4068.diversityX Audit.A4068.maxDegX Audit.A4068.haveX
      Audit.A4068s10.diversity Audit.A4068s10.deg
    rfl
  unfold Audit.A4068.claim_10 Audit.A4068s10.claim_1
  constructor
  · intro H n k u hk hn hu huk
    obtain ⟨F,hF,hI,hd,he⟩ := H n k u hn hu huk
    refine ⟨F, (hU n k F).mp hF, (hM F).mp hI, ?_, ?_⟩
    · rw [← hD]
      exact hd
    · have hle : (n - u - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
        Nat.choose_le_choose (k - 1) (by omega)
      omega
  · intro H n k u hn hu huk
    obtain ⟨F,hF,hI,hd,he⟩ := H n k u (by omega) hn hu huk
    refine ⟨F, (hU n k F).mpr hF, (hM F).mpr hI, ?_, ?_⟩
    · rw [hD]
      exact hd
    · have hle : (n - u - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
        Nat.choose_le_choose (k - 1) (by omega)
      omega

end Sub.S4149

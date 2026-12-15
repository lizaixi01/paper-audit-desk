import Mathlib
import Audit.A4068
import Audit.A4068s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4157

theorem solution : Audit.A4068.claim_11 ↔ Audit.A4068s11.claim_1 := by
  have hU : ∀ n k F, Audit.A4068.uniformFam n k F ↔ F ⊆ Audit.A4068s11.ksets n k := by
    intro n k F; rfl
  have hM : ∀ F, Audit.A4068.meetsFam F ↔ Audit.A4068s11.isInter F := by
    intro F
    unfold Audit.A4068.meetsFam Audit.A4068s11.isInter
    simp only [Finset.not_disjoint_iff_nonempty_inter]
  have hD : ∀ n F, Audit.A4068.diversityX n F = Audit.A4068s11.diversity n F := by
    intro n F
    unfold Audit.A4068.diversityX Audit.A4068.maxDegX Audit.A4068.haveX
      Audit.A4068s11.diversity Audit.A4068s11.deg
    rfl
  have hW : ∀ n k u, Audit.A4068.witnessX n k u = Audit.A4068s11.sharpFam n k u := by
    intro n k u
    unfold Audit.A4068.witnessX Audit.A4068s11.sharpFam
    ext A
    simp only [Finset.mem_filter, Audit.A4068.layer, Audit.A4068.initialN,
      Audit.A4068s11.ksets, Audit.A4068s11.ground]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨h1, ?_⟩
      rcases h2 with h | ⟨h,h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, Finset.not_disjoint_iff_nonempty_inter.mp h3⟩
    · rintro ⟨h1,h2⟩
      refine ⟨h1, ?_⟩
      rcases h2 with h | ⟨h,h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, Finset.not_disjoint_iff_nonempty_inter.mpr h3⟩
  unfold Audit.A4068.claim_11 Audit.A4068s11.claim_1
  constructor
  · intro H n k u hk hn hu huk
    obtain ⟨hA,hI,hd,he⟩ := H n k u hn hu huk
    rw [hW n k u] at hA hI hd he
    refine ⟨(hU n k (Audit.A4068s11.sharpFam n k u)).mp hA,
      (hM (Audit.A4068s11.sharpFam n k u)).mp hI, ?_, ?_⟩
    · rw [← hD]
      exact hd
    · have hle : (n - u - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
        Nat.choose_le_choose (k - 1) (by omega)
      omega
  · intro H n k u hn hu huk
    have hk : 0 < k := by omega
    obtain ⟨hA,hI,hd,he⟩ := H n k u hk hn hu huk
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hW n k u]
      exact (hU n k _).mpr hA
    · rw [hW n k u]
      exact (hM _).mpr hI
    · rw [hW n k u, hD]
      exact hd
    · have hle : (n - u - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
        Nat.choose_le_choose (k - 1) (by omega)
      rw [hW n k u]
      omega

end Sub.S4157

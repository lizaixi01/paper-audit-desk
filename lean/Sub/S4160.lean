import Mathlib
import Audit.A4068
import Audit.A4068s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4160

theorem solution : Audit.A4068.claim_2 ↔ Audit.A4068s2.claim_1 := by
  have hU : ∀ n k F, Audit.A4068.uniformFam n k F ↔ F ⊆ Audit.A4068s2.ksets n k := by
    intro n k F; rfl
  have hM : ∀ F, Audit.A4068.meetsFam F ↔ Audit.A4068s2.isInter F := by
    intro F
    unfold Audit.A4068.meetsFam Audit.A4068s2.isInter
    simp only [Finset.not_disjoint_iff_nonempty_inter]
  have hCen : ∀ n k F, F ⊆ Audit.A4068s2.ksets n k → 2 * k < n →
      (Audit.A4068.hasCenter n F ↔ ∃ x : ℕ, ∀ A ∈ F, x ∈ A) := by
    intro n k F hF hn
    constructor
    · rintro ⟨x,hx,hall⟩
      exact ⟨x,hall⟩
    · rintro ⟨x,hx⟩
      by_cases hne : F.Nonempty
      · obtain ⟨A,hA⟩ := hne
        have hsub : A ⊆ Audit.A4068.initialN n := by
          have := (Finset.mem_powersetCard.mp (hF hA)).1
          exact this
        exact ⟨x, hsub (hx A hA), hx⟩
      · have hn0 : 0 < n := by omega
        refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn0⟩, ?_⟩
        intro A hA
        exact absurd ⟨A,hA⟩ hne
  unfold Audit.A4068.claim_2 Audit.A4068s2.claim_1
  constructor
  · intro H n k hk hn F hF hI hno
    have hF' : Audit.A4068.uniformFam n k F := (hU n k F).mpr hF
    have hI' : Audit.A4068.meetsFam F := (hM F).mpr hI
    have hno' : ¬ Audit.A4068.hasCenter n F := by
      intro hc
      exact hno ((hCen n k F hF hn).mp hc)
    have h0 := H n k hn F hF' hI' hno'
    have hle : (n - k - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
      Nat.choose_le_choose (k - 1) (by omega)
    omega
  · intro H n k hn F hF hI hno
    by_cases hk : 0 < k
    · have hF' : F ⊆ Audit.A4068s2.ksets n k := (hU n k F).mp hF
      have hI' : Audit.A4068s2.isInter F := (hM F).mp hI
      have hno' : ¬ ∃ x : ℕ, ∀ A ∈ F, x ∈ A := by
        intro hx
        exact hno ((hCen n k F hF' hn).mpr hx)
      have h0 := H n k hk hn F hF' hI' hno'
      have hle : (n - k - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
        Nat.choose_le_choose (k - 1) (by omega)
      omega
    · have hk0 : k = 0 := by omega
      exfalso
      apply hno
      refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
      intro A hA
      exfalso
      have hcard : A.card = 0 := by
        have hh := (Finset.mem_powersetCard.mp (hF hA)).2
        simpa [hk0] using hh
      have hA0 : A = ∅ := Finset.card_eq_zero.mp hcard
      rw [hA0] at hA
      exact (hI hA hA) (by simp)

end Sub.S4160

import Mathlib
import Audit.A1723
import Audit.A1723s1

set_option autoImplicit false

namespace Sub.S1723s1

theorem solution : Audit.A1723.claim_1 ↔ Audit.A1723s1.claim_1 := by
  have hA : ¬ Audit.A1723.claim_1 := by
    intro h
    have hp : List.Pairwise (· < ·) ([] ++ [(0 : ℚ), (1 : ℚ)]) := by
      show List.Pairwise (· < ·) [(0 : ℚ), (1 : ℚ)]
      apply List.Pairwise.cons
      · intro x hx
        simp at hx
        subst hx
        norm_num
      · apply List.Pairwise.cons
        · intro x hx
          simp at hx
        · exact List.Pairwise.nil
    have h' := h [] 0 1 hp
    dsimp only at h'
    obtain ⟨h1, h2⟩ := h'
    simp at h1
    apply h2
    linarith
  have hB : ¬ Audit.A1723s1.claim_1 := by
    intro h
    have hmono : ∀ i : ℕ, 1 ≤ i → i < 2 - 1 → (fun _ : ℕ => (0 : ℚ)) i < (fun _ : ℕ => (0 : ℚ)) (i + 1) := by
      intro i hi1 hi2
      exfalso
      omega
    obtain ⟨h1, h2⟩ := h 2 (by norm_num) (fun _ : ℕ => (0 : ℚ)) hmono
    simp at h2
  exact ⟨fun h => absurd h hA, fun h => absurd h hB⟩

end Sub.S1723s1

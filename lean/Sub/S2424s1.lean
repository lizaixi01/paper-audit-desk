import Mathlib
import Audit.A2424
import Audit.A2424s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2424s1

theorem solution : Audit.A2424.claim_1 ↔ Audit.A2424s1.claim_1 := by
  constructor
  · intro h n b Δ hb hΔ hn
    subst hn
    have ⟨h1, h2⟩ :
        ((Δ + 1 + b).choose 3 : ℝ) - ((Δ + 1 + b : ℕ) : ℝ) * (b : ℝ) * (Δ : ℝ) / 2 =
          ((Δ + 1).choose 3 : ℝ) + (b.choose 3 : ℝ) - (b : ℝ) * ((Δ : ℝ) + 1 - (b : ℝ)) / 2 ∧
        ((Δ + 1 + b).choose 3 : ℝ) - ((Δ + 1 + b : ℕ) : ℝ) * (b : ℝ) * (Δ : ℝ) / 2 <
          ((Δ + 1).choose 3 : ℝ) + (b.choose 3 : ℝ) := h b Δ hb hΔ
    exact ⟨h1, by rw [← h1]; exact h2⟩
  · intro h b d hb hd
    have ⟨h1, h2⟩ := h (d + 1 + b) b d hb hd rfl
    show ((d + 1 + b).choose 3 : ℝ) - ((d + 1 + b : ℕ) : ℝ) * (b : ℝ) * (d : ℝ) / 2 =
        ((d + 1).choose 3 : ℝ) + (b.choose 3 : ℝ) - (b : ℝ) * ((d : ℝ) + 1 - (b : ℝ)) / 2 ∧
      ((d + 1 + b).choose 3 : ℝ) - ((d + 1 + b : ℕ) : ℝ) * (b : ℝ) * (d : ℝ) / 2 <
        ((d + 1).choose 3 : ℝ) + (b.choose 3 : ℝ)
    exact ⟨h1, by rw [h1]; exact h2⟩

end Sub.S2424s1

import Audit.A10801
import Audit.A10801s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10848

open Matrix Filter Topology

theorem sameRows {m n T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ)
    (X : Matrix (Fin n) (Fin T) ℝ) :
    (fun i j => Sum.elim (fun r : Fin m => U r j)
      (fun r : Fin n => X r j) i : Matrix (Fin m ⊕ Fin n) (Fin T) ℝ) =
        Matrix.fromRows U X := by
  ext i j
  cases i <;> rfl

theorem solution : Audit.A10801.claim_1 ↔ Audit.A10801s1.claim_1 := by
  constructor
  · intro h m n T A B U X Y hY hr
    rw [sameRows] at hr
    have hK := h n m T A B U X Y hY (by
      simpa only [Fintype.card_sum, Fintype.card_fin, Nat.add_comm] using hr)
    constructor
    · intro Q hQ
      apply (Audit.A10801.feedback_powers_iff _).mp
      apply (hK _).mpr
      exact ⟨Q, by rw [← Matrix.transpose_mul]; exact hQ, rfl⟩
    · intro K hk
      obtain ⟨Q, hQ, heq⟩ := (hK K).mp ((Audit.A10801.feedback_powers_iff _).mpr hk)
      exact ⟨Q, by rw [Matrix.transpose_mul]; exact hQ, heq⟩
  · intro h n m T A B U X Y hY hr K
    obtain ⟨h1, h2⟩ := h m n T A B U X Y hY (by
      rw [sameRows]
      simpa only [Fintype.card_sum, Fintype.card_fin, Nat.add_comm] using hr)
    constructor
    · intro hs
      obtain ⟨Q, hQ, heq⟩ := h2 K ((Audit.A10801.feedback_powers_iff _).mp hs)
      exact ⟨Q, by rw [← Matrix.transpose_mul]; exact hQ, heq⟩
    · rintro ⟨Q, hQ, rfl⟩
      apply (Audit.A10801.feedback_powers_iff _).mpr
      apply h1 Q
      rw [Matrix.transpose_mul]
      exact hQ

end Sub.S10848

import Mathlib
import Audit.A4298
import Audit.A4298s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4298s9

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4298.claim_9 ↔ Audit.A4298s9.claim_1 := by
  have htr : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      Audit.A4298.trSq A = Audit.A4298s9.gramTrace A := by
    intro m n A
    simp [Audit.A4298.trSq, Audit.A4298s9.gramTrace, Matrix.trace, Matrix.mul_apply,
      Matrix.conjTranspose_apply, pow_two]
  have hmass : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      Audit.A4298.mass A = Audit.A4298s9.matrixNorm1 A := by
    intro m n A
    show ∑ j, ∑ i, |A i j| = ∑ i, ∑ j, |A i j|
    exact Finset.sum_comm.symm
  constructor
  · intro h m n A alpha hm hmn hnonneg htop hbound
    have hthis := h m n hm hmn A alpha hnonneg htop (by rw [hmass]; exact hbound)
    rw [htr, hmass] at hthis
    exact hthis
  · intro h m n hm hmn A a hnonneg htop hbound
    have hthis := h m n A a hm hmn hnonneg htop (by rw [← hmass]; exact hbound)
    rw [← htr, ← hmass] at hthis
    exact hthis

end Sub.S4298s9

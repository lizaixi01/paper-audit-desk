import Mathlib
import Audit.A3636
import Audit.A3636s50

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s50

open scoped Matrix Kronecker

theorem solution : Audit.A3636.claim_50 ↔ Audit.A3636s50.claim_1 := by
  constructor
  · intro h m n A B
    obtain ⟨U, W, hUW, hWU, ⟨z1, hz1⟩, ⟨z2, hz2⟩⟩ := h (Fin m) (Fin n) A B
    exact ⟨W, U, hWU, hUW, z1, z2, hz1, hz2⟩
  · intro h V E _ _ _ _ A B
    obtain ⟨eV⟩ : Nonempty (V ≃ Fin (Fintype.card V)) := ⟨Fintype.equivFin V⟩
    obtain ⟨eE⟩ : Nonempty (E ≃ Fin (Fintype.card E)) := ⟨Fintype.equivFin E⟩
    obtain ⟨S, T, hST, hTS, d1, d2, hd1, hd2⟩ :=
      h (Fintype.card V) (Fintype.card E) (A.reindex eV eV) (B.reindex eE eE)
    set e := Equiv.prodCongr eV eE with he
    have hmul : ∀ X Y : Matrix (Fin (Fintype.card V) × Fin (Fintype.card E))
        (Fin (Fintype.card V) × Fin (Fintype.card E)) ℂ,
        X.submatrix e e * Y.submatrix e e = (X * Y).submatrix e e := by
      intro X Y
      ext p q
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e (fun t => X (e p) t * Y t (e q))
    have hone : (1 : Matrix (Fin (Fintype.card V) × Fin (Fintype.card E))
        (Fin (Fintype.card V) × Fin (Fintype.card E)) ℂ).submatrix e e = 1 := by
      ext p q
      simp [Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
    have hdiag : ∀ d : Fin (Fintype.card V) × Fin (Fintype.card E) → ℂ,
        (Matrix.diagonal d).submatrix e e = Matrix.diagonal (d ∘ e) := by
      intro d
      ext p q
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, Equiv.apply_eq_iff_eq]
    have hk1 :
        (Matrix.kronecker (A.reindex eV eV)
          (1 : Matrix (Fin (Fintype.card E)) (Fin (Fintype.card E)) ℂ)).submatrix e e =
        Matrix.kronecker A (1 : Matrix E E ℂ) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [he, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.reindex_apply,
        Matrix.one_apply]
    have hk2 :
        (Matrix.kronecker (1 : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℂ)
          (B.reindex eE eE)).submatrix e e =
        Matrix.kronecker (1 : Matrix V V ℂ) B := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [he, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.reindex_apply,
        Matrix.one_apply]
    refine ⟨T.submatrix e e, S.submatrix e e, ?_, ?_, ⟨d1 ∘ e, ?_⟩, ⟨d2 ∘ e, ?_⟩⟩
    · rw [hmul, hTS, hone]
    · rw [hmul, hST, hone]
    · rw [← hk1, hmul, hmul, hd1, hdiag]
    · rw [← hk2, hmul, hmul, hd2, hdiag]

end Sub.S3636s50

import Mathlib
import Audit.A1728
import Audit.A1728s1

set_option autoImplicit false

namespace Sub.S1728s1

theorem solution : Audit.A1728.claim_1 ↔ Audit.A1728s1.claim_1 := by
  have prod_eq : ∀ {n : Nat} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
      (Audit.A1728s1.permMat σ * A * (Audit.A1728s1.permMat σ).transpose) i j = A (σ.symm i) (σ.symm j) := by
    intro n σ A i j
    have hperm : ∀ x y : Fin n, Audit.A1728s1.permMat σ x y = if σ y = x then (1 : ℝ) else 0 := by
      intro x y
      simp [Audit.A1728s1.permMat]
    trans (∑ l : Fin n, (Audit.A1728s1.permMat σ * A) i l * (Audit.A1728s1.permMat σ).transpose l j)
    · rfl
    trans ((Audit.A1728s1.permMat σ * A) i (σ.symm j) * (Audit.A1728s1.permMat σ).transpose (σ.symm j) j)
    · apply Finset.sum_eq_single (σ.symm j)
      · intro l _ hl
        have hne : σ l ≠ j := by
          intro hc
          apply hl
          have h2 := congrArg (fun x : Fin n => σ.symm x) hc
          simpa using h2
        simp [Matrix.transpose_apply, hperm, hne]
      · intro hmem
        exact absurd (Finset.mem_univ (σ.symm j)) hmem
    trans ((Audit.A1728s1.permMat σ * A) i (σ.symm j))
    · have hj : σ (σ.symm j) = j := by simp
      simp [Matrix.transpose_apply, hperm, hj]
    trans (∑ k : Fin n, Audit.A1728s1.permMat σ i k * A k (σ.symm j))
    · rfl
    trans (Audit.A1728s1.permMat σ i (σ.symm i) * A (σ.symm i) (σ.symm j))
    · apply Finset.sum_eq_single (σ.symm i)
      · intro k _ hk
        have hne : σ k ≠ i := by
          intro hc
          apply hk
          have h2 := congrArg (fun x : Fin n => σ.symm x) hc
          simpa using h2
        simp [hperm, hne]
      · intro hmem
        exact absurd (Finset.mem_univ (σ.symm i)) hmem
    · have hi : σ (σ.symm i) = i := by simp
      simp [hperm, hi]
  have key : ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
      Audit.A1728.matrixSwapDifference A i j =
        A - Audit.A1728s1.permMat (Equiv.swap i j) * A * (Audit.A1728s1.permMat (Equiv.swap i j)).transpose := by
    intro n A i j
    have hinv : ∀ x : Fin n, Equiv.swap i j (Equiv.swap i j x) = x := by
      intro x
      by_cases hxi : x = i
      · rw [hxi]
        simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
      · by_cases hxj : x = j
        · rw [hxj]
          simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
        · simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    have h1 : ∀ x : Fin n, (Equiv.swap i j).symm x = Equiv.swap i j x := by
      intro x
      apply Equiv.injective (Equiv.swap i j)
      rw [Equiv.apply_symm_apply, hinv x]
    ext p q
    simp only [Audit.A1728.matrixSwapDifference, Matrix.sub_apply, Matrix.submatrix_apply]
    rw [prod_eq (Equiv.swap i j) A p q, h1 p, h1 q]
  constructor
  · intro h n σ A hσ hA
    obtain ⟨a, b, hab, rfl⟩ := hσ
    have h' := h n A a b hA hab
    rw [key A a b] at h'
    exact h'
  · intro h d A i j hA hij
    have h' := h d (Equiv.swap i j) A ⟨i, j, hij, rfl⟩ hA
    rw [key A i j]
    exact h'

end Sub.S1728s1

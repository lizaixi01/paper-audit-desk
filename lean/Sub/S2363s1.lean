import Mathlib
import Audit.A2363
import Audit.A2363s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2363s1

open Matrix Finset
open scoped Matrix

private def vertexIndex (k : ℕ) :
    Option (Fin (3*k^2+1)) ≃ Fin (3*k^2+2) :=
  (finSuccEquiv (3*k^2+1)).symm

private theorem index_root (k : ℕ) : vertexIndex k none = 0 := finSuccEquiv_symm_none

private theorem index_leaf (k : ℕ) (j : Fin (3*k^2+1)) : vertexIndex k (some j) ≠ 0 := by
  rw [← index_root k]
  intro h
  have he : (some j : Option (Fin (3*k^2+1))) = none := (vertexIndex k).injective h
  cases he

private noncomputable def starMatrix (k : ℕ) : Matrix (Fin (3*k^2+2)) (Fin (3*k^2+2)) ℝ :=
  Audit.A2363s1.AalphaStar k (1/2)

private theorem entries_split (k : ℕ) (i j : Fin (3*k^2+2)) :
    starMatrix k i j = (1/2 : ℝ) * Audit.A2363s1.starDegMatrix k i j +
      (1/2 : ℝ) * Audit.A2363s1.starAdjMatrix k i j := by
  change (1/2 : ℝ) * Audit.A2363s1.starDegMatrix k i j +
    (1-1/2 : ℝ) * Audit.A2363s1.starAdjMatrix k i j = _
  rw [sub_eq_iff_eq_add.mpr (add_halves (1 : ℝ)).symm]

private theorem entry_root (k : ℕ) :
    starMatrix k (vertexIndex k none) (vertexIndex k none) = ((3*k^2+1 : ℕ) : ℝ)/2 := by
  rw [entries_split, index_root, Audit.A2363s1.starDegMatrix, Audit.A2363s1.starAdjMatrix,
    Matrix.diagonal_apply_eq, ite_eq_left rfl, ite_eq_right (fun h => h.1 rfl), mul_zero, add_zero,
    one_div_mul_eq_div, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]

private theorem entry_from_root (k : ℕ) (j : Fin (3*k^2+1)) :
    starMatrix k (vertexIndex k none) (vertexIndex k (some j)) = 1/2 := by
  have hne : vertexIndex k none ≠ vertexIndex k (some j) := fun h =>
    index_leaf k j (h.symm.trans (index_root k))
  rw [entries_split, Audit.A2363s1.starDegMatrix, Audit.A2363s1.starAdjMatrix,
    Matrix.diagonal_apply_ne _ hne, ite_eq_left ⟨hne,Or.inl (index_root k)⟩, mul_zero, zero_add, mul_one]

private theorem entry_to_root (k : ℕ) (i : Fin (3*k^2+1)) :
    starMatrix k (vertexIndex k (some i)) (vertexIndex k none) = 1/2 := by
  have hne : vertexIndex k (some i) ≠ vertexIndex k none := fun h =>
    index_leaf k i (h.trans (index_root k))
  rw [entries_split, Audit.A2363s1.starDegMatrix, Audit.A2363s1.starAdjMatrix,
    Matrix.diagonal_apply_ne _ hne, ite_eq_left ⟨hne,Or.inr (index_root k)⟩, mul_zero, zero_add, mul_one]

private theorem entry_leaves (k : ℕ) (i j : Fin (3*k^2+1)) :
    starMatrix k (vertexIndex k (some i)) (vertexIndex k (some j)) =
      if i = j then 1/2 else 0 := by
  rw [entries_split, Audit.A2363s1.starDegMatrix, Audit.A2363s1.starAdjMatrix,
    ite_eq_right (fun h => h.2.elim (index_leaf k i) (index_leaf k j)), mul_zero, add_zero]
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, ite_eq_right (index_leaf k i), mul_one, ite_eq_left rfl]
  · have hne : vertexIndex k (some i) ≠ vertexIndex k (some j) := fun eq =>
      h (Option.some.inj ((vertexIndex k).injective eq))
    rw [Matrix.diagonal_apply_ne _ hne, mul_zero, ite_eq_right h]

private theorem action_agrees (k : ℕ) (w : Fin (3*k^2+2) → ℝ) (i : Option (Fin (3*k^2+1))) :
    (starMatrix k).mulVec w (vertexIndex k i) =
      Audit.A2363.halfStar (3*k^2+1) (w ∘ vertexIndex k) i := by
  rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (vertexIndex k)
    (fun j => starMatrix k (vertexIndex k i) (vertexIndex k j) * w (vertexIndex k j)) _ (fun _ => rfl),
    Fintype.sum_option]
  cases i with
  | none =>
    have eqSum : (∑ j : Fin (3*k^2+1),
        starMatrix k (vertexIndex k none) (vertexIndex k (some j)) * w (vertexIndex k (some j))) =
        (∑ j : Fin (3*k^2+1), w (vertexIndex k (some j))) / 2 := by
      rw [← one_div_mul_eq_div 2, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [entry_from_root k j])
    rw [entry_root, eqSum]
    rfl
  | some i =>
    have eqSum : (∑ j : Fin (3*k^2+1),
        starMatrix k (vertexIndex k (some i)) (vertexIndex k (some j)) * w (vertexIndex k (some j))) =
        w (vertexIndex k (some i)) / 2 := by
      rw [Finset.sum_eq_single i]
      · rw [entry_leaves, ite_eq_left rfl, one_div_mul_eq_div]
      · intro j _ hne
        rw [entry_leaves, ite_eq_right (Ne.symm hne), zero_mul]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    rw [entry_to_root, eqSum, one_div_mul_eq_div, add_comm]
    rfl

private def eigenvalues {n : Type} [Fintype n] (M : Matrix n n ℝ) : Set ℝ :=
  {μ | ∃ x : n → ℝ, x ≠ 0 ∧ M.mulVec x = μ • x}

private theorem eigenvalues_agree (k : ℕ) :
    Audit.A2363.realStarEigenvalues (3*k^2+1) = eigenvalues (starMatrix k) := by
  ext μ
  constructor
  · rintro ⟨v,hv,hEigen⟩
    let w := v ∘ (vertexIndex k).symm
    have hw : w ∘ vertexIndex k = v := funext fun i => congrArg v ((vertexIndex k).symm_apply_apply i)
    refine ⟨w, fun h => hv (hw.symm.trans (congrArg (fun f => f ∘ vertexIndex k) h)), ?_⟩
    funext j
    obtain ⟨i,rfl⟩ := (vertexIndex k).surjective j
    rw [action_agrees, hw, hEigen i]
    exact congrArg (μ * ·) (congrFun hw i).symm
  · rintro ⟨v,hv,hEigen⟩
    refine ⟨v ∘ vertexIndex k,fun h => hv (funext fun j => ?_),?_⟩
    · obtain ⟨i,rfl⟩ := (vertexIndex k).surjective j
      exact congrFun h i
    · intro i
      rw [← action_agrees, hEigen]
      rfl

private theorem eigenvalues_finite {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (eigenvalues M).Finite := by
  apply (Polynomial.rootSet_finite M.charpoly ℝ).subset
  rintro μ ⟨v,hv,hEigen⟩
  apply Polynomial.mem_rootSet.mpr
  refine ⟨(Matrix.charpoly_monic M).ne_zero,?_⟩
  change M.charpoly.eval μ = 0
  rw [Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,hv,?_⟩
  rw [Matrix.sub_mulVec, Matrix.scalar_apply, hEigen]
  funext i
  rw [Pi.sub_apply, Matrix.mulVec_diagonal]
  exact sub_self (μ * v i)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2363.claim_1 ↔ Audit.A2363s1.claim_1 := by
  unfold Audit.A2363.claim_1 Audit.A2363s1.claim_1 Audit.A2363s1.largestEigenvalue
  constructor
  · intro first k hk
    have h := first k hk
    rw [eigenvalues_agree] at h
    exact h.csSup_eq
  · intro second k hk
    rw [eigenvalues_agree]
    have hSup : sSup (eigenvalues (starMatrix k)) = (3*(k:ℝ)^2+1)/2 := second k hk
    have hPos : (0 : ℝ) < (3*(k:ℝ)^2+1)/2 :=
      div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg 3) (sq_nonneg (k:ℝ))) zero_lt_one) zero_lt_two
    have hNonempty : (eigenvalues (starMatrix k)).Nonempty := by
      by_contra hEmpty
      rw [Set.not_nonempty_iff_eq_empty.mp hEmpty, Real.sSup_empty] at hSup
      exact hPos.ne' hSup.symm
    let hFinite := eigenvalues_finite (starMatrix k)
    have hFinset : hFinite.toFinset.Nonempty := hFinite.toFinset_nonempty.mpr hNonempty
    have hGreatest : IsGreatest (eigenvalues (starMatrix k)) (hFinite.toFinset.max' hFinset) :=
      ⟨hFinite.mem_toFinset.mp (Finset.max'_mem _ _),
        fun r hr => Finset.le_max' _ r (hFinite.mem_toFinset.mpr hr)⟩
    rw [hGreatest.csSup_eq] at hSup
    exact hSup ▸ hGreatest

end Sub.S2363s1

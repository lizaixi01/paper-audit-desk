import Mathlib
import Audit.A10219
import Audit.A10219s53

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s53

open Audit.A10219 Audit.A10219s53 Matrix
variable {m n r : ℕ}

private theorem col_frame (U : RMat n r) :
    claimOrthonormal U.col ↔ frame U := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    rw [Matrix.one_apply]
    exact h i j
  · intro h i j
    change (Uᵀ * U) i j = _
    rw [show Uᵀ * U = 1 from h, Matrix.one_apply]

private theorem sum_rep (U V : RMat n r) (s : Fin r → ℝ) :
    singularExpansion U V s = ∑ k, s k • claimOuter (U.col k) (V.col k) := by
  ext i j
  rw [singularExpansion, Matrix.mul_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal, transpose_apply, Matrix.smul_apply, smul_eq_mul]
  change U i k * s k * V j k = s k * (U i k * V j k)
  ring

private theorem signed_cols (U : RMat n r) (s : Fin r → ℝ) (hs : ∀ i, s i ≠ 0) :
    (fun k => claimSign (s k) • U.col k) = (U * diagonal (signOf ∘ s)).col := by
  funext k i
  have e : claimSign (s k) = signOf (s k) := by
    rcases lt_or_gt_of_ne (hs k) with h | h
    · simp [claimSign, signOf, h, not_lt_of_ge h.le]
    · simp [claimSign, signOf, h, not_lt_of_ge h.le]
  change claimSign (s k) * U i k = (U * diagonal (signOf ∘ s)) i k
  rw [e, mul_diagonal, Function.comp_apply, mul_comm]

private theorem square_svd (X : RMat n n) (U V : RMat n r) (s : Fin r → ℝ)
    (hs : ∀ i, s i ≠ 0) :
    claimIsSVD X (fun k => |s k|) (fun k => claimSign (s k) • U.col k) V.col ↔
    thinSVD X (U * diagonal (signOf ∘ s)) V (fun k => |s k|) := by
  rw [signed_cols U s hs, claimIsSVD, col_frame, col_frame, ← sum_rep]
  exact ⟨fun t => ⟨t.2.1,t.2.2.1,fun i => (t.1 i).le,t.2.2.2⟩,
    fun t => ⟨fun i => abs_pos.mpr (hs i),t.1,t.2.1,t.2.2.2⟩⟩

private theorem sign_law (h : Audit.A10219s53.claim_1) (s : Fin r → ℝ)
    (hs : ∀ k, s k ≠ 0) :
    frame (diagonal (signOf ∘ s)) ∧
    diagonal s = diagonal (signOf ∘ s) * diagonal (fun k => |s k|) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let I : RMat r r := 1
  have hi : claimOrthonormal I.col := (col_frame I).mpr (by simp [frame,I])
  have he := h r r hr hr le_rfl (singularExpansion I I s) s I.col I.col hs hi hi (sum_rep I I s)
  have t := (square_svd _ I I s hs).mp he
  simpa [I, singularExpansion] using And.intro t.1 t.2.2.2

theorem solution : Audit.A10219.claim_53 ↔ Audit.A10219s53.claim_1 := by
  constructor
  · intro h n r _ _ _ M s u v hs hu hv he
    let U : RMat n r := Matrix.of fun i k => u k i
    let V : RMat n r := Matrix.of fun j k => v k j
    have t := h n n r U V s ((col_frame U).mp hu) ((col_frame V).mp hv) hs
    apply (square_svd M U V s hs).mpr
    rw [show M = singularExpansion U V s from he.trans (sum_rep U V s).symm]
    exact t.1
  · intro h m n r U V s hu hv hs
    obtain ⟨hd, he⟩ := sign_law h s hs
    constructor
    · refine ⟨?_, hv, fun i => abs_nonneg _, ?_⟩
      · unfold frame at *
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul, hd]
      · unfold singularExpansion
        rw [he, ← Matrix.mul_assoc]
    · intro i j
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_diagonal, transpose_apply, Function.comp_apply, mul_comm (U i k)]

end Sub.S10219s53

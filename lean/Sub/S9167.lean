import Audit.A7520

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9167

open Audit.A7520 Matrix
open scoped Matrix

theorem adjConj34 {m : ℕ} (U D : SqC m) (h : unitQ U) :
    (U * D * Uᴴ).adjugate = U * D.adjugate * Uᴴ := by
  have aux (X Y : SqC m) (hXY : X * Y = 1) : X.adjugate = X.det • Y := by
    calc
      X.adjugate = X.adjugate * X * Y := by
        rw [Matrix.mul_assoc, hXY, Matrix.mul_one]
      _ = X.det • Y := by
        rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hd : (Uᴴ).det * U.det = 1 := by
    rw [← Matrix.det_mul, h.1, Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    aux Uᴴ U h.1, aux U Uᴴ h.2, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, smul_smul, hd, one_smul, Matrix.mul_assoc]

open Audit.A7520 Matrix
open scoped Matrix

theorem diag34 {m : ℕ} (U : SqC m) (d : Fin m → ℝ) (i j : Fin m) :
    (U * (Matrix.diagonal (fun k => (d i : ℂ) - (d k : ℂ))).adjugate * Uᴴ) j j =
      (Complex.normSq (U j i) : ℂ) *
        (∏ k ∈ Finset.univ.erase i, ((d i : ℂ) - (d k : ℂ))) := by
  rw [Matrix.adjugate_diagonal, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
  rw [Finset.sum_eq_single i]
  · rw [mul_right_comm, Complex.mul_conj]
  · intro k _ hki
    have hz : (∏ l ∈ Finset.univ.erase k, ((d i : ℂ) - (d l : ℂ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩) (sub_self _)
    rw [hz, mul_zero, zero_mul]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

open Audit.A7520 Matrix
open scoped Matrix

theorem shift34 {m : ℕ} {A U : SqC m} {d : Fin m → ℝ}
    (h : spectralData A U d) (z : ℂ) :
    z • (1 : SqC m) - A =
      U * Matrix.diagonal (fun k => z - (d k : ℂ)) * Uᴴ := by
  rw [← Matrix.diagonal_sub (fun _ : Fin m => z) (fun k => (d k : ℂ)),
      ← Matrix.smul_one_eq_diagonal, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h.1.2, h.2.2]

theorem shiftDet34 {m : ℕ} {A U : SqC m} {d : Fin m → ℝ}
    (h : spectralData A U d) (z : ℂ) :
    (z • (1 : SqC m) - A).det = ∏ k, (z - (d k : ℂ)) := by
  rw [shift34 h, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, h.1.2, Matrix.det_one, one_mul, Matrix.det_diagonal]

theorem prove_claim_1 : Audit.A7520.claim_1 := by
  intro n A U d _ h i j W μ hW
  rw [← diag34 U d i j, ← adjConj34 U _ h.1, ← shift34 h,
      Matrix.adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_mul, Matrix.submatrix_sub,
      Matrix.submatrix_smul]
  change ((d i : ℂ) • (1 : SqC (n+1)).submatrix j.succAbove j.succAbove -
      A.submatrix j.succAbove j.succAbove).det = _
  rw [Matrix.submatrix_one j.succAbove Fin.succAbove_right_injective]
  exact shiftDet34 hW (d i)

open Audit.A7520 Matrix
open scoped Matrix

theorem restrictAdj34 {n : ℕ} (T V : SqC (n+1)) :
    restrictionDet T V = (Vᴴ * T * V).adjugate 0 0 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero]
  simp [restrictionDet]

theorem prove_claim_2 : Audit.A7520.claim_2 := by
  intro n T V F ht hv hf hz
  let D := Vᴴ * T * V
  let G := Vᴴ * F
  have hG : unitQ Gᴴ := by
    unfold unitQ
    rw [Matrix.conjTranspose_conjTranspose]
    unfold G
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc F, hf.2, Matrix.one_mul, hv.1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hv.2, Matrix.one_mul, hf.1]
  have changeBasis : Fᴴ * T * F = Gᴴ * D * G := by
    have hvf : V * G = F := by
      unfold G
      rw [← Matrix.mul_assoc, hv.2, Matrix.one_mul]
    calc
      Fᴴ * T * F = (V * G)ᴴ * T * (V * G) := by rw [hvf]
      _ = Gᴴ * D * G := by
        simp only [D, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hc (i : Fin (n+1)) : D i 0 = 0 := by
    unfold D
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp [hz]
  have hr (i : Fin (n+1)) : D 0 i = 0 := by
    have hd : D.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul V ht
    rw [← hd.apply 0 i, hc, star_zero]
  have off (i j : Fin (n+1)) (h : i ≠ 0 ∨ j ≠ 0) : D.adjugate i j = 0 := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    apply mul_eq_zero_of_right
    rcases h with hi | hj
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq_iff.mpr (Ne.symm hi)
      apply Matrix.det_eq_zero_of_column_eq_zero k
      intro l
      rw [Matrix.submatrix_apply, hk, hc]
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq_iff.mpr (Ne.symm hj)
      apply Matrix.det_eq_zero_of_row_eq_zero k
      intro l
      rw [Matrix.submatrix_apply, hk, hr]
  have hprod (j : Fin (n+1)) : (Gᴴ * D.adjugate) 0 j = Gᴴ 0 0 * D.adjugate 0 j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    intro i _ hi
    rw [off i j (Or.inl hi), mul_zero]
  have ha := adjConj34 Gᴴ D hG
  rw [Matrix.conjTranspose_conjTranspose] at ha
  rw [restrictAdj34, restrictAdj34, changeBasis, ha]
  change (Complex.normSq (G 0 0) : ℂ) * D.adjugate 0 0 = (Gᴴ * D.adjugate * G) 0 0
  rw [Matrix.mul_apply,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [hprod, Matrix.conjTranspose_apply, Complex.star_def, ← Complex.mul_conj]
    ring
  · intro j _ hj
    rw [hprod, off 0 j (Or.inr hj), mul_zero, zero_mul]

open Audit.A7520

theorem der34 {n : ℕ} (A U : SqC (n+1)) (d : Fin (n+1) → ℝ)
    (i : Fin (n+1)) (h : spectralData A U d) (hi : d i = 0) :
    (-1 : ℂ)^n * (Polynomial.derivative A.charpoly).eval 0 =
      ∏ k ∈ Finset.univ.erase i, (d k : ℂ) := by
  have hp : A.charpoly = ∏ k, (Polynomial.X - Polynomial.C (d k : ℂ)) := by
    apply Polynomial.funext
    intro z
    rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
        shiftDet34 h, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hs : (-1 : ℂ)^n = ∏ _k ∈ Finset.univ.erase i, (-1 : ℂ) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  rw [hp, ← Finset.mul_prod_erase _ (fun k => Polynomial.X - Polynomial.C (d k : ℂ))
      (Finset.mem_univ i), hi, Complex.ofReal_zero, Polynomial.C_0, sub_zero,
      Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
      zero_mul, add_zero, one_mul, Polynomial.eval_prod, hs, ← Finset.prod_mul_distrib]
  simp

open Audit.A7520 Matrix
open scoped Matrix

theorem prove_claim_3 : Audit.A7520.claim_3 := by
  intro n A U d i _ h hi B
  let M := appendEigen B (fun r => U r i)
  let C := M.adjugate * U
  let D := Matrix.diagonal (fun k => (d k : ℂ))
  have hminor : (Mᴴ * A * M).submatrix Fin.castSucc Fin.castSucc = Bᴴ * A * B := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      M, appendEigen, Matrix.of_apply, Fin.lastCases_castSucc]
  have hlast : C (Fin.last n) i = M.det := by
    calc
      C (Fin.last n) i = (M.adjugate * M) (Fin.last n) (Fin.last n) := by
        simp only [C, Matrix.mul_apply, M, appendEigen, Matrix.of_apply, Fin.lastCases_last]
      _ = M.det := by
        rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
  have hadj : (Mᴴ * A * M).adjugate = C * D.adjugate * Cᴴ := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
      ← Matrix.adjugate_conjTranspose, h.2.2, adjConj34 U _ h.1]
    simp only [C, D, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hd : (Mᴴ * A * M).adjugate (Fin.last n) (Fin.last n) = (Bᴴ * A * B).det := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_mul, Fin.succAbove_last, hminor]
  rw [← hd, hadj, der34 A U d i h hi]
  dsimp only [D]
  rw [Matrix.adjugate_diagonal, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
  rw [Finset.sum_eq_single i]
  · rw [hlast, mul_comm (M.det), mul_assoc, Complex.mul_conj]
  · intro k _ hki
    have hz : (∏ l ∈ Finset.univ.erase k, (d l : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩)
        (by rw [hi, Complex.ofReal_zero])
    rw [hz, mul_zero, zero_mul]
  · intro hi'
    exact (hi' (Finset.mem_univ i)).elim

end Sub.S9167

import Mathlib
import Audit.A7081

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7730

open Matrix Polynomial
open Audit.A7081

open Matrix Polynomial in
lemma toRF_eq_eval_X (p : Polynomial ℂ) :
    toRF p = Polynomial.eval (RatFunc.X : RatFunc ℂ) (p.map (algebraMap ℂ (RatFunc ℂ))) := by
  rw [Polynomial.eval_map]
  have h : (Polynomial.aeval (RatFunc.X : RatFunc ℂ)).toRingHom = (algebraMap (Polynomial ℂ) (RatFunc ℂ)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [RatFunc.algebraMap_C]
    · simp
  rw [← Polynomial.aeval_def]
  change toRF p = (Polynomial.aeval (RatFunc.X : RatFunc ℂ)).toRingHom p
  rw [h]
  rfl

lemma charC_ne_zero {m : ℕ} (G : SimpleGraph (Fin m)) : charC G ≠ 0 := by
  unfold charC
  exact (Matrix.charpoly_monic _).ne_zero

open Matrix Polynomial in
lemma coronaAdj_map_eq {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    (coronaAdj G H).map (algebraMap ℂ (RatFunc ℂ)) =
      Matrix.fromBlocks ((adjC G).map (algebraMap ℂ (RatFunc ℂ)))
        (fun i (j, k) => if i = j then (1 : RatFunc ℂ) else 0)
        (fun (j, k) i => if i = j then (1 : RatFunc ℂ) else 0)
        (fun x y => if x.1 = y.1 then ((adjC H).map (algebraMap ℂ (RatFunc ℂ))) x.2 y.2 else 0) := by
  classical
  ext (i | ⟨i, k⟩) (j | ⟨j, l⟩)
  · dsimp only [Matrix.fromBlocks, Matrix.map_apply, coronaAdj, adjC]
    simp [SimpleGraph.adjMatrix_apply]
  · dsimp only [Matrix.fromBlocks, Matrix.map_apply, coronaAdj, adjC]
    simp only [SimpleGraph.adjMatrix_apply]
    by_cases h : i = j <;> simp [h]
  · dsimp only [Matrix.fromBlocks, Matrix.map_apply, coronaAdj, adjC]
    simp only [SimpleGraph.adjMatrix_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · dsimp only [Matrix.fromBlocks, Matrix.map_apply, coronaAdj, adjC]
    simp only [SimpleGraph.adjMatrix_apply]
    by_cases h : i = j <;> by_cases h2 : H.Adj k l <;> simp [h, h2]

open Matrix Polynomial in
lemma det_corona_blocks {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) (RatFunc ℂ)) (M S : Matrix (Fin n) (Fin n) (RatFunc ℂ))
    (hSdef : S = Matrix.scalar (Fin n) RatFunc.X - M) (hS : IsUnit S.det) :
    (Matrix.scalar (Fin m ⊕ Fin m × Fin n) RatFunc.X -
      Matrix.fromBlocks A
        (fun (i : Fin m) (x : Fin m × Fin n) => if i = x.1 then (1 : RatFunc ℂ) else 0)
        (fun (x : Fin m × Fin n) (i : Fin m) => if i = x.1 then (1 : RatFunc ℂ) else 0)
        (fun (x : Fin m × Fin n) (y : Fin m × Fin n) => if x.1 = y.1 then M x.2 y.2 else 0)).det =
    S.det ^ m * (Matrix.scalar (Fin m) (RatFunc.X - ∑ i, ∑ j, S⁻¹ i j) - A).det := by
  classical
  let B : Matrix (Fin m) (Fin m × Fin n) (RatFunc ℂ) := fun i x => if i = x.1 then (1 : RatFunc ℂ) else 0
  let C : Matrix (Fin m × Fin n) (Fin m) (RatFunc ℂ) := fun x i => if i = x.1 then (1 : RatFunc ℂ) else 0
  let D : Matrix (Fin m × Fin n) (Fin m × Fin n) (RatFunc ℂ) := fun x y => if x.1 = y.1 then M x.2 y.2 else 0
  change (Matrix.scalar (Fin m ⊕ Fin m × Fin n) RatFunc.X - Matrix.fromBlocks A B C D).det =
    S.det ^ m * (Matrix.scalar (Fin m) (RatFunc.X - ∑ i, ∑ j, S⁻¹ i j) - A).det
  have hD : Matrix.scalar (Fin m × Fin n) RatFunc.X - D =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) (RatFunc ℂ)) S := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [Matrix.sub_apply]
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, D]
    by_cases h : i = j <;> by_cases h2 : k = l <;> simp [h, h2, hSdef]
  have hdet : (Matrix.scalar (Fin m × Fin n) RatFunc.X - D).det = S.det ^ m := by
    rw [hD, Matrix.det_kronecker]
    simp
  haveI hinv : Invertible (Matrix.scalar (Fin m × Fin n) RatFunc.X - D) :=
    Matrix.invertibleOfIsUnitDet _ (by rw [hdet]; exact hS.pow m)
  have hInv : ⅟(Matrix.scalar (Fin m × Fin n) RatFunc.X - D) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) (RatFunc ℂ)) S⁻¹ := by
    rw [Matrix.invOf_eq_nonsing_inv, hD, Matrix.inv_kronecker]
    simp
  have hBC : (-B) * ⅟(Matrix.scalar (Fin m × Fin n) RatFunc.X - D) * (-C) =
      Matrix.scalar (Fin m) (∑ i, ∑ j, S⁻¹ i j) := by
    rw [hInv]
    have hneg : (-B) * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) (RatFunc ℂ)) S⁻¹ * (-C) =
        B * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) (RatFunc ℂ)) S⁻¹ * C := by
      rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [hneg]
    ext i j
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
    simp_rw [Matrix.mul_apply]
    simp only [B, C, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    have h1 : ∀ (a : Fin m) (b : Fin n),
        (∑ y : Fin m × Fin n, if i = y.1 then (if y.1 = a then S⁻¹ y.2 b else 0) else 0)
          = if i = a then ∑ b', S⁻¹ b' b else 0 := by
      intro a b
      have hterm : ∀ y : Fin m × Fin n, (if i = y.1 then (if y.1 = a then S⁻¹ y.2 b else 0) else 0)
          = if i = y.1 ∧ y.1 = a then S⁻¹ y.2 b else 0 := by
        intro y
        by_cases h1 : i = y.1 <;> by_cases h2 : y.1 = a <;> simp [h1, h2]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero]
      by_cases h : i = a
      · rw [if_pos h, Finset.sum_eq_single i]
        · simp [h]
        · intro y1 _ hy1
          have hc : ¬ (i = y1 ∧ y1 = a) := fun hh => hy1 hh.1.symm
          simp [hc]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro y1 _
        have hc : ¬ (i = y1 ∧ y1 = a) := fun hh => h (hh.1.trans hh.2)
        simp [hc]
    trans ∑ x : Fin m × Fin n, (if i = x.1 then ∑ b, S⁻¹ b x.2 else 0) *
      (if x.1 = j then 1 else 0)
    · apply Finset.sum_congr rfl
      intro x _
      rw [h1 x.1 x.2]
      by_cases hx : x.1 = j
      · simp [hx]
      · simp [hx, Ne.symm hx]
    trans ∑ x : Fin m × Fin n, if i = x.1 then (if x.1 = j then ∑ b, S⁻¹ b x.2 else 0) else 0
    · apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x.1 = j <;> simp [hx]
    · rw [Fintype.sum_prod_type]
      simp only [Prod.fst, Prod.snd]
      have hstep : ∀ x1 : Fin m, (∑ x2 : Fin n,
          if i = x1 then (if x1 = j then ∑ b, S⁻¹ b x2 else 0) else 0)
          = if i = x1 then (if x1 = j then ∑ x2, ∑ b, S⁻¹ b x2 else 0) else 0 := by
        intro x1
        by_cases h1 : i = x1 <;> by_cases h2 : j = x1 <;> simp [h1, h2]
      trans ∑ x1 : Fin m, if i = x1 then (if x1 = j then ∑ x2, ∑ b, S⁻¹ b x2 else 0) else 0
      · apply Finset.sum_congr rfl
        intro x1 _
        exact hstep x1
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      by_cases h : i = j
      · simp only [h, if_true]
        rw [Finset.sum_comm]
      · simp [h]
  have h2 : Matrix.scalar (Fin m ⊕ Fin m × Fin n) RatFunc.X - Matrix.fromBlocks A B C D =
      Matrix.fromBlocks (Matrix.scalar (Fin m) RatFunc.X - A) (-B) (-C)
        (Matrix.scalar (Fin m × Fin n) RatFunc.X - D) := by
    ext (i | ⟨i, k⟩) (j | ⟨j, l⟩)
    · simp [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.fromBlocks_apply₁₁]
    · simp [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.fromBlocks_apply₁₂]
    · simp [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.fromBlocks_apply₂₁]
    · simp [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.fromBlocks_apply₂₂]
  calc (Matrix.scalar (Fin m ⊕ Fin m × Fin n) RatFunc.X - Matrix.fromBlocks A B C D).det
      = (Matrix.fromBlocks (Matrix.scalar (Fin m) RatFunc.X - A) (-B) (-C)
          (Matrix.scalar (Fin m × Fin n) RatFunc.X - D)).det := by rw [h2]
    _ = (Matrix.scalar (Fin m × Fin n) RatFunc.X - D).det *
          ((Matrix.scalar (Fin m) RatFunc.X - A) -
            (-B) * ⅟(Matrix.scalar (Fin m × Fin n) RatFunc.X - D) * (-C)).det := by
        rw [Matrix.det_fromBlocks₂₂]
    _ = S.det ^ m * (Matrix.scalar (Fin m) (RatFunc.X - ∑ i, ∑ j, S⁻¹ i j) - A).det := by
        rw [hdet, hBC]
        congr 1
        rw [map_sub]
        abel

open Matrix Polynomial in
lemma toRF_coronaChar {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    toRF (coronaChar G H) =
      (Matrix.scalar (Fin m ⊕ Fin m × Fin n) RatFunc.X -
        (coronaAdj G H).map (algebraMap ℂ (RatFunc ℂ))).det := by
  rw [toRF_eq_eval_X]
  change Polynomial.eval RatFunc.X
    (((coronaAdj G H).charpoly).map (algebraMap ℂ (RatFunc ℂ))) = _
  rw [← Matrix.charpoly_map, Matrix.eval_charpoly]

open Matrix Polynomial in
lemma coronaChar_formula {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    toRF (coronaChar G H) =
      toRF (charC H) ^ m * aeval (RatFunc.X - coronal H) (charC G) := by
  classical
  have hSdet : (Matrix.scalar (Fin n) RatFunc.X -
      (adjC H).map (algebraMap ℂ (RatFunc ℂ))).det = toRF (charC H) := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map]
    exact (toRF_eq_eval_X (charC H)).symm
  have hSunit : IsUnit (Matrix.scalar (Fin n) RatFunc.X -
      (adjC H).map (algebraMap ℂ (RatFunc ℂ))).det := by
    rw [hSdet]
    exact isUnit_iff_ne_zero.mpr (fun hh => charC_ne_zero H (RatFunc.algebraMap_injective ℂ (by
      rw [show (algebraMap (Polynomial ℂ) (RatFunc ℂ)) (charC H) = 0 from hh, map_zero])))
  have hlast : (Matrix.scalar (Fin m) (RatFunc.X - coronal H) -
      (adjC G).map (algebraMap ℂ (RatFunc ℂ))).det =
      aeval (RatFunc.X - coronal H) (charC G) := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    rfl
  rw [toRF_coronaChar, coronaAdj_map_eq]
  rw [det_corona_blocks (A := (adjC G).map (algebraMap ℂ (RatFunc ℂ)))
    (M := (adjC H).map (algebraMap ℂ (RatFunc ℂ)))
    (S := Matrix.scalar (Fin n) RatFunc.X - (adjC H).map (algebraMap ℂ (RatFunc ℂ))) rfl hSunit]
  rw [hSdet]
  exact congrArg (fun t => toRF (charC H) ^ m * t) hlast

theorem prove_claim_1 : claim_1 := by
  intro m n G H
  constructor
  · exact coronaChar_formula G H
  · intro G' H' hG hH hχ
    apply RatFunc.algebraMap_injective ℂ
    change toRF (coronaChar G' H') = toRF (coronaChar G H)
    rw [coronaChar_formula G' H', coronaChar_formula G H, hG, hH, hχ]

theorem prove_claim_8 : claim_8 := by
  constructor
  · intro m G₁ G₂ n H hG
    apply RatFunc.algebraMap_injective ℂ
    change toRF (coronaChar G₁ H) = toRF (coronaChar G₂ H)
    rw [coronaChar_formula G₁ H, coronaChar_formula G₂ H, hG]
  · intro m G n H₁ H₂ hH hχ
    apply RatFunc.algebraMap_injective ℂ
    change toRF (coronaChar G H₁) = toRF (coronaChar G H₂)
    rw [coronaChar_formula G H₁, coronaChar_formula G H₂, hH, hχ]

end Sub.S7730

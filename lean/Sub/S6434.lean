import Mathlib
import Audit.A4011

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6434

/-
  Proof of Audit.A4011.claim_1 (arXiv:math/0008051 Theoreme 1, Tanguy Rivoal 2000):
  dim_Q (Q + Q zeta(3) + ... + Q zeta(2n+1)) >= (1 - eps) / (1 + log 2) * log n.
-/

/- ============================================================
   Part 1: Nesterenko's Linear Independence Criterion (claim_8)
   ============================================================ -/

noncomputable def vecNormSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  dotProduct v v

noncomputable def vecNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (vecNormSq v)

lemma vecNormSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecNormSq v := by
  unfold vecNormSq dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma vecNormSq_eq_zero {d : ℕ} {v : Fin d → ℝ} : vecNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have h0 : v i * v i = 0 := by
      have hle := Finset.single_le_sum (f := fun j => v j * v j)
        (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
      have hge := mul_self_nonneg (v i)
      change ∑ j, v j * v j = 0 at h
      linarith
    exact mul_self_eq_zero.mp h0
  · rintro rfl; simp [vecNormSq]

lemma vecNormSq_pos {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < vecNormSq v :=
  lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm (mt vecNormSq_eq_zero.mp hv))

lemma vecNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma vecNorm_pos {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < vecNorm v :=
  Real.sqrt_pos.mpr (vecNormSq_pos hv)

lemma vecNorm_sq {d : ℕ} (v : Fin d → ℝ) : vecNorm v ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

lemma abs_dotProduct_le_vecNorm {d : ℕ} (v w : Fin d → ℝ) :
    |dotProduct v w| ≤ vecNorm v * vecNorm w := by
  have hcs : (dotProduct v w) ^ 2 ≤ vecNormSq v * vecNormSq w := by
    unfold vecNormSq dotProduct
    simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  have hsq : |dotProduct v w| ^ 2 ≤ (vecNorm v * vecNorm w) ^ 2 := by
    rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]
    exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (vecNorm_nonneg v) (vecNorm_nonneg w))

lemma vecNormSq_add_of_orth {d : ℕ} {x y : Fin d → ℝ} (h : dotProduct x y = 0) :
    vecNormSq (x + y) = vecNormSq x + vecNormSq y := by
  unfold vecNormSq
  rw [dotProduct_add, add_dotProduct, add_dotProduct, h, dotProduct_comm y x, h]
  ring

lemma vecNormSq_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    vecNormSq (c • v) = c ^ 2 * vecNormSq v := by
  unfold vecNormSq
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma vecNorm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    vecNorm (x + y) ≤ vecNorm x + vecNorm y := by
  have hsq : vecNormSq (x + y) ≤ (vecNorm x + vecNorm y) ^ 2 := by
    have h1 : vecNormSq (x + y) = vecNormSq x + 2 * dotProduct x y + vecNormSq y := by
      unfold vecNormSq
      rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm y x]
      ring
    have h2 : dotProduct x y ≤ vecNorm x * vecNorm y :=
      le_trans (le_abs_self _) (abs_dotProduct_le_vecNorm x y)
    rw [add_sq, vecNorm_sq, vecNorm_sq]
    linarith
  have hsq' : vecNorm (x + y) ^ 2 ≤ (vecNorm x + vecNorm y) ^ 2 := by
    rw [vecNorm_sq]; exact hsq
  exact le_of_sq_le_sq hsq' (add_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y))

lemma sqrt_add_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  rw [Real.sqrt_le_left (add_nonneg ha hb)]
  nlinarith

noncomputable def gramMat {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  A * A.transpose

lemma gramMat_posDef {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ}
    (hA : LinearIndependent ℝ (fun i => A i)) :
    (gramMat A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp [gramMat, Matrix.mul_apply, mul_comm]
  · intro x hx
    have h1 : dotProduct (star x) (Matrix.mulVec (gramMat A) x) =
        vecNormSq (Matrix.mulVec A.transpose x) := by
      simp only [star_trivial, gramMat, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.mulVec_transpose, vecNormSq]
    rw [h1]
    apply vecNormSq_pos
    intro h0
    have hcomb : ∑ i, x i • A i = 0 := by
      ext j
      have hj := congrFun h0 j
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hj
    have hx0 := Fintype.linearIndependent_iff.mp hA x hcomb
    exact hx (funext hx0)

lemma gramMat_det_ge_one_of_int {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℤ}
    (hA : LinearIndependent ℝ (fun i => A.map (Int.cast : ℤ → ℝ) i)) :
    (1 : ℝ) ≤ (gramMat (A.map (Int.cast : ℤ → ℝ))).det := by
  have hpos : 0 < (gramMat (A.map (Int.cast : ℤ → ℝ))).det :=
    (gramMat_posDef hA).det_pos
  have hint : (gramMat (A.map (Int.cast : ℤ → ℝ))).det = (((A * A.transpose).det : ℤ) : ℝ) := by
    have hm : gramMat (A.map (Int.cast : ℤ → ℝ)) =
        (A * A.transpose).map (Int.castRingHom ℝ) := by
      unfold gramMat
      rw [Matrix.map_mul]
      congr 1
    rw [hm]
    exact (RingHom.map_det (Int.castRingHom ℝ) (A * A.transpose)).symm
  rw [hint] at hpos ⊢
  have hz : (0 : ℤ) < (A * A.transpose).det := by exact_mod_cast hpos
  exact_mod_cast (show (1 : ℤ) ≤ (A * A.transpose).det by omega)

noncomputable def projVec {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  Matrix.mulVec A.transpose (Matrix.mulVec (gramMat A)⁻¹ (Matrix.mulVec A u))

lemma projVec_mem_rowspan {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) (u : Fin d → ℝ) :
    projVec A u ∈ Submodule.span ℝ (Set.range (fun i => A i)) := by
  have heq : projVec A u = ∑ i : Fin k, (Matrix.mulVec (gramMat A)⁻¹ (Matrix.mulVec A u)) i • A i := by
    ext j
    simp [projVec, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma mulVec_projVec {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ}
    (hA : LinearIndependent ℝ (fun i => A i)) (u : Fin d → ℝ) :
    Matrix.mulVec A (projVec A u) = Matrix.mulVec A u := by
  have hdet : IsUnit (gramMat A).det := isUnit_iff_ne_zero.mpr (gramMat_posDef hA).det_pos.ne'
  unfold projVec
  rw [Matrix.mulVec_mulVec, show A * A.transpose = gramMat A from rfl,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

lemma mulVec_orth_projVec {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ}
    (hA : LinearIndependent ℝ (fun i => A i)) (u : Fin d → ℝ) :
    Matrix.mulVec A (u - projVec A u) = 0 := by
  rw [Matrix.mulVec_sub, mulVec_projVec hA, sub_self]

lemma dotProduct_rowspan_orth {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ}
    (_hA : LinearIndependent ℝ (fun i => A i)) {w z : Fin d → ℝ}
    (hw : w ∈ Submodule.span ℝ (Set.range (fun i => A i))) (hz : Matrix.mulVec A z = 0) :
    dotProduct w z = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    exact congrFun hz i
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]

lemma dotProduct_projVec_orth {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ}
    (hA : LinearIndependent ℝ (fun i => A i)) (u : Fin d → ℝ) :
    dotProduct (projVec A u) (u - projVec A u) = 0 :=
  dotProduct_rowspan_orth hA (projVec_mem_rowspan A u) (mulVec_orth_projVec hA u)

lemma vecNormSq_eq_proj_add_orth {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ}
    (hA : LinearIndependent ℝ (fun i => A i)) (u : Fin d → ℝ) :
    vecNormSq u = vecNormSq (projVec A u) + vecNormSq (u - projVec A u) := by
  have h := vecNormSq_add_of_orth (dotProduct_projVec_orth hA u)
  simpa [add_sub_cancel] using h

lemma vecNorm_projVec_le {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ}
    (hA : LinearIndependent ℝ (fun i => A i)) (u : Fin d → ℝ) :
    vecNorm (projVec A u) ≤ vecNorm u := by
  apply Real.sqrt_le_sqrt
  linarith [vecNormSq_eq_proj_add_orth hA u, vecNormSq_nonneg (u - projVec A u)]

lemma vecNorm_orth_le {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ}
    (hA : LinearIndependent ℝ (fun i => A i)) (u : Fin d → ℝ) :
    vecNorm (u - projVec A u) ≤ vecNorm u := by
  apply Real.sqrt_le_sqrt
  linarith [vecNormSq_eq_proj_add_orth hA u, vecNormSq_nonneg (projVec A u)]

lemma abs_dotProduct_le_of_mem_rowspan {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ}
    (hA : LinearIndependent ℝ (fun i => A i)) {w : Fin d → ℝ}
    (hw : w ∈ Submodule.span ℝ (Set.range (fun i => A i))) (u : Fin d → ℝ) :
    |dotProduct w u| ≤ vecNorm w * vecNorm (projVec A u) := by
  have horth : dotProduct w (u - projVec A u) = 0 :=
    dotProduct_rowspan_orth hA hw (mulVec_orth_projVec hA u)
  have heq : dotProduct w u = dotProduct w (projVec A u) := by
    have h1 := dotProduct_sub w u (projVec A u)
    linarith
  rw [heq]
  exact abs_dotProduct_le_vecNorm w (projVec A u)

lemma projVec_eq_self_of_square {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : LinearIndependent ℝ (fun i => A i)) (u : Fin d → ℝ) :
    projVec A u = u := by
  have hdet : IsUnit A.det := by
    have hG : (gramMat A).det = A.det * A.det := by
      unfold gramMat; rw [Matrix.det_mul, Matrix.det_transpose]
    have hpos := (gramMat_posDef hA).det_pos
    rw [hG] at hpos
    exact isUnit_iff_ne_zero.mpr (by intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos)
  have h0 := mulVec_orth_projVec hA u
  have h1 := congrArg (fun v => Matrix.mulVec A⁻¹ v) h0
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact (sub_eq_zero.mp h1).symm

noncomputable def appendRow {k d : ℕ} {α : Type*}
    (A : Matrix (Fin k) (Fin d) α) (v : Fin d → α) : Matrix (Fin (k + 1)) (Fin d) α :=
  Matrix.of fun i j => if h : i.val < k then A ⟨i.val, h⟩ j else v j

lemma appendRow_last {k d : ℕ} {α : Type*} (A : Matrix (Fin k) (Fin d) α) (v : Fin d → α) :
    appendRow A v (Fin.last k) = v := by
  ext j
  simp [appendRow]

lemma appendRow_castSucc {k d : ℕ} {α : Type*} (A : Matrix (Fin k) (Fin d) α) (v : Fin d → α)
    (i : Fin k) :
    appendRow A v i.castSucc = A i := by
  ext j
  simp [appendRow, i.isLt]

lemma appendRow_map {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℤ) (v : Fin d → ℤ) :
    (appendRow A v).map (Int.cast : ℤ → ℝ) =
      appendRow (A.map (Int.cast : ℤ → ℝ)) (fun j => (v j : ℝ)) := by
  ext i j
  refine Fin.lastCases ?_ ?_ i
  · change ((appendRow A v (Fin.last k) j : ℤ) : ℝ) =
      appendRow (A.map (Int.cast : ℤ → ℝ)) (fun j => (v j : ℝ)) (Fin.last k) j
    rw [appendRow_last, appendRow_last]
  · intro i'
    change ((appendRow A v i'.castSucc j : ℤ) : ℝ) =
      appendRow (A.map (Int.cast : ℤ → ℝ)) (fun j => (v j : ℝ)) i'.castSucc j
    rw [appendRow_castSucc, appendRow_castSucc]; rfl

lemma appendRow_linearIndependent {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ} {v : Fin d → ℝ}
    (hA : LinearIndependent ℝ (fun i => A i))
    (hv : v ∉ Submodule.span ℝ (Set.range (fun i => A i))) :
    LinearIndependent ℝ (fun i => appendRow A v i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∑ i : Fin (k + 1), c i • appendRow A v i =
      (∑ i : Fin k, c i.castSucc • A i) + c (Fin.last k) • v := by
    rw [Fin.sum_univ_castSucc]
    simp only [appendRow_castSucc, appendRow_last]
  rw [hsum] at hc
  have hlast : c (Fin.last k) = 0 := by
    by_contra hne
    have hvmem : v ∈ Submodule.span ℝ (Set.range (fun i => A i)) := by
      have heq : v = (c (Fin.last k))⁻¹ • (-(∑ i : Fin k, c i.castSucc • A i)) := by
        have h1 : c (Fin.last k) • v = -(∑ i : Fin k, c i.castSucc • A i) :=
          eq_neg_of_add_eq_zero_right hc
        rw [← h1, inv_smul_smul₀ hne]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
    exact hv hvmem
  rw [hlast, zero_smul, add_zero] at hc
  have hprev := Fintype.linearIndependent_iff.mp hA (fun i => c i.castSucc) hc
  intro i
  refine Fin.lastCases hlast hprev i

lemma gramMat_appendRow_det {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ} {v : Fin d → ℝ}
    (hA : LinearIndependent ℝ (fun i => A i)) :
    (gramMat (appendRow A v)).det = (gramMat A).det * vecNormSq (v - projVec A v) := by
  let e1 : Unit ≃ Fin 1 := ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun i => Subsingleton.elim _ _⟩
  let e : Fin k ⊕ Unit ≃ Fin (k + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin k)) e1).trans finSumFinEquiv
  have hdet_eq : (gramMat (appendRow A v)).det =
      ((gramMat (appendRow A v)).submatrix e e).det := (Matrix.det_submatrix_equiv_self e _).symm
  rw [hdet_eq]
  set G := gramMat A
  set b : Fin k → ℝ := Matrix.mulVec A v
  have hblock : (gramMat (appendRow A v)).submatrix e e =
      Matrix.fromBlocks G (Matrix.of fun i (_ : Unit) => b i) (Matrix.of fun (_ : Unit) j => b j)
        (Matrix.of fun (_ _ : Unit) => vecNormSq v) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hi : e (Sum.inl i) = i.castSucc := by ext; simp [e, finSumFinEquiv_apply_left]
        have hj : e (Sum.inl j) = j.castSucc := by ext; simp [e, finSumFinEquiv_apply_left]
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, hi, hj, gramMat,
          Matrix.mul_apply, Matrix.transpose_apply, G]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [show appendRow A v i.castSucc c = A i c from congrFun (appendRow_castSucc A v i) c,
          show appendRow A v j.castSucc c = A j c from congrFun (appendRow_castSucc A v j) c]
      | inr j =>
        have hi : e (Sum.inl i) = i.castSucc := by ext; simp [e, finSumFinEquiv_apply_left]
        have hj : e (Sum.inr j) = Fin.last k := by
          ext; simp [e, e1, finSumFinEquiv_apply_right]
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, hi, hj,
          gramMat, Matrix.mul_apply, Matrix.transpose_apply, b, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [show appendRow A v i.castSucc c = A i c from congrFun (appendRow_castSucc A v i) c,
          show appendRow A v (Fin.last k) c = v c from congrFun (appendRow_last A v) c]
    | inr i =>
      cases j with
      | inl j =>
        have hi : e (Sum.inr i) = Fin.last k := by
          ext; simp [e, e1, finSumFinEquiv_apply_right]
        have hj : e (Sum.inl j) = j.castSucc := by ext; simp [e, finSumFinEquiv_apply_left]
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, hi, hj,
          gramMat, Matrix.mul_apply, Matrix.transpose_apply, b, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [show appendRow A v (Fin.last k) c = v c from congrFun (appendRow_last A v) c,
          show appendRow A v j.castSucc c = A j c from congrFun (appendRow_castSucc A v j) c,
          mul_comm]
      | inr j =>
        have hi : e (Sum.inr i) = Fin.last k := by
          ext; simp [e, e1, finSumFinEquiv_apply_right]
        have hj : e (Sum.inr j) = Fin.last k := by
          ext; simp [e, e1, finSumFinEquiv_apply_right]
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, hi,
          gramMat, Matrix.mul_apply, Matrix.transpose_apply, vecNormSq, dotProduct]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [show appendRow A v (Fin.last k) c = v c from congrFun (appendRow_last A v) c]
  rw [hblock]
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr (gramMat_posDef hA).det_pos.ne'
  let _ : Invertible G := Matrix.invertibleOfIsUnitDet G hG_unit
  rw [Matrix.det_fromBlocks₁₁]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.invOf_eq_nonsing_inv]
  have hquad : ∑ x : Fin k, (∑ x_1 : Fin k, b x_1 * G⁻¹ x_1 x) * b x =
      vecNormSq (projVec A v) := by
    have h1 : dotProduct (projVec A v) v = vecNormSq (projVec A v) := by
      have h2 := dotProduct_projVec_orth hA v
      rw [dotProduct_sub] at h2
      linarith [show dotProduct (projVec A v) (projVec A v) = vecNormSq (projVec A v) from rfl]
    rw [← h1]
    have hsym : G⁻¹.transpose = G⁻¹ := by
      have hGt : G.transpose = G := by
        ext i j; simp [G, gramMat, Matrix.mul_apply, mul_comm]
      rw [Matrix.transpose_nonsing_inv, hGt]
    have h2 : dotProduct (projVec A v) v = dotProduct (Matrix.mulVec G⁻¹ b) b := by
      unfold projVec
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [h2]
    unfold dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hxy : G⁻¹ x y = G⁻¹ y x := by
      have := congrFun (congrFun hsym y) x
      simpa using this
    rw [hxy, mul_comm]
  rw [hquad]
  linarith [vecNormSq_eq_proj_add_orth hA v]

lemma projVec_appendRow_eq {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ} {v : Fin d → ℝ}
    (hA : LinearIndependent ℝ (fun i => A i))
    (hv : v ∉ Submodule.span ℝ (Set.range (fun i => A i))) (u : Fin d → ℝ) :
    let v_perp := v - projVec A v
    projVec (appendRow A v) u =
      projVec A u + (dotProduct v_perp u / vecNormSq v_perp) • v_perp := by
  dsimp only
  set v_perp := v - projVec A v
  have hv_perp_ne : v_perp ≠ 0 := by
    intro h0
    have heq : v = projVec A v := sub_eq_zero.mp h0
    exact hv (heq ▸ projVec_mem_rowspan A v)
  have hv_perp_pos : 0 < vecNormSq v_perp := vecNormSq_pos hv_perp_ne
  set w := projVec A u + (dotProduct v_perp u / vecNormSq v_perp) • v_perp
  have hA' := appendRow_linearIndependent hA hv
  have hsub : Submodule.span ℝ (Set.range (fun i => A i)) ≤
      Submodule.span ℝ (Set.range (fun i => appendRow A v i)) := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, appendRow_castSucc A v i⟩
  have hv_mem : v ∈ Submodule.span ℝ (Set.range (fun i => appendRow A v i)) :=
    Submodule.subset_span ⟨Fin.last k, appendRow_last A v⟩
  have hw_mem : w ∈ Submodule.span ℝ (Set.range (fun i => appendRow A v i)) :=
    Submodule.add_mem _ (hsub (projVec_mem_rowspan A u))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ hv_mem (hsub (projVec_mem_rowspan A v))))
  have horth_w : Matrix.mulVec (appendRow A v) (u - w) = 0 := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · change dotProduct (appendRow A v (Fin.last k)) (u - w) = 0
      rw [appendRow_last]
      have hdecomp : v = projVec A v + v_perp := by simp [v_perp]
      have h1 : dotProduct (projVec A v) (u - w) = 0 := by
        have hAw : Matrix.mulVec A (u - w) = 0 := by
          rw [show u - w = (u - projVec A u) - (dotProduct v_perp u / vecNormSq v_perp) • v_perp by
            dsimp only [w]; abel]
          rw [Matrix.mulVec_sub, mulVec_orth_projVec hA, Matrix.mulVec_smul,
            mulVec_orth_projVec hA, smul_zero, sub_self]
        exact dotProduct_rowspan_orth hA (projVec_mem_rowspan A v) hAw
      have h2 : dotProduct v_perp (projVec A u) = 0 := by
        rw [dotProduct_comm]
        exact dotProduct_rowspan_orth hA (projVec_mem_rowspan A u) (mulVec_orth_projVec hA v)
      have h3 : dotProduct v_perp (u - w) = 0 := by
        dsimp only [w]
        rw [dotProduct_sub, dotProduct_add, h2, zero_add, dotProduct_smul, smul_eq_mul]
        change dotProduct v_perp u - dotProduct v_perp u / vecNormSq v_perp * vecNormSq v_perp = 0
        rw [div_mul_cancel₀ _ hv_perp_pos.ne', sub_self]
      rw [hdecomp, add_dotProduct, h1, h3, zero_add]
    · intro j
      change dotProduct (appendRow A v j.castSucc) (u - w) = 0
      rw [appendRow_castSucc]
      have hAw : Matrix.mulVec A (u - w) = 0 := by
        rw [show u - w = (u - projVec A u) - (dotProduct v_perp u / vecNormSq v_perp) • v_perp by
          dsimp only [w]; abel]
        rw [Matrix.mulVec_sub, mulVec_orth_projVec hA, Matrix.mulVec_smul,
          mulVec_orth_projVec hA, smul_zero, sub_self]
      exact congrFun hAw j
  have hdiff_orth : Matrix.mulVec (appendRow A v) (projVec (appendRow A v) u - w) = 0 := by
    rw [show projVec (appendRow A v) u - w = (u - w) - (u - projVec (appendRow A v) u) by abel,
      Matrix.mulVec_sub, horth_w, mulVec_orth_projVec hA', sub_self]
  have hdiff_mem : projVec (appendRow A v) u - w ∈
      Submodule.span ℝ (Set.range (fun i => appendRow A v i)) :=
    Submodule.sub_mem _ (projVec_mem_rowspan _ _) hw_mem
  have hzero : vecNormSq (projVec (appendRow A v) u - w) = 0 :=
    dotProduct_rowspan_orth hA' hdiff_mem hdiff_orth
  exact sub_eq_zero.mp (vecNormSq_eq_zero.mp hzero)

noncomputable def matH {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  Real.sqrt (gramMat A).det

noncomputable def matPhi {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) (u : Fin d → ℝ) : ℝ :=
  matH A * vecNorm (projVec A u)

lemma matH_appendRow_le {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ} {v : Fin d → ℝ}
    (hA : LinearIndependent ℝ (fun i => A i)) :
    matH (appendRow A v) ≤ matH A * vecNorm v := by
  unfold matH
  rw [gramMat_appendRow_det hA, Real.sqrt_mul (gramMat_posDef hA).det_pos.le]
  exact mul_le_mul_of_nonneg_left (vecNorm_orth_le hA v) (Real.sqrt_nonneg _)

lemma matPhi_appendRow_le {k d : ℕ} {A : Matrix (Fin k) (Fin d) ℝ} {v : Fin d → ℝ}
    (hA : LinearIndependent ℝ (fun i => A i))
    (hv : v ∉ Submodule.span ℝ (Set.range (fun i => A i))) (u : Fin d → ℝ) :
    matPhi (appendRow A v) u ≤
      2 * vecNorm v * matPhi A u + matH A * |dotProduct v u| := by
  set v_perp := v - projVec A v
  have hv_perp_ne : v_perp ≠ 0 := by
    intro h0
    exact hv ((sub_eq_zero.mp h0) ▸ projVec_mem_rowspan A v)
  have hv_perp_pos : 0 < vecNormSq v_perp := vecNormSq_pos hv_perp_ne
  have hdet_pos : 0 < (gramMat A).det := (gramMat_posDef hA).det_pos
  have hH_eq : matH (appendRow A v) = matH A * vecNorm v_perp := by
    unfold matH vecNorm
    rw [gramMat_appendRow_det hA, Real.sqrt_mul hdet_pos.le]
  have horth_uv : dotProduct (projVec A u) v_perp = 0 :=
    dotProduct_rowspan_orth hA (projVec_mem_rowspan A u) (mulVec_orth_projVec hA v)
  have hnorm_sq : vecNormSq (projVec (appendRow A v) u) =
      vecNormSq (projVec A u) + (dotProduct v_perp u) ^ 2 / vecNormSq v_perp := by
    rw [projVec_appendRow_eq hA hv u, vecNormSq_add_of_orth]
    · rw [vecNormSq_smul]
      have hdiv : (dotProduct v_perp u / vecNormSq v_perp) ^ 2 * vecNormSq v_perp =
          (dotProduct v_perp u) ^ 2 / vecNormSq v_perp := by
        rw [div_pow]
        field_simp [hv_perp_pos.ne']
      rw [hdiv]
    · rw [dotProduct_smul, horth_uv, smul_zero]
  have hphi_eq : matPhi (appendRow A v) u =
      Real.sqrt ((matH A * vecNorm v_perp * vecNorm (projVec A u)) ^ 2 +
        (matH A * |dotProduct v_perp u|) ^ 2) := by
    unfold matPhi
    rw [hH_eq]
    have hlhs_nn : 0 ≤ matH A * vecNorm v_perp * vecNorm (projVec (appendRow A v) u) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _)) (vecNorm_nonneg _)
    rw [← Real.sqrt_sq hlhs_nn]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, vecNorm_sq, vecNorm_sq, vecNorm_sq,
      hnorm_sq, sq_abs]
    field_simp [hv_perp_pos.ne']
  rw [hphi_eq]
  have h1 : Real.sqrt ((matH A * vecNorm v_perp * vecNorm (projVec A u)) ^ 2 +
      (matH A * |dotProduct v_perp u|) ^ 2) ≤
      matH A * vecNorm v_perp * vecNorm (projVec A u) + matH A * |dotProduct v_perp u| :=
    sqrt_add_sq_le
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _)) (vecNorm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  have h2 : |dotProduct v_perp u| ≤ |dotProduct v u| + vecNorm v * vecNorm (projVec A u) := by
    have hsub : dotProduct v_perp u = dotProduct v u - dotProduct (projVec A v) u :=
      sub_dotProduct v (projVec A v) u
    have htri : |dotProduct v_perp u| ≤ |dotProduct v u| + |dotProduct (projVec A v) u| := by
      rw [hsub]; exact abs_sub _ _
    have hproj_b : |dotProduct (projVec A v) u| ≤ vecNorm (projVec A v) * vecNorm (projVec A u) :=
      abs_dotProduct_le_of_mem_rowspan hA (projVec_mem_rowspan A v) u
    have hle := mul_le_mul_of_nonneg_right (vecNorm_projVec_le hA v) (vecNorm_nonneg (projVec A u))
    linarith
  have h3 : matH A * vecNorm v_perp * vecNorm (projVec A u) ≤ vecNorm v * matPhi A u := by
    unfold matPhi
    have hle := vecNorm_orth_le hA v
    have hnn : 0 ≤ matH A * vecNorm (projVec A u) := mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _)
    nlinarith
  have h4 : matH A * |dotProduct v_perp u| ≤ matH A * |dotProduct v u| + vecNorm v * matPhi A u := by
    unfold matPhi matH
    have := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (gramMat A).det)
    linarith
  linarith

noncomputable def nestMu (τ₁ τ₂ σ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
    let μ := nestMu τ₁ τ₂ σ j
    let γ := (τ₂ - μ * σ) / (τ₁ + σ)
    (μ + 1 - γ) / γ

lemma nestMu_ideal (τ σ : ℝ) (hσ : 0 < σ) :
    ∀ j : ℕ, (j : ℝ) * σ < τ →
      nestMu τ τ σ j = (j : ℝ) * σ / (τ - ((j : ℝ) - 1) * σ) := by
  intro j
  induction j with
  | zero => intro _; simp [nestMu]
  | succ j ih =>
    intro hlt
    have hlt' : (j : ℝ) * σ < τ := by push_cast at hlt; linarith
    have hτ_pos : 0 < τ := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hσ.le) hlt'
    have hj := ih hlt'
    have hden1 : τ - ((j : ℝ) - 1) * σ ≠ 0 := by linarith
    have hden2 : τ - (j : ℝ) * σ ≠ 0 := by linarith
    have hden3 : τ + σ ≠ 0 := by linarith
    simp only [nestMu, hj]
    have hγ : (τ - (j : ℝ) * σ / (τ - ((j : ℝ) - 1) * σ) * σ) / (τ + σ) =
        (τ - (j : ℝ) * σ) / (τ - ((j : ℝ) - 1) * σ) := by
      rw [div_eq_div_iff hden3 hden1, sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hden1]
      ring
    rw [hγ]
    push_cast
    rw [show τ - ((j : ℝ) + 1 - 1) * σ = τ - (j : ℝ) * σ by ring]
    have h1 : ((j : ℝ) * σ / (τ - ((j : ℝ) - 1) * σ) + 1 -
        (τ - (j : ℝ) * σ) / (τ - ((j : ℝ) - 1) * σ)) * (τ - ((j : ℝ) - 1) * σ) =
        ((j : ℝ) + 1) * σ := by
      rw [sub_mul, add_mul, div_mul_cancel₀ _ hden1, div_mul_cancel₀ _ hden1]
      ring
    rw [div_eq_div_iff (div_ne_zero hden2 hden1) hden2]
    have h2 : ((j : ℝ) * σ / (τ - ((j : ℝ) - 1) * σ) + 1 -
        (τ - (j : ℝ) * σ) / (τ - ((j : ℝ) - 1) * σ)) * (τ - (j : ℝ) * σ) =
        ((j : ℝ) + 1) * σ * ((τ - (j : ℝ) * σ) / (τ - ((j : ℝ) - 1) * σ)) := by
      have := congrArg (fun x => x * ((τ - (j : ℝ) * σ) / (τ - ((j : ℝ) - 1) * σ))) h1
      have hl : ((j : ℝ) * σ / (τ - ((j : ℝ) - 1) * σ) + 1 -
          (τ - (j : ℝ) * σ) / (τ - ((j : ℝ) - 1) * σ)) * (τ - ((j : ℝ) - 1) * σ) *
          ((τ - (j : ℝ) * σ) / (τ - ((j : ℝ) - 1) * σ)) =
          ((j : ℝ) * σ / (τ - ((j : ℝ) - 1) * σ) + 1 -
          (τ - (j : ℝ) * σ) / (τ - ((j : ℝ) - 1) * σ)) * (τ - (j : ℝ) * σ) := by
        rw [mul_assoc, mul_div_cancel₀ _ hden1]
      rw [hl] at this
      exact this
    exact h2

lemma nestMu_continuousAt (τ σ : ℝ) (hσ : 0 < σ) :
    ∀ j : ℕ, (j : ℝ) * σ < τ →
      ContinuousAt (fun ε : ℝ => nestMu (τ + ε) (τ - ε) (σ + ε) j) 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [nestMu]
    exact continuousAt_const
  | succ j ih =>
    intro hlt
    have hlt' : (j : ℝ) * σ < τ := by push_cast at hlt; linarith
    have hτ_pos : 0 < τ := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hσ.le) hlt'
    have hcont_j := ih hlt'
    have hval_j : nestMu (τ + 0) (τ - 0) (σ + 0) j = (j : ℝ) * σ / (τ - ((j : ℝ) - 1) * σ) := by
      simpa using nestMu_ideal τ σ hσ j hlt'
    have hden1 : τ - ((j : ℝ) - 1) * σ > 0 := by linarith
    have hden2 : τ - (j : ℝ) * σ > 0 := by linarith
    have hden3 : τ + σ > 0 := by linarith
    have hγ_cont : ContinuousAt
        (fun ε : ℝ => ((τ - ε) - nestMu (τ + ε) (τ - ε) (σ + ε) j * (σ + ε)) / ((τ + ε) + (σ + ε))) 0 := by
      refine ContinuousAt.div ?_ ?_ (show (τ + 0) + (σ + 0) ≠ 0 by linarith)
      · exact (continuousAt_const.sub continuousAt_id).sub
          (hcont_j.mul (continuousAt_const.add continuousAt_id))
      · exact (continuousAt_const.add continuousAt_id).add (continuousAt_const.add continuousAt_id)
    have hγ_val : ((τ - 0) - nestMu (τ + 0) (τ - 0) (σ + 0) j * (σ + 0)) / ((τ + 0) + (σ + 0)) =
        (τ - (j : ℝ) * σ) / (τ - ((j : ℝ) - 1) * σ) := by
      rw [hval_j]
      simp only [sub_zero, add_zero]
      rw [div_eq_div_iff hden3.ne' hden1.ne', sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hden1.ne']
      ring
    have hγ_pos : 0 < ((τ - 0) - nestMu (τ + 0) (τ - 0) (σ + 0) j * (σ + 0)) / ((τ + 0) + (σ + 0)) := by
      rw [hγ_val]
      exact div_pos hden2 hden1
    simp only [nestMu]
    exact ((hcont_j.add continuousAt_const).sub hγ_cont).div hγ_cont hγ_pos.ne'

lemma nest_exists_eps {d : ℕ} {τ σ : ℝ} (hd : 1 ≤ d) (hσ : 0 < σ)
    (hcontra : ((d - 1 : ℕ) : ℝ) * σ < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < τ / 2 ∧
      (∀ j < d, 0 ≤ nestMu (τ + ε) (τ - ε) (σ + ε) j) ∧
      (∀ j < d,
        let μ := nestMu (τ + ε) (τ - ε) (σ + ε) j
        0 < (τ - ε - μ * (σ + ε)) / (τ + ε + (σ + ε)) ∧
        (τ - ε - μ * (σ + ε)) / (τ + ε + (σ + ε)) < 1) ∧
      nestMu (τ + ε) (τ - ε) (σ + ε) (d - 1) * (σ + ε) < τ - ε := by
  have hτ_pos : 0 < τ := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hσ.le) hcontra
  have hcond : ∀ j < d, ∀ᶠ ε in nhds (0 : ℝ),
      0 ≤ nestMu (τ + ε) (τ - ε) (σ + ε) j ∧
      0 < (τ - ε - nestMu (τ + ε) (τ - ε) (σ + ε) j * (σ + ε)) / (τ + ε + (σ + ε)) ∧
      (τ - ε - nestMu (τ + ε) (τ - ε) (σ + ε) j * (σ + ε)) / (τ + ε + (σ + ε)) < 1 := by
    intro j hj
    have hlt_j : (j : ℝ) * σ < τ := by
      have hle : (j : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ d - 1)
      nlinarith
    have hcont := nestMu_continuousAt τ σ hσ j hlt_j
    have hval : nestMu (τ + 0) (τ - 0) (σ + 0) j = (j : ℝ) * σ / (τ - ((j : ℝ) - 1) * σ) := by
      simpa using nestMu_ideal τ σ hσ j hlt_j
    have hden1 : 0 < τ - ((j : ℝ) - 1) * σ := by linarith
    have hden2 : 0 < τ - (j : ℝ) * σ := by linarith
    have hden3 : 0 < τ + σ := by linarith
    have hγ_cont : ContinuousAt
        (fun ε : ℝ => ((τ - ε) - nestMu (τ + ε) (τ - ε) (σ + ε) j * (σ + ε)) / ((τ + ε) + (σ + ε))) 0 := by
      refine ContinuousAt.div ?_ ?_ (show (τ + 0) + (σ + 0) ≠ 0 by linarith)
      · exact (continuousAt_const.sub continuousAt_id).sub
          (hcont.mul (continuousAt_const.add continuousAt_id))
      · exact (continuousAt_const.add continuousAt_id).add (continuousAt_const.add continuousAt_id)
    have hγ_val : ((τ - 0) - nestMu (τ + 0) (τ - 0) (σ + 0) j * (σ + 0)) / ((τ + 0) + (σ + 0)) =
        (τ - (j : ℝ) * σ) / (τ - ((j : ℝ) - 1) * σ) := by
      rw [hval]; simp only [sub_zero, add_zero]
      rw [div_eq_div_iff hden3.ne' hden1.ne', sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hden1.ne']
      ring
    have hγ_pos : 0 < ((τ - 0) - nestMu (τ + 0) (τ - 0) (σ + 0) j * (σ + 0)) / ((τ + 0) + (σ + 0)) := by
      rw [hγ_val]; exact div_pos hden2 hden1
    have hγ_lt1 : ((τ - 0) - nestMu (τ + 0) (τ - 0) (σ + 0) j * (σ + 0)) / ((τ + 0) + (σ + 0)) < 1 := by
      rw [hγ_val, div_lt_one hden1]; linarith
    have hmu_nn : ∀ᶠ ε in nhds (0 : ℝ), 0 ≤ nestMu (τ + ε) (τ - ε) (σ + ε) j := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact Filter.Eventually.of_forall fun _ => by simp [nestMu]
      · have hpos : 0 < nestMu (τ + 0) (τ - 0) (σ + 0) j := by
          rw [hval]
          have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hjpos
          exact div_pos (mul_pos this hσ) hden1
        exact (hcont.eventually (lt_mem_nhds hpos)).mono fun _ h => h.le
    exact hmu_nn.and ((hγ_cont.eventually (lt_mem_nhds hγ_pos)).and
      (hγ_cont.eventually (gt_mem_nhds hγ_lt1)))
  have hall : ∀ᶠ ε in nhds (0 : ℝ),
      ∀ j ∈ Finset.range d,
        0 ≤ nestMu (τ + ε) (τ - ε) (σ + ε) j ∧
        0 < (τ - ε - nestMu (τ + ε) (τ - ε) (σ + ε) j * (σ + ε)) / (τ + ε + (σ + ε)) ∧
        (τ - ε - nestMu (τ + ε) (τ - ε) (σ + ε) j * (σ + ε)) / (τ + ε + (σ + ε)) < 1 :=
    (Filter.eventually_all_finset (Finset.range d)).mpr fun j hj => hcond j (Finset.mem_range.mp hj)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hall
  set ε := min (δ / 2) (τ / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_dist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt : ε < τ / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hgood := hδ hε_dist
  refine ⟨ε, hε_pos, hε_lt,
    fun j hj => (hgood j (Finset.mem_range.mpr hj)).1,
    fun j hj => (hgood j (Finset.mem_range.mpr hj)).2, ?_⟩
  have hlast := (hgood (d - 1) (Finset.mem_range.mpr (by omega))).2.1
  have hden_pos : 0 < τ + ε + (σ + ε) := by linarith
  have hnum_pos : 0 < τ - ε - nestMu (τ + ε) (τ - ε) (σ + ε) (d - 1) * (σ + ε) :=
    (div_pos_iff_of_pos_right hden_pos).mp hlast
  linarith

lemma nest_core_indep {d : ℕ} (hd : 1 ≤ d) (u : Fin d → ℝ) (hu_norm : vecNorm u = 1)
    (hu_indep : ∀ w : Fin d → ℤ, w ≠ 0 → dotProduct (fun j => (w j : ℝ)) u ≠ 0)
    (v : ℕ → Fin d → ℤ) (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hform : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp ((n : ℝ) * (Real.log α - ε)) ≤ |dotProduct (fun j => (v n j : ℝ)) u| ∧
      |dotProduct (fun j => (v n j : ℝ)) u| ≤ Real.exp ((n : ℝ) * (Real.log α + ε)))
    (hcoeff : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      vecNorm (fun j => (v n j : ℝ)) ≤ Real.exp ((n : ℝ) * (Real.log β + ε))) :
    1 - Real.log α / Real.log β ≤ (d : ℝ) := by
  by_contra hlt
  push Not at hlt
  set τ : ℝ := -Real.log α
  set σ : ℝ := Real.log β
  have hτ_pos : 0 < τ := neg_pos.mpr (Real.log_neg hα0 hα1)
  have hσ_pos : 0 < σ := Real.log_pos hβ1
  have hcontra : ((d - 1 : ℕ) : ℝ) * σ < τ := by
    have h1 : (d : ℝ) - 1 < τ / σ := by
      dsimp only [τ, σ]
      have : -(Real.log α / Real.log β) = (-Real.log α) / Real.log β := (neg_div _ _).symm
      linarith
    have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one]
    rw [h2]
    exact (lt_div_iff₀ hσ_pos).mp h1
  obtain ⟨ε, hε_pos, hε_lt, hμ_nn, hγ_btwn, hlast_neg⟩ := nest_exists_eps hd hσ_pos hcontra
  set τ₁ := τ + ε
  set τ₂ := τ - ε
  set σ₁ := σ + ε
  have hτ₁_pos : 0 < τ₁ := by dsimp only [τ₁]; linarith
  have hτ₂_pos : 0 < τ₂ := by dsimp only [τ₂]; linarith
  have hσ₁_pos : 0 < σ₁ := by dsimp only [σ₁]; linarith
  set a₁ := Real.exp (-τ₁)
  set a₂ := Real.exp (-τ₂)
  set b := Real.exp σ₁
  have ha₁_pos : 0 < a₁ := Real.exp_pos _
  have ha₂_pos : 0 < a₂ := Real.exp_pos _
  have hb_pos : 0 < b := Real.exp_pos _
  have ha₁_le_a₂ : a₁ ≤ a₂ := Real.exp_le_exp.mpr (by dsimp only [τ₁, τ₂]; linarith)
  have hr_pos : 0 < a₁ / b := div_pos ha₁_pos hb_pos
  have hr_lt1 : a₁ / b < 1 := by
    rw [div_lt_one hb_pos]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hev := (hform ε hε_pos).and (hcoeff ε hε_pos)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hbound : ∀ n ≥ N₀,
      a₁ ^ n ≤ |dotProduct (fun j => (v n j : ℝ)) u| ∧
      |dotProduct (fun j => (v n j : ℝ)) u| ≤ a₂ ^ n ∧
      vecNorm (fun j => (v n j : ℝ)) ≤ b ^ n := by
    intro n hn
    have ⟨⟨hlo, hhi⟩, hco⟩ := hN₀ n hn
    have ha1p : a₁ ^ n = Real.exp ((n : ℝ) * (Real.log α - ε)) := by
      dsimp only [a₁, τ₁, τ]; rw [← Real.exp_nat_mul]; congr 1; ring
    have ha2p : a₂ ^ n = Real.exp ((n : ℝ) * (Real.log α + ε)) := by
      dsimp only [a₂, τ₂, τ]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hbp : b ^ n = Real.exp ((n : ℝ) * (Real.log β + ε)) := by
      dsimp only [b, σ₁, σ]; rw [← Real.exp_nat_mul]
    rw [ha1p, ha2p, hbp]
    exact ⟨hlo, hhi, hco⟩
  -- Key step: given any k (1 <= k <= d) and any δ > 0, there exists a full-row-rank k x d integer matrix A
  -- with matH A ^ μ(d - k) * matPhi A u < δ!
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ d →
      ∀ δ : ℝ, 0 < δ →
        ∃ A : Matrix (Fin k) (Fin d) ℤ,
          LinearIndependent ℝ (fun i => A.map (Int.cast : ℤ → ℝ) i) ∧
          matH (A.map (Int.cast : ℤ → ℝ)) ^ (nestMu τ₁ τ₂ σ₁ (d - k)) *
            matPhi (A.map (Int.cast : ℤ → ℝ)) u < δ := by
    intro k hk1 hkd
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · -- Base case k + 1 = 1
        intro δ hδ
        set μ₁ := nestMu τ₁ τ₂ σ₁ (d - 1)
        have hμ₁_nn : 0 ≤ μ₁ := hμ_nn (d - 1) (by omega)
        have hexp_neg : μ₁ * σ₁ - τ₂ < 0 := by dsimp only [μ₁]; linarith
        have htend : Filter.Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (μ₁ * σ₁ - τ₂)))
            Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (μ₁ * σ₁ - τ₂))
              Filter.atTop Filter.atBot :=
            Filter.Tendsto.atTop_mul_const_of_neg hexp_neg tendsto_natCast_atTop_atTop
          exact Real.tendsto_exp_atBot.comp h1
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ))
        set n := max N₀ N₁
        have hn0 : N₀ ≤ n := le_max_left _ _
        have hn1 : N₁ ≤ n := le_max_right _ _
        have ⟨hlo, hhi, hco⟩ := hbound n hn0
        let A : Matrix (Fin 1) (Fin d) ℤ := fun _ => v n
        have hv_ne : (fun j => (v n j : ℝ)) ≠ 0 := by
          intro h0
          rw [h0, zero_dotProduct, abs_zero] at hlo
          linarith [pow_pos ha₁_pos n]
        have hA_indep : LinearIndependent ℝ (fun i => A.map (Int.cast : ℤ → ℝ) i) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc i
          have h1 : c 0 • (fun j => (v n j : ℝ)) = 0 := by
            ext j
            have hc0 := congrFun hc j
            have hA0 : A.map (Int.cast : ℤ → ℝ) 0 j = (v n j : ℝ) := rfl
            simpa [hA0] using hc0
          rcases smul_eq_zero.mp h1 with h0 | h0
          · fin_cases i; exact h0
          · exact absurd h0 hv_ne
        refine ⟨A, hA_indep, ?_⟩
        have hG_det : (gramMat (A.map (Int.cast : ℤ → ℝ))).det =
            vecNormSq (fun j => (v n j : ℝ)) := by
          rw [Matrix.det_unique]
          rfl
        have hH_eq : matH (A.map (Int.cast : ℤ → ℝ)) = vecNorm (fun j => (v n j : ℝ)) := by
          unfold matH vecNorm; rw [hG_det]
        have hPhi_eq : matPhi (A.map (Int.cast : ℤ → ℝ)) u =
            |dotProduct (fun j => (v n j : ℝ)) u| := by
          unfold matPhi
          rw [hH_eq]
          have hv_pos : 0 < vecNormSq (fun j => (v n j : ℝ)) := vecNormSq_pos hv_ne
          have hproj : projVec (A.map (Int.cast : ℤ → ℝ)) u =
              (dotProduct (fun j => (v n j : ℝ)) u / vecNormSq (fun j => (v n j : ℝ))) •
                (fun j => (v n j : ℝ)) := by
            ext j
            have hinv : (gramMat (A.map (Int.cast : ℤ → ℝ)))⁻¹ 0 0 =
                (vecNormSq (fun j => (v n j : ℝ)))⁻¹ := by
              have h1 := Matrix.mul_nonsing_inv (gramMat (A.map (Int.cast : ℤ → ℝ)))
                (isUnit_iff_ne_zero.mpr (gramMat_posDef hA_indep).det_pos.ne')
              have h00 := congrFun (congrFun h1 0) 0
              simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
                Finset.sum_singleton, Matrix.one_apply_eq] at h00
              have hg00 : gramMat (A.map (Int.cast : ℤ → ℝ)) 0 0 =
                  vecNormSq (fun j => (v n j : ℝ)) := rfl
              rw [hg00] at h00
              exact eq_inv_of_mul_eq_one_right h00
            have hA0 : ∀ c : Fin d, A.map (Int.cast : ℤ → ℝ) 0 c = (v n c : ℝ) := fun _ => rfl
            dsimp only [projVec]
            simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
              Finset.sum_singleton, Matrix.transpose_apply, hinv, hA0, Pi.smul_apply,
              smul_eq_mul, div_eq_mul_inv]
            ring
          rw [hproj]
          unfold vecNorm
          rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div,
            abs_of_pos hv_pos]
          have hmul : Real.sqrt (vecNormSq (fun j => (v n j : ℝ))) *
              (|dotProduct (fun j => (v n j : ℝ)) u| / vecNormSq (fun j => (v n j : ℝ)) *
                Real.sqrt (vecNormSq (fun j => (v n j : ℝ)))) =
              |dotProduct (fun j => (v n j : ℝ)) u| := by
            have hsq : Real.sqrt (vecNormSq (fun j => (v n j : ℝ))) *
                Real.sqrt (vecNormSq (fun j => (v n j : ℝ))) = vecNormSq (fun j => (v n j : ℝ)) :=
              Real.mul_self_sqrt hv_pos.le
            calc Real.sqrt (vecNormSq (fun j => (v n j : ℝ))) *
                  (|dotProduct (fun j => (v n j : ℝ)) u| / vecNormSq (fun j => (v n j : ℝ)) *
                    Real.sqrt (vecNormSq (fun j => (v n j : ℝ))))
                = |dotProduct (fun j => (v n j : ℝ)) u| / vecNormSq (fun j => (v n j : ℝ)) *
                    (Real.sqrt (vecNormSq (fun j => (v n j : ℝ))) *
                      Real.sqrt (vecNormSq (fun j => (v n j : ℝ)))) := by ring
              _ = |dotProduct (fun j => (v n j : ℝ)) u| / vecNormSq (fun j => (v n j : ℝ)) *
                    vecNormSq (fun j => (v n j : ℝ)) := by rw [hsq]
              _ = |dotProduct (fun j => (v n j : ℝ)) u| := div_mul_cancel₀ _ hv_pos.ne'
          exact hmul
        rw [hH_eq, hPhi_eq]
        have h1 : vecNorm (fun j => (v n j : ℝ)) ^ μ₁ * |dotProduct (fun j => (v n j : ℝ)) u| ≤
            (b ^ n) ^ μ₁ * a₂ ^ n :=
          mul_le_mul (Real.rpow_le_rpow (vecNorm_nonneg _) hco hμ₁_nn) hhi
            (abs_nonneg _) (Real.rpow_nonneg (pow_nonneg hb_pos.le n) μ₁)
        have h2 : (b ^ n) ^ μ₁ * a₂ ^ n = Real.exp ((n : ℝ) * (μ₁ * σ₁ - τ₂)) := by
          dsimp only [b, a₂]
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_mul, ← Real.exp_add]
          congr 1; ring
        exact lt_of_le_of_lt (h2 ▸ h1) (hN₁ n hn1)
      · -- Inductive step k -> k + 1 (where 1 <= k and k + 1 <= d)
        intro δ hδ
        set j := d - (k + 1)
        have hj_lt : j < d := by omega
        have hj1 : d - k = j + 1 := by omega
        set μ_next := nestMu τ₁ τ₂ σ₁ j
        set γ := (τ₂ - μ_next * σ₁) / (τ₁ + σ₁)
        set μ_cur := nestMu τ₁ τ₂ σ₁ (j + 1)
        have hμ_next_nn : 0 ≤ μ_next := hμ_nn j hj_lt
        have ⟨hγ_pos, hγ_lt1⟩ := hγ_btwn j hj_lt
        have hμ_cur_eq : μ_cur = (μ_next + 1 - γ) / γ := rfl
        set C_step : ℝ := 3 * (b / a₁) ^ γ
        have hC_pos : 0 < C_step := by positivity
        set δ' : ℝ := min ((a₁ / b) ^ (N₀ + 1)) ((δ / C_step) ^ (1 / γ))
        have hδ'_pos : 0 < δ' := lt_min (pow_pos hr_pos _) (Real.rpow_pos_of_pos (div_pos hδ hC_pos) _)
        obtain ⟨A, hA_indep, hA_small⟩ := ih hkpos (by omega) δ' hδ'_pos
        rw [hj1] at hA_small
        set AR := A.map (Int.cast : ℤ → ℝ)
        have hH_ge1 : 1 ≤ matH AR := by
          unfold matH
          rw [Real.le_sqrt zero_le_one (gramMat_posDef hA_indep).det_pos.le, one_pow]
          exact gramMat_det_ge_one_of_int hA_indep
        have hH_pos : 0 < matH AR := by linarith
        have hPhi_pos : 0 < matPhi AR u := by
          unfold matPhi
          apply mul_pos hH_pos
          apply vecNorm_pos
          intro h0
          have hrow0 : Matrix.mulVec AR u = 0 := by
            rw [← mulVec_projVec hA_indep u, h0, Matrix.mulVec_zero]
          have h0_eq : dotProduct (fun c => (A ⟨0, hkpos⟩ c : ℝ)) u = 0 := congrFun hrow0 ⟨0, hkpos⟩
          have hrow_ne : A ⟨0, hkpos⟩ ≠ 0 := by
            intro hzero
            have := hA_indep.ne_zero ⟨0, hkpos⟩
            apply this
            ext c; simp [AR, hzero]
          exact hu_indep (A ⟨0, hkpos⟩) hrow_ne h0_eq
        set ratio : ℝ := matPhi AR u / matH AR
        have hratio_pos : 0 < ratio := div_pos hPhi_pos hH_pos
        have hμ_cur_nn : 0 ≤ μ_cur := hμ_nn (j + 1) (by omega)
        have hratio_lt : ratio < (a₁ / b) ^ (N₀ + 1) := by
          have h1 : ratio ≤ matPhi AR u := div_le_self hPhi_pos.le hH_ge1
          have h2 : matPhi AR u ≤ matH AR ^ μ_cur * matPhi AR u :=
            le_mul_of_one_le_left hPhi_pos.le (Real.one_le_rpow hH_ge1 hμ_cur_nn)
          exact lt_of_le_of_lt (le_trans h1 h2) (lt_of_lt_of_le hA_small (min_le_left _ _))
        -- Choose largest m with ratio < (a₁ / b)^m
        have hex_m : ∃ m : ℕ, (a₁ / b) ^ (m + 1) ≤ ratio ∧ ratio < (a₁ / b) ^ m := by
          have htend : Filter.Tendsto (fun m : ℕ => (a₁ / b) ^ m) Filter.atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
          have hex : ∃ m : ℕ, (a₁ / b) ^ m ≤ ratio := by
            obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hratio_pos)).exists
            exact ⟨m, hm.le⟩
          classical
          let m₁ := Nat.find hex
          have hm₁_le : (a₁ / b) ^ m₁ ≤ ratio := Nat.find_spec hex
          have hm₁_pos : 1 ≤ m₁ := by
            by_contra h0
            have hm0 : m₁ = 0 := by omega
            rw [hm0, pow_zero] at hm₁_le
            have : (a₁ / b) ^ (N₀ + 1) ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
            linarith
          refine ⟨m₁ - 1, ?_, ?_⟩
          · rwa [Nat.sub_add_cancel hm₁_pos]
          · exact lt_of_not_ge (Nat.find_min hex (by omega : m₁ - 1 < m₁))
        obtain ⟨m, hm_lo, hm_hi⟩ := hex_m
        have hm_ge : N₀ ≤ m := by
          by_contra hlt_m
          have hle : m + 1 ≤ N₀ + 1 := by omega
          have hpow : (a₁ / b) ^ (N₀ + 1) ≤ (a₁ / b) ^ (m + 1) :=
            pow_le_pow_of_le_one hr_pos.le hr_lt1.le hle
          linarith
        have ⟨hvm_lo, hvm_hi, hvm_co⟩ := hbound m hm_ge
        set vmR : Fin d → ℝ := fun c => (v m c : ℝ)
        have hvm_not_mem : vmR ∉ Submodule.span ℝ (Set.range (fun i => AR i)) := by
          intro hmem
          have h1 := abs_dotProduct_le_of_mem_rowspan hA_indep hmem u
          have h2 : vecNorm (projVec AR u) = ratio := by
            dsimp only [ratio]; unfold matPhi; field_simp [hH_pos.ne']
          rw [h2] at h1
          have h3 : a₁ ^ m ≤ b ^ m * ratio :=
            le_trans hvm_lo (le_trans h1 (mul_le_mul_of_nonneg_right hvm_co hratio_pos.le))
          have h4 : (a₁ / b) ^ m ≤ ratio := by
            rw [div_pow, div_le_iff₀ (pow_pos hb_pos m)]
            linarith
          linarith
        let A' : Matrix (Fin (k + 1)) (Fin d) ℤ := appendRow A (v m)
        have hA'_map : A'.map (Int.cast : ℤ → ℝ) = appendRow AR vmR := appendRow_map A (v m)
        have hA'_indep : LinearIndependent ℝ (fun i => A'.map (Int.cast : ℤ → ℝ) i) := by
          rw [hA'_map]; exact appendRow_linearIndependent hA_indep hvm_not_mem
        refine ⟨A', hA'_indep, ?_⟩
        rw [hA'_map]
        have hH'_le : matH (appendRow AR vmR) ≤ matH AR * b ^ m :=
          le_trans (matH_appendRow_le hA_indep)
            (mul_le_mul_of_nonneg_left hvm_co hH_pos.le)
        have hPhi'_le : matPhi (appendRow AR vmR) u ≤ 3 * matH AR * a₂ ^ m := by
          have h1 := matPhi_appendRow_le hA_indep hvm_not_mem u
          have h2 : vecNorm vmR * matPhi AR u ≤ b ^ m * matPhi AR u :=
            mul_le_mul_of_nonneg_right hvm_co hPhi_pos.le
          have h3 : b ^ m * matPhi AR u ≤ matH AR * a₁ ^ m := by
            have h4 : matPhi AR u = matH AR * ratio := by
              dsimp only [ratio]; field_simp [hH_pos.ne']
            rw [h4]
            have h5 : b ^ m * ratio ≤ a₁ ^ m := by
              have := mul_le_mul_of_nonneg_left hm_hi.le (pow_pos hb_pos m).le
              rw [div_pow, mul_div_cancel₀ _ (pow_pos hb_pos m).ne'] at this
              exact this
            have := mul_le_mul_of_nonneg_left h5 hH_pos.le
            linarith
          have h4 : matH AR * a₁ ^ m ≤ matH AR * a₂ ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₁_pos.le ha₁_le_a₂ m) hH_pos.le
          have h5 : matH AR * |dotProduct vmR u| ≤ matH AR * a₂ ^ m :=
            mul_le_mul_of_nonneg_left hvm_hi hH_pos.le
          linarith
        have hpow_comb : matH (appendRow AR vmR) ^ μ_next * matPhi (appendRow AR vmR) u ≤
            3 * matH AR ^ (μ_next + 1) * (b ^ μ_next * a₂) ^ m := by
          have h1 : matH (appendRow AR vmR) ^ μ_next ≤ (matH AR * b ^ m) ^ μ_next :=
            Real.rpow_le_rpow (Real.sqrt_nonneg _) hH'_le hμ_next_nn
          have h2 := mul_le_mul h1 hPhi'_le (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _))
            (Real.rpow_nonneg (mul_nonneg hH_pos.le (pow_nonneg hb_pos.le m)) μ_next)
          refine le_trans h2 (le_of_eq ?_)
          rw [Real.mul_rpow hH_pos.le (pow_nonneg hb_pos.le m),
            ← Real.rpow_natCast b m, ← Real.rpow_mul hb_pos.le, mul_comm (m : ℝ) μ_next,
            Real.rpow_mul hb_pos.le, Real.rpow_natCast, mul_pow, Real.rpow_add hH_pos,
            Real.rpow_one]
          ring
        have hbase_eq : (b ^ μ_next * a₂) ^ m = ((a₁ / b) ^ m) ^ γ := by
          have hb_exp : b ^ μ_next * a₂ = (a₁ / b) ^ γ := by
            dsimp only [b, a₁, a₂, γ]
            rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_mul]
            congr 1
            have hden : τ₁ + σ₁ ≠ 0 := by linarith
            field_simp [hden]
            ring
          rw [hb_exp, ← Real.rpow_natCast (a₁ / b) m, ← Real.rpow_natCast ((a₁ / b) ^ γ) m,
            ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hr_pos.le, mul_comm γ (m : ℝ)]
        have hratio_m : (a₁ / b) ^ m ≤ (b / a₁) * ratio := by
          have h1 : (a₁ / b) ^ (m + 1) = (a₁ / b) * (a₁ / b) ^ m := pow_succ' _ m
          rw [h1] at hm_lo
          have h2 := mul_le_mul_of_nonneg_left hm_lo (div_pos hb_pos ha₁_pos).le
          have hcancel : (b / a₁) * ((a₁ / b) * (a₁ / b) ^ m) = (a₁ / b) ^ m := by
            field_simp [ha₁_pos.ne', hb_pos.ne']
          linarith
        have hpow_γ : ((a₁ / b) ^ m) ^ γ ≤ (b / a₁) ^ γ * (matPhi AR u ^ γ / matH AR ^ γ) := by
          have h1 := Real.rpow_le_rpow (pow_nonneg hr_pos.le m) hratio_m hγ_pos.le
          rw [Real.mul_rpow (div_pos hb_pos ha₁_pos).le hratio_pos.le,
            show ratio ^ γ = matPhi AR u ^ γ / matH AR ^ γ from
              Real.div_rpow hPhi_pos.le hH_pos.le γ] at h1
          exact h1
        have hfinal : 3 * matH AR ^ (μ_next + 1) * (b ^ μ_next * a₂) ^ m ≤
            C_step * (matH AR ^ μ_cur * matPhi AR u) ^ γ := by
          rw [hbase_eq]
          have h1 := mul_le_mul_of_nonneg_left hpow_γ
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg hH_pos.le (μ_next + 1)))
          refine le_trans h1 (le_of_eq ?_)
          rw [Real.mul_rpow (Real.rpow_nonneg hH_pos.le μ_cur) hPhi_pos.le,
            ← Real.rpow_mul hH_pos.le, hμ_cur_eq, div_mul_cancel₀ _ hγ_pos.ne']
          dsimp only [C_step]
          have hH_sub : matH AR ^ (μ_next + 1) / matH AR ^ γ = matH AR ^ (μ_next + 1 - γ) :=
            (Real.rpow_sub hH_pos _ _).symm
          rw [← hH_sub]
          ring
        have hlt_δ : C_step * (matH AR ^ μ_cur * matPhi AR u) ^ γ < δ := by
          have hlt1 : matH AR ^ μ_cur * matPhi AR u < (δ / C_step) ^ (1 / γ) :=
            lt_of_lt_of_le hA_small (min_le_right _ _)
          have hlt2 := Real.rpow_lt_rpow
            (mul_nonneg (Real.rpow_nonneg hH_pos.le μ_cur) hPhi_pos.le) hlt1 hγ_pos
          rw [← Real.rpow_mul (div_pos hδ hC_pos).le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hlt2
          have hlt3 := mul_lt_mul_of_pos_left hlt2 hC_pos
          rwa [mul_div_cancel₀ _ hC_pos.ne'] at hlt3
        exact lt_of_le_of_lt (le_trans hpow_comb hfinal) hlt_δ
  -- Apply hstep at k = d with δ = 1 -> contradiction with matH A >= 1!
  obtain ⟨A, hA_indep, hA_lt1⟩ := hstep d hd le_rfl 1 zero_lt_one
  rw [Nat.sub_self, show nestMu τ₁ τ₂ σ₁ 0 = 0 from rfl, Real.rpow_zero, one_mul] at hA_lt1
  have hPhi_eq : matPhi (A.map (Int.cast : ℤ → ℝ)) u = matH (A.map (Int.cast : ℤ → ℝ)) := by
    unfold matPhi
    rw [projVec_eq_self_of_square hA_indep u, hu_norm, mul_one]
  rw [hPhi_eq] at hA_lt1
  have hH_ge1 : 1 ≤ matH (A.map (Int.cast : ℤ → ℝ)) := by
    unfold matH
    rw [Real.le_sqrt zero_le_one (gramMat_posDef hA_indep).det_pos.le, one_pow]
    exact gramMat_det_ge_one_of_int hA_indep
  linarith

theorem prove_claim_8 : Audit.A4011.claim_8 := by
  intro N θ _hN p α β hα0 hα1 hβ1 hform hcoeff
  let V := Submodule.span ℚ (Set.range θ)
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range θ)
  set d := Module.finrank ℚ V
  obtain ⟨err_f, herr_f, hform_ev⟩ := hform
  have hθ_ne : ∃ i : Fin N, θ i ≠ 0 := by
    obtain ⟨n, hne, _⟩ := hform_ev.exists
    by_contra hall
    push Not at hall
    apply hne
    simp [hall]
  have hd_pos : 1 ≤ d := by
    obtain ⟨i, hi⟩ := hθ_ne
    have hV_ne : V ≠ ⊥ := by
      intro hbot
      have hmem : θ i ∈ V := Submodule.subset_span ⟨i, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hi hmem
    have h0 : 0 < Module.finrank ℚ V := by
      by_contra hle
      have hfin0 : Module.finrank ℚ V = 0 := by omega
      exact hV_ne (Submodule.finrank_eq_zero.mp hfin0)
    exact h0
  let B := Module.finBasis ℚ V
  -- Express each θ i in basis B, clear denominators across Fin N x Fin d
  let qcoord : Fin N → Fin d → ℚ := fun i j =>
    B.repr ⟨θ i, Submodule.subset_span ⟨i, rfl⟩⟩ j
  let D : ℕ := Finset.univ.prod fun i : Fin N =>
    Finset.univ.prod fun j : Fin d => (qcoord i j).den
  have hD_pos : 0 < D :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (qcoord i j).den_pos
  have hD_dvd : ∀ i j, (qcoord i j).den ∣ D := by
    intro i j
    have h1 : (qcoord i j).den ∣ Finset.univ.prod (fun j' : Fin d => (qcoord i j').den) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h2 : Finset.univ.prod (fun j' : Fin d => (qcoord i j').den) ∣ D :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact dvd_trans h1 h2
  let acoord : Fin N → Fin d → ℤ := fun i j =>
    (qcoord i j).num * ((D / (qcoord i j).den : ℕ) : ℤ)
  have hacoord_eq : ∀ i j, (acoord i j : ℝ) = (D : ℝ) * (qcoord i j : ℝ) := by
    intro i j
    dsimp only [acoord]
    have hdvd := hD_dvd i j
    have hq : (qcoord i j : ℝ) = ((qcoord i j).num : ℝ) / ((qcoord i j).den : ℝ) := by
      exact_mod_cast (Rat.num_div_den (qcoord i j)).symm
    have hden_pos : (0 : ℝ) < ((qcoord i j).den : ℝ) := by exact_mod_cast (qcoord i j).den_pos
    have hdiv_eq : ((D / (qcoord i j).den : ℕ) : ℝ) = (D : ℝ) / ((qcoord i j).den : ℝ) := by
      rw [Nat.cast_div hdvd hden_pos.ne']
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [hq, hdiv_eq]
    ring
  let e_vec : Fin d → ℝ := fun j => ((B j : V) : ℝ) / (D : ℝ)
  have he_ne : e_vec ≠ 0 := by
    intro h0
    have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hB0 : (B ⟨0, hd_pos⟩ : V) = 0 := by
      apply Subtype.ext
      have := congrFun h0 ⟨0, hd_pos⟩
      dsimp only [e_vec] at this
      exact (div_eq_zero_iff.mp this).resolve_right hD_ne
    exact B.ne_zero ⟨0, hd_pos⟩ hB0
  have he_indep : ∀ w : Fin d → ℤ, w ≠ 0 → dotProduct (fun j => (w j : ℝ)) e_vec ≠ 0 := by
    intro w hw h0
    have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hcomb : ∑ j : Fin d, (w j : ℚ) • B j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      simp only [SetLike.val_smul, Rat.smul_def, Rat.cast_intCast]
      have h1 : ∑ j : Fin d, (w j : ℝ) * (((B j : V) : ℝ) / (D : ℝ)) = 0 := h0
      have h3 : (∑ j : Fin d, (w j : ℝ) * ((B j : V) : ℝ)) / (D : ℝ) = 0 := by
        rw [Finset.sum_div]
        refine (Finset.sum_congr rfl fun j _ => ?_).trans h1
        ring
      exact (div_eq_zero_iff.mp h3).resolve_right hD_ne
    have hw0 := Fintype.linearIndependent_iff.mp B.linearIndependent (fun j => (w j : ℚ)) hcomb
    apply hw
    ext j
    exact_mod_cast hw0 j
  have hθ_decomp : ∀ i : Fin N, θ i = ∑ j : Fin d, (acoord i j : ℝ) * e_vec j := by
    intro i
    have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hB_sum := B.sum_repr ⟨θ i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hval : θ i = ∑ j : Fin d, (qcoord i j : ℝ) * ((B j : V) : ℝ) := by
      have h1 := congrArg (fun x : V => (x : ℝ)) hB_sum
      rw [Submodule.coe_sum] at h1
      simp only [SetLike.val_smul, Rat.smul_def] at h1
      exact h1.symm
    rw [hval]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hacoord_eq i j]
    dsimp only [e_vec]
    field_simp [hD_ne]
  -- Normalize u = e_vec / vecNorm e_vec
  set nu := vecNorm e_vec
  have hnu_pos : 0 < nu := vecNorm_pos he_ne
  let u : Fin d → ℝ := fun j => e_vec j / nu
  have hu_norm : vecNorm u = 1 := by
    unfold vecNorm
    have heq : vecNormSq u = 1 := by
      have : u = nu⁻¹ • e_vec := by ext j; simp [u, div_eq_inv_mul]
      rw [this, vecNormSq_smul, inv_pow, ← vecNorm_sq e_vec]
      exact inv_mul_cancel₀ (pow_pos hnu_pos 2).ne'
    rw [heq, Real.sqrt_one]
  have hu_indep : ∀ w : Fin d → ℤ, w ≠ 0 → dotProduct (fun j => (w j : ℝ)) u ≠ 0 := by
    intro w hw h0
    apply he_indep w hw
    have h1 : dotProduct (fun j => (w j : ℝ)) e_vec / nu = 0 := by
      rw [← h0]; unfold dotProduct; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [u]; ring
    exact (div_eq_zero_iff.mp h1).resolve_right hnu_pos.ne'
  -- Define integer vectors v n j = ∑ i, acoord i j * p i n
  let v : ℕ → Fin d → ℤ := fun n j => ∑ i : Fin N, acoord i j * p i n
  have hform_eq : ∀ n : ℕ,
      dotProduct (fun j => (v n j : ℝ)) u = (∑ i : Fin N, (p i n : ℝ) * θ i) / nu := by
    intro n
    have h1 : dotProduct (fun j => (v n j : ℝ)) e_vec = ∑ i : Fin N, (p i n : ℝ) * θ i := by
      unfold dotProduct
      simp only [v, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hθ_decomp i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [← h1]
    unfold dotProduct
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [u]; ring
  -- Verify hform for v, u
  have hv_form : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp ((n : ℝ) * (Real.log α - ε)) ≤ |dotProduct (fun j => (v n j : ℝ)) u| ∧
      |dotProduct (fun j => (v n j : ℝ)) u| ≤ Real.exp ((n : ℝ) * (Real.log α + ε)) := by
    intro ε hε
    have hlog_nu : Filter.Tendsto (fun n : ℕ => Real.log nu / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hdiff : Filter.Tendsto (fun n : ℕ => (err_f n - Real.log nu) / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have h := herr_f.sub hlog_nu
      rw [sub_self] at h
      exact h.congr fun n => by rw [sub_div]
    have hsmall := hdiff.eventually (Metric.ball_mem_nhds 0 hε)
    filter_upwards [hform_ev, hsmall, Filter.eventually_gt_atTop 0] with n ⟨hne, hlog⟩ hsm hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_pos,
      div_lt_iff₀ hn_pos, abs_lt] at hsm
    rw [hform_eq n, abs_div, abs_of_pos hnu_pos]
    have hpos_val : 0 < |∑ i : Fin N, (p i n : ℝ) * θ i| / nu :=
      div_pos (abs_pos.mpr hne) hnu_pos
    have hlog_val : Real.log (|∑ i : Fin N, (p i n : ℝ) * θ i| / nu) =
        (n : ℝ) * Real.log α + (err_f n - Real.log nu) := by
      rw [Real.log_div (abs_pos.mpr hne).ne' hnu_pos.ne', hlog]; ring
    constructor
    · rw [← Real.le_log_iff_exp_le hpos_val, hlog_val]; linarith
    · rw [← Real.log_le_iff_le_exp hpos_val, hlog_val]; linarith
  -- Verify hcoeff for v
  have hv_coeff : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      vecNorm (fun j => (v n j : ℝ)) ≤ Real.exp ((n : ℝ) * (Real.log β + ε)) := by
    intro ε hε
    have hall_i : ∀ i : Fin N, ∀ᶠ n : ℕ in Filter.atTop,
        |(p i n : ℝ)| ≤ Real.exp ((n : ℝ) * (Real.log β + ε / 2)) := by
      intro i
      obtain ⟨err_i, herr_i, hi_ev⟩ := hcoeff i
      have hsm := herr_i.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
      filter_upwards [hi_ev, hsm, Filter.eventually_gt_atTop 0] with n hpi hlt hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
      rcases hpi with h0 | hlog
      · rw [h0, Int.cast_zero, abs_zero]; exact (Real.exp_pos _).le
      · by_cases hp0 : p i n = 0
        · rw [hp0, Int.cast_zero, abs_zero]; exact (Real.exp_pos _).le
        · have hpos_p : 0 < |(p i n : ℝ)| := abs_pos.mpr (by exact_mod_cast hp0)
          have herr_lt : err_i n < ε / 2 * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hlt
          rw [← Real.log_le_iff_le_exp hpos_p]
          linarith
    have hall : ∀ᶠ n : ℕ in Filter.atTop,
        ∀ i : Fin N, |(p i n : ℝ)| ≤ Real.exp ((n : ℝ) * (Real.log β + ε / 2)) :=
      ((Filter.eventually_all_finset Finset.univ).mpr fun i _ => hall_i i).mono
        fun _ h i => h i (Finset.mem_univ i)
    set C_mat : ℝ := (∑ j : Fin d, ∑ i : Fin N, |(acoord i j : ℝ)|) + 1
    have hC_pos : 0 < C_mat := by
      have : 0 ≤ ∑ j : Fin d, ∑ i : Fin N, |(acoord i j : ℝ)| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hlogC : Filter.Tendsto (fun n : ℕ => Real.log C_mat / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsmC := hlogC.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
    filter_upwards [hall, hsmC, Filter.eventually_gt_atTop 0] with n hpn hltC hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    have hnorm_le_l1 : vecNorm (fun j => (v n j : ℝ)) ≤ ∑ j : Fin d, |(v n j : ℝ)| := by
      unfold vecNorm
      rw [Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      unfold vecNormSq dotProduct
      have hsq : ∑ j : Fin d, (v n j : ℝ) * (v n j : ℝ) = ∑ j : Fin d, |(v n j : ℝ)| ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [sq_abs, sq]
      rw [hsq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg _
    have hl1_le : ∑ j : Fin d, |(v n j : ℝ)| ≤
        C_mat * Real.exp ((n : ℝ) * (Real.log β + ε / 2)) := by
      have h1 : ∀ j : Fin d, |(v n j : ℝ)| ≤
          (∑ i : Fin N, |(acoord i j : ℝ)|) * Real.exp ((n : ℝ) * (Real.log β + ε / 2)) := by
        intro j
        rw [Finset.sum_mul]
        dsimp only [v]
        push_cast
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hpn i) (abs_nonneg _)
      have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
      rw [← Finset.sum_mul] at h2
      have hleC : ∑ j : Fin d, ∑ i : Fin N, |(acoord i j : ℝ)| ≤ C_mat := by
        dsimp only [C_mat]; linarith
      exact le_trans h2 (mul_le_mul_of_nonneg_right hleC (Real.exp_pos _).le)
    have hC_exp : C_mat * Real.exp ((n : ℝ) * (Real.log β + ε / 2)) ≤
        Real.exp ((n : ℝ) * (Real.log β + ε)) := by
      have hC_le : C_mat ≤ Real.exp ((n : ℝ) * (ε / 2)) := by
        rw [← Real.log_le_iff_le_exp hC_pos]
        have hltC' : Real.log C_mat < ε / 2 * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hltC
        linarith
      calc C_mat * Real.exp ((n : ℝ) * (Real.log β + ε / 2))
          ≤ Real.exp ((n : ℝ) * (ε / 2)) * Real.exp ((n : ℝ) * (Real.log β + ε / 2)) :=
            mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
        _ = Real.exp ((n : ℝ) * (Real.log β + ε)) := by
            rw [← Real.exp_add]; congr 1; ring
    exact le_trans hnorm_le_l1 (le_trans hl1_le hC_exp)
  exact nest_core_indep hd_pos u hu_norm hu_indep v α β hα0 hα1 hβ1 hv_form hv_coeff

/- ============================================================
   Part 2: Pole Decomposition and Symmetry (claim_9)
   ============================================================ -/

lemma iteratedDeriv_poly_eval (P : Polynomial ℂ) :
    ∀ (m : ℕ) (t : ℂ),
      iteratedDeriv m (fun z : ℂ => P.eval z) t = (Polynomial.derivative^[m] P).eval t := by
  intro m
  induction m with
  | zero => intro t; simp
  | succ m ih =>
    intro t
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun z : ℂ => P.eval z) =
        fun z : ℂ => (Polynomial.derivative^[m] P).eval z := funext ih
    rw [hfun, (Polynomial.hasDerivAt _ t).deriv, Function.iterate_succ_apply']

lemma iteratedDeriv_sub_pow_at_self (c : ℂ) :
    ∀ (m k : ℕ),
      iteratedDeriv m (fun z : ℂ => (z - c) ^ k) c =
        if m = k then (k.factorial : ℂ) else 0 := by
  intro m k
  have hpoly : (fun z : ℂ => (z - c) ^ k) =
      fun z : ℂ => ((Polynomial.X - Polynomial.C c) ^ k).eval z := by
    ext z; simp
  rw [hpoly, iteratedDeriv_poly_eval]
  have hiter : ∀ (m k : ℕ),
      Polynomial.derivative^[m] ((Polynomial.X - Polynomial.C c) ^ k) =
        if m ≤ k then
          Polynomial.C ((Nat.descFactorial k m : ℕ) : ℂ) *
            (Polynomial.X - Polynomial.C c) ^ (k - m)
        else 0 := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [Function.iterate_succ_apply', ih k]
      by_cases hmk : m ≤ k
      · rw [ite_eq_left_iff.mpr (fun h => absurd hmk h)]
        by_cases hmk1 : m + 1 ≤ k
        · rw [ite_eq_left_iff.mpr (fun h => absurd hmk1 h)]
          have hderiv : Polynomial.derivative ((Polynomial.X - Polynomial.C c) ^ (k - m)) =
              Polynomial.C ((k - m : ℕ) : ℂ) * (Polynomial.X - Polynomial.C c) ^ (k - m - 1) := by
            rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
              Polynomial.derivative_C, sub_zero, mul_one]
          rw [Polynomial.derivative_C_mul, hderiv]
          have hsub : k - m - 1 = k - (m + 1) := by omega
          have hdesc : Nat.descFactorial k (m + 1) = (k - m) * Nat.descFactorial k m :=
            Nat.descFactorial_succ k m
          rw [hsub, hdesc, Nat.cast_mul, Polynomial.C_mul]
          ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hmk1)]
          have heq : k - m = 0 := by omega
          rw [heq, pow_zero, mul_one, Polynomial.derivative_C]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hmk),
          ite_eq_right_iff.mpr (fun h => absurd (by omega : m ≤ k) hmk),
          Polynomial.derivative_zero]
  rw [hiter m k]
  by_cases hmk : m = k
  · subst hmk
    simp [Nat.descFactorial_self]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hmk)]
    by_cases hle : m ≤ k
    · rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
      have hpos : k - m ≠ 0 := by omega
      simp [zero_pow hpos]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hle)]; simp

lemma iteratedDeriv_mul_of_vanish {f g : ℂ → ℂ} {c : ℂ} {a : ℕ}
    (hf : ContDiffAt ℂ a f c) (hg : ContDiffAt ℂ a g c)
    (hvan : ∀ m < a, iteratedDeriv m f c = 0) :
    ∀ m < a, iteratedDeriv m (fun z => f z * g z) c = 0 := by
  intro m hm
  have hm_le : (m : WithTop ℕ∞) ≤ (a : WithTop ℕ∞) := by exact_mod_cast hm.le
  rw [iteratedDeriv_fun_mul (hf.of_le hm_le) (hg.of_le hm_le)]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk_lt : k < a := lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hk) hm
  rw [hvan k hk_lt, mul_zero, zero_mul]

lemma poly_pow_dvd_of_iteratedDeriv_zero (P : Polynomial ℂ) (c : ℂ) :
    ∀ a : ℕ, (∀ m < a, (Polynomial.derivative^[m] P).eval c = 0) →
      (Polynomial.X - Polynomial.C c) ^ a ∣ P := by
  intro a
  induction a generalizing P with
  | zero => intro _; simp
  | succ a ih =>
    intro hvan
    have h0 : P.eval c = 0 := by simpa using hvan 0 (Nat.succ_pos a)
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hR_van : ∀ m < a, (Polynomial.derivative^[m] R).eval c = 0 := by
      intro m hm
      have hprod_deriv : ∀ n : ℕ,
          (Polynomial.derivative^[n + 1] ((Polynomial.X - Polynomial.C c) * R)).eval c =
            ((n + 1 : ℕ) : ℂ) * (Polynomial.derivative^[n] R).eval c := by
        intro n
        have h1 : ∀ k : ℕ,
            Polynomial.derivative^[k] ((Polynomial.X - Polynomial.C c) * R) =
              (Polynomial.X - Polynomial.C c) * (Polynomial.derivative^[k] R) +
                Polynomial.C (k : ℂ) * (Polynomial.derivative^[k - 1] R) := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Function.iterate_succ_apply', ihk, Polynomial.derivative_add,
              Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
              Polynomial.derivative_C, sub_zero, one_mul, Polynomial.derivative_C_mul]
            rcases k with _ | k'
            · simp only [Nat.sub_self, Function.iterate_zero, Function.iterate_one, id_eq,
                Nat.cast_zero, Nat.cast_one, zero_add, Polynomial.C_0, Polynomial.C_1,
                zero_mul, add_zero, one_mul]
              ring
            · simp only [Nat.add_sub_cancel, Function.iterate_succ_apply', Nat.cast_add,
                Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
              ring
        have h2 := congrArg (fun Q : Polynomial ℂ => Q.eval c) (h1 (n + 1))
        simpa [Nat.add_sub_cancel] using h2
      have hzero := hvan (m + 1) (by omega)
      rw [hR, hprod_deriv m] at hzero
      have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      exact (mul_eq_zero.mp hzero).resolve_left hne
    obtain ⟨Q, hQ⟩ := ih R hR_van
    refine ⟨Q, ?_⟩
    rw [hR, hQ, pow_succ']
    ring

lemma isCoprime_X_add_C_of_ne {c₁ c₂ : ℂ} (h : c₁ ≠ c₂) :
    IsCoprime (Polynomial.X + Polynomial.C c₁) (Polynomial.X + Polynomial.C c₂) := by
  refine ⟨Polynomial.C ((c₁ - c₂)⁻¹), -Polynomial.C ((c₁ - c₂)⁻¹), ?_⟩
  have hne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr h
  calc Polynomial.C (c₁ - c₂)⁻¹ * (Polynomial.X + Polynomial.C c₁) +
        -Polynomial.C (c₁ - c₂)⁻¹ * (Polynomial.X + Polynomial.C c₂)
      = Polynomial.C (c₁ - c₂)⁻¹ * Polynomial.C (c₁ - c₂) := by
        rw [Polynomial.C_sub]; ring
    _ = Polynomial.C ((c₁ - c₂)⁻¹ * (c₁ - c₂)) := Polynomial.C_mul.symm
    _ = 1 := by rw [inv_mul_cancel₀ hne, Polynomial.C_1]

noncomputable def risingPoly (c : ℂ) (m : ℕ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C (c + (j : ℂ)))

lemma risingPoly_eval (c : ℂ) (m : ℕ) (t : ℂ) :
    (risingPoly c m).eval t = Audit.A4011.rising (t + c) m := by
  unfold risingPoly Audit.A4011.rising
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  ring

lemma risingPoly_monic (c : ℂ) (m : ℕ) : (risingPoly c m).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _

lemma risingPoly_natDegree (c : ℂ) (m : ℕ) : (risingPoly c m).natDegree = m := by
  unfold risingPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

noncomputable def rivoalNumPoly (a r n : ℕ) : Polynomial ℂ :=
  Polynomial.C ((n.factorial : ℂ) ^ (a - 2 * r)) *
    risingPoly (1 - ((r * n : ℕ) : ℂ)) (r * n) *
    risingPoly ((n : ℂ) + 2) (r * n)

lemma rivoalNumPoly_eval (a r n : ℕ) (t : ℂ) :
    (rivoalNumPoly a r n).eval t = Audit.A4011.rivoalNumerator a r n t := by
  unfold rivoalNumPoly Audit.A4011.rivoalNumerator
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    risingPoly_eval, risingPoly_eval]
  have h1 : t + (1 - ((r * n : ℕ) : ℂ)) = t - ((r * n : ℕ) : ℂ) + 1 := by ring
  have h2 : t + ((n : ℂ) + 2) = t + (n : ℂ) + 2 := by ring
  rw [h1, h2]

lemma rivoalNumPoly_natDegree_le (a r n : ℕ) :
    (rivoalNumPoly a r n).natDegree ≤ 2 * r * n := by
  unfold rivoalNumPoly
  calc (Polynomial.C ((n.factorial : ℂ) ^ (a - 2 * r)) *
          risingPoly (1 - ((r * n : ℕ) : ℂ)) (r * n) *
          risingPoly ((n : ℂ) + 2) (r * n)).natDegree
      ≤ (Polynomial.C ((n.factorial : ℂ) ^ (a - 2 * r)) *
          risingPoly (1 - ((r * n : ℕ) : ℂ)) (r * n)).natDegree +
          (risingPoly ((n : ℂ) + 2) (r * n)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C ((n.factorial : ℂ) ^ (a - 2 * r))).natDegree +
          (risingPoly (1 - ((r * n : ℕ) : ℂ)) (r * n)).natDegree) +
          (risingPoly ((n : ℂ) + 2) (r * n)).natDegree :=
        Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ = 2 * r * n := by
        rw [Polynomial.natDegree_C, risingPoly_natDegree, risingPoly_natDegree]; ring

noncomputable def rivoalDenPoly (a n : ℕ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C ((j : ℂ) + 1)) ^ a

lemma rivoalDenPoly_eval (a n : ℕ) (t : ℂ) :
    (rivoalDenPoly a n).eval t = Audit.A4011.rising (t + 1) (n + 1) ^ a := by
  unfold rivoalDenPoly Audit.A4011.rising
  rw [Polynomial.eval_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  congr 1; ring

lemma rivoalDenPoly_monic (a n : ℕ) : (rivoalDenPoly a n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => (Polynomial.monic_X_add_C _).pow a

lemma rivoalDenPoly_natDegree (a n : ℕ) : (rivoalDenPoly a n).natDegree = a * (n + 1) := by
  unfold rivoalDenPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => (Polynomial.monic_X_add_C _).pow a]
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

noncomputable def rivoalPfPoly (a r n : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    (∑ i ∈ Finset.Icc 1 a,
      Polynomial.C (Audit.A4011.rivoalCoeff a r n i j) *
        (Polynomial.X + Polynomial.C ((j : ℂ) + 1)) ^ (a - i)) *
    (∏ l ∈ (Finset.range (n + 1)).erase j, (Polynomial.X + Polynomial.C ((l : ℂ) + 1)) ^ a)

lemma rivoalPfPoly_natDegree_lt {a r n : ℕ} (ha : 1 ≤ a) :
    (rivoalPfPoly a r n).natDegree < a * (n + 1) := by
  have hpos : 0 < a * (n + 1) := Nat.mul_pos ha (Nat.succ_pos n)
  unfold rivoalPfPoly
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  change (Finset.range (n + 1)).sup _ < a * (n + 1)
  rw [Finset.sup_lt_iff hpos]
  intro j hj
  have hcard : ((Finset.range (n + 1)).erase j).card = n := by
    rw [Finset.card_erase_of_mem hj, Finset.card_range]; omega
  have hprod_deg : (∏ l ∈ (Finset.range (n + 1)).erase j,
      (Polynomial.X + Polynomial.C ((l : ℂ) + 1)) ^ a).natDegree = a * n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => (Polynomial.monic_X_add_C _).pow a]
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one,
      Finset.sum_const, hcard, smul_eq_mul, mul_comm]
  have hsum_deg : (∑ i ∈ Finset.Icc 1 a,
      Polynomial.C (Audit.A4011.rivoalCoeff a r n i j) *
        (Polynomial.X + Polynomial.C ((j : ℂ) + 1)) ^ (a - i)).natDegree ≤ a - 1 := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    change (Finset.Icc 1 a).sup _ ≤ a - 1
    rw [Finset.sup_le_iff]
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    calc (Polynomial.C (Audit.A4011.rivoalCoeff a r n i j) *
            (Polynomial.X + Polynomial.C ((j : ℂ) + 1)) ^ (a - i)).natDegree
        ≤ (Polynomial.C (Audit.A4011.rivoalCoeff a r n i j)).natDegree +
            ((Polynomial.X + Polynomial.C ((j : ℂ) + 1)) ^ (a - i)).natDegree :=
          Polynomial.natDegree_mul_le
      _ = a - i := by
          rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C,
            mul_one]
      _ ≤ a - 1 := by omega
  have hle : ((∑ i ∈ Finset.Icc 1 a,
        Polynomial.C (Audit.A4011.rivoalCoeff a r n i j) *
          (Polynomial.X + Polynomial.C ((j : ℂ) + 1)) ^ (a - i)) *
      (∏ l ∈ (Finset.range (n + 1)).erase j,
        (Polynomial.X + Polynomial.C ((l : ℂ) + 1)) ^ a)).natDegree ≤ (a - 1) + a * n :=
    le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hsum_deg hprod_deg.le)
  have : (a - 1) + a * n < a * (n + 1) := by
    rw [Nat.mul_succ]; omega
  exact lt_of_le_of_lt hle this

lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (t : ℂ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t :=
  map_sum (Polynomial.evalRingHom t) f s

lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℂ k) f s

lemma poly_eval_contDiffAt (P : Polynomial ℂ) (k : ℕ) (t₀ : ℂ) :
    ContDiffAt ℂ k (fun t : ℂ => P.eval t) t₀ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have : (fun t : ℂ => (p + q).eval t) = fun t => p.eval t + q.eval t := by
      ext t; exact Polynomial.eval_add
    rw [this]; exact hp.add hq
  | monomial m c =>
    have : (fun t : ℂ => (Polynomial.monomial m c).eval t) = fun t => c * t ^ m := by
      ext t; exact Polynomial.eval_monomial
    rw [this]; exact contDiffAt_const.mul (contDiffAt_id.pow m)

lemma rivoalNumPoly_eq_pfPoly {a r n : ℕ} (ar : Audit.A4011.admissibleRivoal a r) :
    rivoalNumPoly a r n = rivoalPfPoly a r n := by
  have ha1 : 1 ≤ a := by have := ar.1; have := ar.2; omega
  set Δ : Polynomial ℂ := rivoalNumPoly a r n - rivoalPfPoly a r n
  have hΔ_deg : Δ.natDegree < a * (n + 1) := by
    have hnum_lt : (rivoalNumPoly a r n).natDegree < a * (n + 1) := by
      have h1 := rivoalNumPoly_natDegree_le a r n
      have h2 : 2 * r < a := ar.2
      have h3 : 2 * r * n ≤ a * n := Nat.mul_le_mul_right n h2.le
      have h4 : a * n < a * (n + 1) := by rw [Nat.mul_succ]; omega
      exact lt_of_le_of_lt (le_trans h1 h3) h4
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
      (max_lt hnum_lt (rivoalPfPoly_natDegree_lt ha1))
  have hdvd_each : ∀ j ∈ Finset.range (n + 1),
      (Polynomial.X + Polynomial.C ((j : ℂ) + 1)) ^ a ∣ Δ := by
    intro j hj
    set t₀ : ℂ := -((j : ℂ) + 1)
    have hlin : Polynomial.X + Polynomial.C ((j : ℂ) + 1) = Polynomial.X - Polynomial.C t₀ := by
      dsimp only [t₀]; rw [Polynomial.C_neg, sub_neg_eq_add]
    rw [hlin]
    apply poly_pow_dvd_of_iteratedDeriv_zero Δ t₀ a
    intro m hm
    rw [← iteratedDeriv_poly_eval]
    set D_j : ℂ → ℂ := fun t =>
      ∏ l ∈ (Finset.range (n + 1)).erase j, (t + (l : ℂ) + 1) ^ a
    set g_j : ℂ → ℂ := fun t => Audit.A4011.rivoalNumerator a r n t / D_j t
    set Q_j : ℂ → ℂ := fun t =>
      ∑ i ∈ Finset.Icc 1 a, Audit.A4011.rivoalCoeff a r n i j * (t + (j : ℂ) + 1) ^ (a - i)
    set R_j : ℂ → ℂ := fun t =>
      ∑ j' ∈ (Finset.range (n + 1)).erase j,
        (∑ i ∈ Finset.Icc 1 a,
          Audit.A4011.rivoalCoeff a r n i j' * (t + (j' : ℂ) + 1) ^ (a - i)) *
        (∏ l ∈ (Finset.range (n + 1)).erase j', (t + (l : ℂ) + 1) ^ a)
    have hDj_ne : D_j t₀ ≠ 0 := by
      unfold D_j
      rw [Finset.prod_ne_zero_iff]
      intro l hl
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      apply pow_ne_zero
      intro h0
      apply hlj
      have hceq : (l : ℂ) = (j : ℂ) := by dsimp only [t₀] at h0; linear_combination h0
      exact Nat.cast_injective hceq
    have hDj_cd : ContDiffAt ℂ a D_j t₀ := by
      have hpoly_D : D_j = fun t =>
          (∏ l ∈ (Finset.range (n + 1)).erase j,
            (Polynomial.X + Polynomial.C ((l : ℂ) + 1)) ^ a).eval t := by
        ext t; simp only [D_j, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C]
        refine Finset.prod_congr rfl fun l _ => ?_; congr 1; ring
      rw [hpoly_D]
      exact poly_eval_contDiffAt _ a t₀
    have hnum_cd : ContDiffAt ℂ a (Audit.A4011.rivoalNumerator a r n) t₀ := by
      have hpoly_N : Audit.A4011.rivoalNumerator a r n = fun t => (rivoalNumPoly a r n).eval t := by
        ext t; exact (rivoalNumPoly_eval a r n t).symm
      rw [hpoly_N]
      exact poly_eval_contDiffAt _ a t₀
    have hgj_cd : ContDiffAt ℂ a g_j t₀ := hnum_cd.div hDj_cd hDj_ne
    have hQj_cd : ContDiffAt ℂ a Q_j t₀ := by
      have hpoly_Q : Q_j = fun t =>
          (∑ i ∈ Finset.Icc 1 a,
            Polynomial.C (Audit.A4011.rivoalCoeff a r n i j) *
              (Polynomial.X + Polynomial.C ((j : ℂ) + 1)) ^ (a - i)).eval t := by
        ext t
        rw [poly_eval_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X]
        congr 2; ring
      rw [hpoly_Q]
      exact poly_eval_contDiffAt _ a t₀
    have hΔ_ev : (fun t => Δ.eval t) =ᶠ[nhds t₀] (fun t => (g_j t - Q_j t) * D_j t - R_j t) := by
      have hopen : ∀ᶠ t in nhds t₀, D_j t ≠ 0 :=
        hDj_cd.continuousAt.eventually_ne hDj_ne
      filter_upwards [hopen] with t ht
      have hΔ_eq : Δ.eval t = Audit.A4011.rivoalNumerator a r n t - (rivoalPfPoly a r n).eval t := by
        dsimp only [Δ]; rw [Polynomial.eval_sub, rivoalNumPoly_eval]
      have hpf_eq : (rivoalPfPoly a r n).eval t = Q_j t * D_j t + R_j t := by
        unfold rivoalPfPoly
        rw [poly_eval_sum, ← Finset.add_sum_erase _ _ hj]
        congr 1
        · rw [Polynomial.eval_mul, poly_eval_sum, Polynomial.eval_prod]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_add, Polynomial.eval_X]
            congr 2; ring
          · refine Finset.prod_congr rfl fun l _ => ?_
            simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
              Polynomial.eval_C]
            congr 1; ring
        · refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Polynomial.eval_mul, poly_eval_sum, Polynomial.eval_prod]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_add, Polynomial.eval_X]
            congr 2; ring
          · refine Finset.prod_congr rfl fun l _ => ?_
            simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
              Polynomial.eval_C]
            congr 1; ring
      rw [hΔ_eq, hpf_eq]
      dsimp only [g_j]
      rw [sub_mul, div_mul_cancel₀ _ ht]
      ring
    rw [hΔ_ev.iteratedDeriv_eq m]
    have hterm1 : iteratedDeriv m (fun t => (g_j t - Q_j t) * D_j t) t₀ = 0 := by
      refine iteratedDeriv_mul_of_vanish (hgj_cd.sub hQj_cd) hDj_cd ?_ m hm
      intro k hk
      have hk_le : (k : WithTop ℕ∞) ≤ (a : WithTop ℕ∞) := by exact_mod_cast hk.le
      rw [iteratedDeriv_fun_sub (hgj_cd.of_le hk_le) (hQj_cd.of_le hk_le)]
      have hQk : iteratedDeriv k Q_j t₀ = iteratedDeriv k g_j t₀ := by
        have hQ_rw : Q_j = fun t => ∑ i ∈ Finset.Icc 1 a,
            Audit.A4011.rivoalCoeff a r n i j * (t - t₀) ^ (a - i) := by
          ext t; refine Finset.sum_congr rfl fun i _ => ?_
          congr 2; dsimp only [t₀]; ring
        rw [hQ_rw]
        have hsum_cd : ∀ i ∈ Finset.Icc 1 a,
            ContDiffAt ℂ k (fun t : ℂ => Audit.A4011.rivoalCoeff a r n i j * (t - t₀) ^ (a - i)) t₀ := by
          intro i _
          exact contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow (a - i))
        rw [iteratedDeriv_fun_sum hsum_cd]
        have heach : ∀ i ∈ Finset.Icc 1 a,
            iteratedDeriv k (fun t : ℂ => Audit.A4011.rivoalCoeff a r n i j * (t - t₀) ^ (a - i)) t₀ =
              if i = a - k then iteratedDeriv k g_j t₀ else 0 := by
          intro i hi
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hia : i ≤ a := (Finset.mem_Icc.mp hi).2
          rw [iteratedDeriv_const_mul_field (Audit.A4011.rivoalCoeff a r n i j),
            iteratedDeriv_sub_pow_at_self t₀ k (a - i)]
          by_cases heq : k = a - i
          · have hi_eq : i = a - k := by omega
            rw [ite_eq_left_iff.mpr (fun h => absurd heq h),
              ite_eq_left_iff.mpr (fun h => absurd hi_eq h)]
            unfold Audit.A4011.rivoalCoeff
            rw [← heq]
            exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
          · have hi_ne : i ≠ a - k := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h heq),
              ite_eq_right_iff.mpr (fun h => absurd h hi_ne), mul_zero]
        rw [Finset.sum_congr rfl heach, Finset.sum_ite_eq']
        rw [ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h)]
      rw [hQk, sub_self]
    have hterm2 : iteratedDeriv m R_j t₀ = 0 := by
      have hterm_cd : ∀ j' ∈ (Finset.range (n + 1)).erase j,
          ContDiffAt ℂ a (fun t : ℂ =>
            (∑ i ∈ Finset.Icc 1 a,
              Audit.A4011.rivoalCoeff a r n i j' * (t + (j' : ℂ) + 1) ^ (a - i)) *
            (∏ l ∈ (Finset.range (n + 1)).erase j', (t + (l : ℂ) + 1) ^ a)) t₀ := by
        intro j' _
        have hpoly_j' : (fun t : ℂ =>
            (∑ i ∈ Finset.Icc 1 a,
              Audit.A4011.rivoalCoeff a r n i j' * (t + (j' : ℂ) + 1) ^ (a - i)) *
            (∏ l ∈ (Finset.range (n + 1)).erase j', (t + (l : ℂ) + 1) ^ a)) =
            fun t => ((∑ i ∈ Finset.Icc 1 a,
              Polynomial.C (Audit.A4011.rivoalCoeff a r n i j') *
                (Polynomial.X + Polynomial.C ((j' : ℂ) + 1)) ^ (a - i)) *
              (∏ l ∈ (Finset.range (n + 1)).erase j',
                (Polynomial.X + Polynomial.C ((l : ℂ) + 1)) ^ a)).eval t := by
          ext t
          rw [Polynomial.eval_mul, poly_eval_sum, Polynomial.eval_prod]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_add, Polynomial.eval_X]
            congr 2; ring
          · refine Finset.prod_congr rfl fun l _ => ?_
            simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
              Polynomial.eval_C]
            congr 1; ring
        rw [hpoly_j']
        exact poly_eval_contDiffAt _ a t₀
      have hm_le : (m : WithTop ℕ∞) ≤ (a : WithTop ℕ∞) := by exact_mod_cast hm.le
      rw [show R_j = fun t => ∑ j' ∈ (Finset.range (n + 1)).erase j,
          (∑ i ∈ Finset.Icc 1 a,
            Audit.A4011.rivoalCoeff a r n i j' * (t + (j' : ℂ) + 1) ^ (a - i)) *
          (∏ l ∈ (Finset.range (n + 1)).erase j', (t + (l : ℂ) + 1) ^ a) from rfl,
        iteratedDeriv_fun_sum fun j' hj' => (hterm_cd j' hj').of_le hm_le]
      refine Finset.sum_eq_zero fun j' hj' => ?_
      have hj_in : j ∈ (Finset.range (n + 1)).erase j' :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj').1.symm, hj⟩
      have hfactor : (fun t : ℂ =>
          (∑ i ∈ Finset.Icc 1 a,
            Audit.A4011.rivoalCoeff a r n i j' * (t + (j' : ℂ) + 1) ^ (a - i)) *
          (∏ l ∈ (Finset.range (n + 1)).erase j', (t + (l : ℂ) + 1) ^ a)) =
          fun t : ℂ => (t - t₀) ^ a *
            ((∑ i ∈ Finset.Icc 1 a,
              Audit.A4011.rivoalCoeff a r n i j' * (t + (j' : ℂ) + 1) ^ (a - i)) *
            (∏ l ∈ ((Finset.range (n + 1)).erase j').erase j, (t + (l : ℂ) + 1) ^ a)) := by
        ext t
        rw [← Finset.mul_prod_erase _ _ hj_in]
        have ht0 : t + (j : ℂ) + 1 = t - t₀ := by dsimp only [t₀]; ring
        rw [ht0]; ring
      rw [hfactor]
      have hrest_cd : ContDiffAt ℂ a (fun t : ℂ =>
          (∑ i ∈ Finset.Icc 1 a,
            Audit.A4011.rivoalCoeff a r n i j' * (t + (j' : ℂ) + 1) ^ (a - i)) *
          (∏ l ∈ ((Finset.range (n + 1)).erase j').erase j, (t + (l : ℂ) + 1) ^ a)) t₀ := by
        have hpoly_rest : (fun t : ℂ =>
            (∑ i ∈ Finset.Icc 1 a,
              Audit.A4011.rivoalCoeff a r n i j' * (t + (j' : ℂ) + 1) ^ (a - i)) *
            (∏ l ∈ ((Finset.range (n + 1)).erase j').erase j, (t + (l : ℂ) + 1) ^ a)) =
            fun t => ((∑ i ∈ Finset.Icc 1 a,
              Polynomial.C (Audit.A4011.rivoalCoeff a r n i j') *
                (Polynomial.X + Polynomial.C ((j' : ℂ) + 1)) ^ (a - i)) *
              (∏ l ∈ ((Finset.range (n + 1)).erase j').erase j,
                (Polynomial.X + Polynomial.C ((l : ℂ) + 1)) ^ a)).eval t := by
          ext t
          rw [Polynomial.eval_mul, poly_eval_sum, Polynomial.eval_prod]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_add, Polynomial.eval_X]
            congr 2; ring
          · refine Finset.prod_congr rfl fun l _ => ?_
            simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
              Polynomial.eval_C]
            congr 1; ring
        rw [hpoly_rest]
        exact poly_eval_contDiffAt _ a t₀
      refine iteratedDeriv_mul_of_vanish
        (show ContDiffAt ℂ a (fun z : ℂ => (z - t₀) ^ a) t₀ from
          (contDiffAt_id.sub contDiffAt_const).pow a)
        hrest_cd ?_ m hm
      intro k hk
      rw [iteratedDeriv_sub_pow_at_self, ite_eq_right_iff.mpr (fun h => by omega)]
    have hm_le : (m : WithTop ℕ∞) ≤ (a : WithTop ℕ∞) := by exact_mod_cast hm.le
    have hR_cd : ContDiffAt ℂ a R_j t₀ := by
      have hpoly_R : R_j = fun t =>
          (∑ j' ∈ (Finset.range (n + 1)).erase j,
            (∑ i ∈ Finset.Icc 1 a,
              Polynomial.C (Audit.A4011.rivoalCoeff a r n i j') *
                (Polynomial.X + Polynomial.C ((j' : ℂ) + 1)) ^ (a - i)) *
            (∏ l ∈ (Finset.range (n + 1)).erase j',
              (Polynomial.X + Polynomial.C ((l : ℂ) + 1)) ^ a)).eval t := by
        ext t
        rw [poly_eval_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Polynomial.eval_mul, poly_eval_sum, Polynomial.eval_prod]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X]
          congr 2; ring
        · refine Finset.prod_congr rfl fun l _ => ?_
          simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_C]
          congr 1; ring
      rw [hpoly_R]
      exact poly_eval_contDiffAt _ a t₀
    rw [iteratedDeriv_fun_sub (((hgj_cd.sub hQj_cd).mul hDj_cd).of_le hm_le) (hR_cd.of_le hm_le),
      hterm1, hterm2, sub_self]
  have hdvd_prod : rivoalDenPoly a n ∣ Δ := by
    unfold rivoalDenPoly
    refine Finset.prod_dvd_of_coprime ?_ hdvd_each
    intro j₁ _ j₂ _ hne
    refine (isCoprime_X_add_C_of_ne ?_).pow_left.pow_right
    intro h
    apply hne
    have : (j₁ : ℂ) = (j₂ : ℂ) := by linear_combination h
    exact Nat.cast_injective this
  have hΔ_zero : Δ = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_prod hne
    rw [rivoalDenPoly_natDegree] at hle
    omega
  exact sub_eq_zero.mp hΔ_zero

lemma rivoalRational_pole_decomp {a r n : ℕ} (ar : Audit.A4011.admissibleRivoal a r)
    {t : ℂ} (ht : ∀ j ∈ Finset.range (n + 1), t + (j : ℂ) + 1 ≠ 0) :
    Audit.A4011.rivoalRational a r n t =
      ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
        Audit.A4011.rivoalCoeff a r n i j / (t + (j : ℂ) + 1) ^ i := by
  have hden_ne : Audit.A4011.rising (t + 1) (n + 1) ^ a ≠ 0 := by
    apply pow_ne_zero
    unfold Audit.A4011.rising
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have := ht j hj
    convert this using 1; ring
  unfold Audit.A4011.rivoalRational
  rw [div_eq_iff hden_ne, ← rivoalNumPoly_eval, rivoalNumPoly_eq_pfPoly ar,
    Finset.sum_comm, Finset.sum_mul]
  unfold rivoalPfPoly
  rw [poly_eval_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hden_split : Audit.A4011.rising (t + 1) (n + 1) ^ a =
      (t + (j : ℂ) + 1) ^ a *
        ∏ l ∈ (Finset.range (n + 1)).erase j, (t + (l : ℂ) + 1) ^ a := by
    rw [← rivoalDenPoly_eval]
    unfold rivoalDenPoly
    rw [Polynomial.eval_prod, ← Finset.mul_prod_erase _ _ hj]
    congr 1
    · simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      congr 1; ring
    · refine Finset.prod_congr rfl fun l _ => ?_
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      congr 1; ring
  rw [hden_split, Polynomial.eval_mul, poly_eval_sum, Polynomial.eval_prod, ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≤ a := (Finset.mem_Icc.mp hi).2
    have htj : t + (j : ℂ) + 1 ≠ 0 := ht j hj
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X]
    have hadd : t + ((j : ℂ) + 1) = t + (j : ℂ) + 1 := by ring
    rw [hadd]
    have hpow : (t + (j : ℂ) + 1) ^ a = (t + (j : ℂ) + 1) ^ (a - i) * (t + (j : ℂ) + 1) ^ i := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [pow_ne_zero i htj]
  · refine Finset.prod_congr rfl fun l _ => ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    congr 1; ring

lemma rivoalP_one_eq_zero {a r n : ℕ} (ar : Audit.A4011.admissibleRivoal a r) (ha3 : 3 ≤ a) :
    Audit.A4011.rivoalP a r n 1 1 = 0 := by
  have heq := congrArg (fun P : Polynomial ℂ => P.coeff (a * (n + 1) - 1))
    (rivoalNumPoly_eq_pfPoly (n := n) ar)
  have hlhs : (rivoalNumPoly a r n).coeff (a * (n + 1) - 1) = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 := rivoalNumPoly_natDegree_le a r n
    have h2 : 2 * r < a := ar.2
    have h3 : 2 * r * n ≤ a * n := Nat.mul_le_mul_right n h2.le
    rw [Nat.mul_succ]; omega
  have hrhs : (rivoalPfPoly a r n).coeff (a * (n + 1) - 1) =
      ∑ j ∈ Finset.range (n + 1), Audit.A4011.rivoalCoeff a r n 1 j := by
    unfold rivoalPfPoly
    rw [poly_coeff_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_mul, poly_coeff_sum]
    have hcard : ((Finset.range (n + 1)).erase j).card = n := by
      rw [Finset.card_erase_of_mem hj, Finset.card_range]; omega
    have hprod_monic : (∏ l ∈ (Finset.range (n + 1)).erase j,
        (Polynomial.X + Polynomial.C ((l : ℂ) + 1)) ^ a).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => (Polynomial.monic_X_add_C _).pow a
    have hprod_deg : (∏ l ∈ (Finset.range (n + 1)).erase j,
        (Polynomial.X + Polynomial.C ((l : ℂ) + 1)) ^ a).natDegree = a * n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => (Polynomial.monic_X_add_C _).pow a]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one,
        Finset.sum_const, hcard, smul_eq_mul, mul_comm]
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 a := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have hrest : ∑ i ∈ (Finset.Icc 1 a).erase 1,
        (Polynomial.C (Audit.A4011.rivoalCoeff a r n i j) *
          (Polynomial.X + Polynomial.C ((j : ℂ) + 1)) ^ (a - i) *
          ∏ l ∈ (Finset.range (n + 1)).erase j,
            (Polynomial.X + Polynomial.C ((l : ℂ) + 1)) ^ a).coeff (a * (n + 1) - 1) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hi2 : 2 ≤ i := by
        have hne := (Finset.mem_erase.mp hi).1
        have h1 := (Finset.mem_Icc.mp (Finset.mem_erase.mp hi).2).1
        omega
      have hdeg1 : (Polynomial.C (Audit.A4011.rivoalCoeff a r n i j) *
          (Polynomial.X + Polynomial.C ((j : ℂ) + 1)) ^ (a - i)).natDegree ≤ a - i := by
        calc _ ≤ (Polynomial.C (Audit.A4011.rivoalCoeff a r n i j)).natDegree +
              ((Polynomial.X + Polynomial.C ((j : ℂ) + 1)) ^ (a - i)).natDegree :=
            Polynomial.natDegree_mul_le
          _ = a - i := by
            rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow,
              Polynomial.natDegree_X_add_C, mul_one]
      have hdeg_tot := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hdeg1 hprod_deg.le)
      rw [Nat.mul_succ]; omega
    rw [hrest, add_zero, mul_assoc, Polynomial.coeff_C_mul]
    have hmonic : ((Polynomial.X + Polynomial.C ((j : ℂ) + 1)) ^ (a - 1) *
        ∏ l ∈ (Finset.range (n + 1)).erase j,
          (Polynomial.X + Polynomial.C ((l : ℂ) + 1)) ^ a).Monic :=
      ((Polynomial.monic_X_add_C _).pow (a - 1)).mul hprod_monic
    have hdeg : ((Polynomial.X + Polynomial.C ((j : ℂ) + 1)) ^ (a - 1) *
        ∏ l ∈ (Finset.range (n + 1)).erase j,
          (Polynomial.X + Polynomial.C ((l : ℂ) + 1)) ^ a).natDegree = a * (n + 1) - 1 := by
      rw [((Polynomial.monic_X_add_C ((j : ℂ) + 1)).pow (a - 1)).natDegree_mul hprod_monic]
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one, hprod_deg, Nat.mul_succ]
      omega
    rw [← hdeg, hmonic.coeff_natDegree, mul_one]
  unfold Audit.A4011.rivoalP
  simp only [one_ne_zero, ↓reduceIte, one_pow, mul_one]
  rw [← hrhs, ← heq, hlhs]

lemma iteratedDeriv_comp_neg_sub (f : ℂ → ℂ) (c : ℂ) :
    ∀ (m : ℕ) (x : ℂ),
      iteratedDeriv m (fun t : ℂ => f (-t - c)) x = (-1 : ℂ) ^ m * iteratedDeriv m f (-x - c) := by
  intro m
  induction m with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun t : ℂ => f (-t - c)) =
        fun t : ℂ => (-1 : ℂ) ^ m * iteratedDeriv m f (-t - c) := funext ih
    rw [hfun, deriv_const_mul_field]
    have hcomp : deriv (fun t : ℂ => iteratedDeriv m f (-t - c)) x =
        -deriv (iteratedDeriv m f) (-x - c) := by
      have h1 : deriv (fun t : ℂ => (fun u : ℂ => iteratedDeriv m f (u - c)) (-t)) x =
          -deriv (fun u : ℂ => iteratedDeriv m f (u - c)) (-x) :=
        deriv_comp_neg (fun u : ℂ => iteratedDeriv m f (u - c)) x
      have h2 : deriv (fun u : ℂ => iteratedDeriv m f (u - c)) (-x) =
          deriv (iteratedDeriv m f) (-x - c) :=
        deriv_comp_sub_const (iteratedDeriv m f) c (-x)
      exact h1.trans (congrArg Neg.neg h2)
    rw [hcomp, ← iteratedDeriv_succ, pow_succ]
    ring

lemma rivoalNumerator_symm (a r n : ℕ) (t : ℂ) :
    Audit.A4011.rivoalNumerator a r n (-t - (n : ℂ) - 2) =
      Audit.A4011.rivoalNumerator a r n t := by
  unfold Audit.A4011.rivoalNumerator Audit.A4011.rising
  have h1 : ∏ j ∈ Finset.range (r * n), (-t - (n : ℂ) - 2 - ((r * n : ℕ) : ℂ) + 1 + (j : ℂ)) =
      (-1 : ℂ) ^ (r * n) * ∏ j ∈ Finset.range (r * n), (t + (n : ℂ) + 2 + (j : ℂ)) := by
    rw [← Finset.prod_range_reflect (fun j => -t - (n : ℂ) - 2 - ((r * n : ℕ) : ℂ) + 1 + (j : ℂ)) (r * n)]
    have hconst : (-1 : ℂ) ^ (r * n) = ∏ _j ∈ Finset.range (r * n), (-1 : ℂ) := by simp
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt : j < r * n := Finset.mem_range.mp hj
    have hsub : ((r * n - 1 - j : ℕ) : ℂ) = ((r * n : ℕ) : ℂ) - 1 - (j : ℂ) := by
      have : r * n - 1 - j + (j + 1) = r * n := by omega
      have hcast : ((r * n - 1 - j : ℕ) : ℂ) + ((j : ℂ) + 1) = ((r * n : ℕ) : ℂ) := by
        exact_mod_cast this
      linear_combination hcast
    rw [hsub]; ring
  have h2 : ∏ j ∈ Finset.range (r * n), (-t - (n : ℂ) - 2 + (n : ℂ) + 2 + (j : ℂ)) =
      (-1 : ℂ) ^ (r * n) * ∏ j ∈ Finset.range (r * n), (t - ((r * n : ℕ) : ℂ) + 1 + (j : ℂ)) := by
    rw [← Finset.prod_range_reflect (fun j => -t - (n : ℂ) - 2 + (n : ℂ) + 2 + (j : ℂ)) (r * n)]
    have hconst : (-1 : ℂ) ^ (r * n) = ∏ _j ∈ Finset.range (r * n), (-1 : ℂ) := by simp
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt : j < r * n := Finset.mem_range.mp hj
    have hsub : ((r * n - 1 - j : ℕ) : ℂ) = ((r * n : ℕ) : ℂ) - 1 - (j : ℂ) := by
      have : r * n - 1 - j + (j + 1) = r * n := by omega
      have hcast : ((r * n - 1 - j : ℕ) : ℂ) + ((j : ℂ) + 1) = ((r * n : ℕ) : ℂ) := by
        exact_mod_cast this
      linear_combination hcast
    rw [hsub]; ring
  rw [h1, h2]
  have hsq : (-1 : ℂ) ^ (r * n) * (-1 : ℂ) ^ (r * n) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination ((n.factorial : ℂ) ^ (a - 2 * r) *
    (∏ j ∈ Finset.range (r * n), (t + (n : ℂ) + 2 + (j : ℂ))) *
    (∏ j ∈ Finset.range (r * n), (t - ((r * n : ℕ) : ℂ) + 1 + (j : ℂ)))) * hsq

lemma rivoalCoeff_symm {a r n i j : ℕ} (hn : Even n) (ha : Odd a)
    (hj : j ∈ Finset.range (n + 1)) :
    Audit.A4011.rivoalCoeff a r n i (n - j) =
      (-1 : ℂ) ^ (a - i) * Audit.A4011.rivoalCoeff a r n i j := by
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  set g : ℕ → ℂ → ℂ := fun m t =>
    Audit.A4011.rivoalNumerator a r n t /
      ∏ l ∈ (Finset.range (n + 1)).erase m, (t + (l : ℂ) + 1) ^ a
  have hg_symm : ∀ t : ℂ, g j t = g (n - j) (-t - ((n : ℂ) + 2)) := by
    intro t
    dsimp only [g]
    have hnum : Audit.A4011.rivoalNumerator a r n (-t - ((n : ℂ) + 2)) =
        Audit.A4011.rivoalNumerator a r n t := by
      rw [show -t - ((n : ℂ) + 2) = -t - (n : ℂ) - 2 by ring]
      exact rivoalNumerator_symm a r n t
    have hden : (∏ l ∈ (Finset.range (n + 1)).erase (n - j),
        ((-t - ((n : ℂ) + 2)) + (l : ℂ) + 1) ^ a) =
        ∏ l ∈ (Finset.range (n + 1)).erase j, (t + (l : ℂ) + 1) ^ a := by
      have hcard : ((Finset.range (n + 1)).erase j).card = n := by
        rw [Finset.card_erase_of_mem hj, Finset.card_range]; omega
      have hbij : (∏ l ∈ (Finset.range (n + 1)).erase (n - j),
          ((-t - ((n : ℂ) + 2)) + (l : ℂ) + 1) ^ a) =
          ∏ l ∈ (Finset.range (n + 1)).erase j,
            ((-t - ((n : ℂ) + 2)) + ((n - l : ℕ) : ℂ) + 1) ^ a := by
        refine Finset.prod_bij (fun l _ => n - l) ?_ ?_ ?_ ?_
        · intro l hl
          have hne := (Finset.mem_erase.mp hl).1
          have hlt := Finset.mem_range.mp (Finset.mem_erase.mp hl).2
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        · intro l₁ hl₁ l₂ hl₂ heq
          have h1 := Finset.mem_range.mp (Finset.mem_erase.mp hl₁).2
          have h2 := Finset.mem_range.mp (Finset.mem_erase.mp hl₂).2
          omega
        · intro l hl
          have hne := (Finset.mem_erase.mp hl).1
          have hlt := Finset.mem_range.mp (Finset.mem_erase.mp hl).2
          exact ⟨n - l, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩
        · intro l hl
          have hlt := Finset.mem_range.mp (Finset.mem_erase.mp hl).2
          have hnn : n - (n - l) = l := by omega
          rw [hnn]
      rw [hbij]
      have hneg : (∏ l ∈ (Finset.range (n + 1)).erase j,
          ((-t - ((n : ℂ) + 2)) + ((n - l : ℕ) : ℂ) + 1) ^ a) =
          ∏ l ∈ (Finset.range (n + 1)).erase j, ((-1 : ℂ) ^ a * (t + (l : ℂ) + 1) ^ a) := by
        refine Finset.prod_congr rfl fun l hl => ?_
        have hle : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hl).2)
        rw [Nat.cast_sub hle, ← mul_pow]
        congr 1; ring
      rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, hcard, ← pow_mul]
      have heven : Even (a * n) := hn.mul_left a
      rw [heven.neg_one_pow, one_mul]
    rw [hnum, hden]
  unfold Audit.A4011.rivoalCoeff
  have hfn : (fun t : ℂ => Audit.A4011.rivoalNumerator a r n t /
      ∏ l ∈ (Finset.range (n + 1)).erase j, (t + (l : ℂ) + 1) ^ a) =
      fun t : ℂ => g (n - j) (-t - ((n : ℂ) + 2)) := funext hg_symm
  rw [hfn, iteratedDeriv_comp_neg_sub (g (n - j)) ((n : ℂ) + 2) (a - i) (-((j : ℂ) + 1))]
  have hpt : -(-((j : ℂ) + 1)) - ((n : ℂ) + 2) = -(((n - j : ℕ) : ℂ) + 1) := by
    rw [Nat.cast_sub hj_le]; ring
  rw [hpt]
  have hinv : (-1 : ℂ) ^ (a - i) * (-1 : ℂ) ^ (a - i) = 1 := by
    rw [← mul_pow]; norm_num
  have _ := ha
  dsimp only [g]
  rw [mul_div_assoc, ← mul_assoc, hinv, one_mul]

lemma rivoalP_even_eq_zero {a r n i : ℕ} (hn : Even n) (ha : Odd a) (hi_pos : 1 ≤ i)
    (hi_le : i ≤ a) (hi_even : Even i) :
    Audit.A4011.rivoalP a r n i 1 = 0 := by
  unfold Audit.A4011.rivoalP
  rw [ite_eq_right_iff.mpr (fun h => by omega)]
  simp only [one_pow, mul_one]
  have hodd : Odd (a - i) := by
    obtain ⟨ka, rfl⟩ := ha
    obtain ⟨ki, rfl⟩ := hi_even
    exact ⟨ka - ki, by omega⟩
  have hneg : ∑ j ∈ Finset.range (n + 1), Audit.A4011.rivoalCoeff a r n i j =
      -(∑ j ∈ Finset.range (n + 1), Audit.A4011.rivoalCoeff a r n i j) := by
    conv_lhs =>
      rw [← Finset.sum_range_reflect (fun j => Audit.A4011.rivoalCoeff a r n i j) (n + 1)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsub : n + 1 - 1 - j = n - j := by omega
    rw [hsub, rivoalCoeff_symm hn ha hj, hodd.neg_one_pow, neg_one_mul]
  have h2 : (2 : ℂ) * ∑ j ∈ Finset.range (n + 1), Audit.A4011.rivoalCoeff a r n i j = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma sum_range_shift (f : ℕ → ℂ) (N j : ℕ) :
    ∑ k ∈ Finset.range N, f (k + j) =
      (∑ m ∈ Finset.range N, f m) - (∑ m ∈ Finset.range j, f m) +
        (∑ m ∈ Finset.range j, f (N + m)) := by
  have h1 : ∑ m ∈ Finset.range (N + j), f m =
      (∑ m ∈ Finset.range N, f m) + ∑ m ∈ Finset.range j, f (N + m) :=
    Finset.sum_range_add f N j
  have h2 : ∑ m ∈ Finset.range (j + N), f m =
      (∑ m ∈ Finset.range j, f m) + ∑ k ∈ Finset.range N, f (j + k) :=
    Finset.sum_range_add f j N
  have h3 : ∑ k ∈ Finset.range N, f (j + k) = ∑ k ∈ Finset.range N, f (k + j) :=
    Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm]
  rw [Nat.add_comm j N, h3] at h2
  linear_combination h1 - h2

lemma rivoalRational_sum_range {a r n : ℕ} (ar : Audit.A4011.admissibleRivoal a r)
    (hn : Even n) (ha : Odd a) (ha3 : 3 ≤ a) (N : ℕ) :
    ∑ k ∈ Finset.range N, Audit.A4011.rivoalRational a r n (k : ℂ) =
      Audit.A4011.rivoalP a r n 0 1 +
      (∑ i ∈ Finset.range ((a - 1) / 2),
        Audit.A4011.rivoalP a r n (2 * (i + 1) + 1) 1 *
          ∑ m ∈ Finset.range N, (((m : ℂ) + 1) ^ (2 * (i + 1) + 1))⁻¹) +
      ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
        Audit.A4011.rivoalCoeff a r n i j *
          ∑ m ∈ Finset.range j, ((((N + m : ℕ) : ℂ) + 1) ^ i)⁻¹ := by
  have hstep1 : ∑ k ∈ Finset.range N, Audit.A4011.rivoalRational a r n (k : ℂ) =
      ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
        Audit.A4011.rivoalCoeff a r n i j *
          ∑ k ∈ Finset.range N, ((((k + j : ℕ) : ℂ) + 1) ^ i)⁻¹ := by
    calc ∑ k ∈ Finset.range N, Audit.A4011.rivoalRational a r n (k : ℂ)
        = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
            Audit.A4011.rivoalCoeff a r n i j / ((k : ℂ) + (j : ℂ) + 1) ^ i := by
          refine Finset.sum_congr rfl fun k _ => rivoalRational_pole_decomp ar fun j _ => ?_
          have hre : (0 : ℝ) < ((k : ℂ) + (j : ℂ) + 1).re := by
            simp; positivity
          intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
      _ = ∑ i ∈ Finset.Icc 1 a, ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1),
            Audit.A4011.rivoalCoeff a r n i j / ((k : ℂ) + (j : ℂ) + 1) ^ i := Finset.sum_comm
      _ = ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range N,
            Audit.A4011.rivoalCoeff a r n i j / ((k : ℂ) + (j : ℂ) + 1) ^ i := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Nat.cast_add, div_eq_mul_inv]
  rw [hstep1]
  have hstep2 : ∀ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
      Audit.A4011.rivoalCoeff a r n i j *
        ∑ k ∈ Finset.range N, ((((k + j : ℕ) : ℂ) + 1) ^ i)⁻¹ =
      (∑ j ∈ Finset.range (n + 1), Audit.A4011.rivoalCoeff a r n i j) *
        (∑ m ∈ Finset.range N, (((m : ℂ) + 1) ^ i)⁻¹) -
      (∑ j ∈ Finset.range (n + 1), Audit.A4011.rivoalCoeff a r n i j *
        ∑ m ∈ Finset.range j, (((m : ℂ) + 1) ^ i)⁻¹) +
      (∑ j ∈ Finset.range (n + 1), Audit.A4011.rivoalCoeff a r n i j *
        ∑ m ∈ Finset.range j, ((((N + m : ℕ) : ℂ) + 1) ^ i)⁻¹) := by
    intro i _
    have hshift : ∀ j ∈ Finset.range (n + 1),
        Audit.A4011.rivoalCoeff a r n i j *
          ∑ k ∈ Finset.range N, ((((k + j : ℕ) : ℂ) + 1) ^ i)⁻¹ =
        Audit.A4011.rivoalCoeff a r n i j * (∑ m ∈ Finset.range N, (((m : ℂ) + 1) ^ i)⁻¹) -
        Audit.A4011.rivoalCoeff a r n i j * (∑ m ∈ Finset.range j, (((m : ℂ) + 1) ^ i)⁻¹) +
        Audit.A4011.rivoalCoeff a r n i j *
          (∑ m ∈ Finset.range j, ((((N + m : ℕ) : ℂ) + 1) ^ i)⁻¹) := by
      intro j _
      rw [sum_range_shift (fun m => (((m : ℂ) + 1) ^ i)⁻¹) N j]
      ring
    rw [Finset.sum_congr rfl hshift, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
  rw [Finset.sum_congr rfl hstep2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hP0 : -(∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
      Audit.A4011.rivoalCoeff a r n i j * ∑ m ∈ Finset.range j, (((m : ℂ) + 1) ^ i)⁻¹) =
      Audit.A4011.rivoalP a r n 0 1 := by
    unfold Audit.A4011.rivoalP
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    refine congrArg Neg.neg ?_
    have hIcc : Finset.Icc 1 a = (Finset.range a).image (· + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨l, hl, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun x _ y _ h => by omega)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_range_succ']
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [one_div]
  have hmain : ∑ i ∈ Finset.Icc 1 a,
      (∑ j ∈ Finset.range (n + 1), Audit.A4011.rivoalCoeff a r n i j) *
        (∑ m ∈ Finset.range N, (((m : ℂ) + 1) ^ i)⁻¹) =
      ∑ i ∈ Finset.range ((a - 1) / 2),
        Audit.A4011.rivoalP a r n (2 * (i + 1) + 1) 1 *
          ∑ m ∈ Finset.range N, (((m : ℂ) + 1) ^ (2 * (i + 1) + 1))⁻¹ := by
    have hterm_zero : ∀ i ∈ Finset.Icc 1 a,
        i ∉ (Finset.range ((a - 1) / 2)).image (fun k => 2 * (k + 1) + 1) →
        (∑ j ∈ Finset.range (n + 1), Audit.A4011.rivoalCoeff a r n i j) *
          (∑ m ∈ Finset.range N, (((m : ℂ) + 1) ^ i)⁻¹) = 0 := by
      intro i hi hnot
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hia : i ≤ a := (Finset.mem_Icc.mp hi).2
      have hP_eq : ∑ j ∈ Finset.range (n + 1), Audit.A4011.rivoalCoeff a r n i j =
          Audit.A4011.rivoalP a r n i 1 := by
        unfold Audit.A4011.rivoalP
        rw [ite_eq_right_iff.mpr (fun h => by omega)]
        simp
      rw [hP_eq]
      rcases Nat.even_or_odd i with hev | hodd
      · rw [rivoalP_even_eq_zero hn ha hi1 hia hev, zero_mul]
      · by_cases hi_eq1 : i = 1
        · rw [hi_eq1, rivoalP_one_eq_zero ar ha3, zero_mul]
        · exfalso
          apply hnot
          rw [Finset.mem_image]
          obtain ⟨k, hk⟩ := hodd
          obtain ⟨ka, hka⟩ := ha
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    have hsub : (Finset.range ((a - 1) / 2)).image (fun k => 2 * (k + 1) + 1) ⊆ Finset.Icc 1 a := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have hklt := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub hterm_zero,
      Finset.sum_image (fun x _ y _ h => by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    unfold Audit.A4011.rivoalP
    rw [ite_eq_right_iff.mpr (fun h => by omega)]
    simp
  rw [hmain, ← hP0]
  ring

lemma tendsto_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ → ℂ) (a : ι → ℂ)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun N => ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prove_claim_9 : Audit.A4011.claim_9 := by
  intro a r n ar hn ha ha3
  have hsumm := Audit.A4011.prove_claim_7 a r n 1 ar (by simp)
  have htend_lhs : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, Audit.A4011.rivoalRational a r n (k : ℂ))
      Filter.atTop (nhds (Audit.A4011.rivoalSeries a r n 1)) := by
    have h := hsumm.hasSum.tendsto_sum_nat
    refine h.congr fun N => Finset.sum_congr rfl fun k _ => ?_
    simp [Audit.A4011.rivoalTerm]
  have hpart := rivoalRational_sum_range ar hn ha ha3
  have htend_rhs : Filter.Tendsto
      (fun N : ℕ =>
        Audit.A4011.rivoalP a r n 0 1 +
        (∑ i ∈ Finset.range ((a - 1) / 2),
          Audit.A4011.rivoalP a r n (2 * (i + 1) + 1) 1 *
            ∑ m ∈ Finset.range N, (((m : ℂ) + 1) ^ (2 * (i + 1) + 1))⁻¹) +
        ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
          Audit.A4011.rivoalCoeff a r n i j *
            ∑ m ∈ Finset.range j, ((((N + m : ℕ) : ℂ) + 1) ^ i)⁻¹)
      Filter.atTop
      (nhds (Audit.A4011.rivoalP a r n 0 1 +
        ∑ i ∈ Finset.range ((a - 1) / 2),
          Audit.A4011.rivoalP a r n (2 * (i + 1) + 1) 1 *
            Audit.A4011.zetaPositive (2 * (i + 1) + 1))) := by
    have hmain_lim : Filter.Tendsto
        (fun N : ℕ => ∑ i ∈ Finset.range ((a - 1) / 2),
          Audit.A4011.rivoalP a r n (2 * (i + 1) + 1) 1 *
            ∑ m ∈ Finset.range N, (((m : ℂ) + 1) ^ (2 * (i + 1) + 1))⁻¹)
        Filter.atTop
        (nhds (∑ i ∈ Finset.range ((a - 1) / 2),
          Audit.A4011.rivoalP a r n (2 * (i + 1) + 1) 1 *
            Audit.A4011.zetaPositive (2 * (i + 1) + 1))) := by
      refine tendsto_sum_finset _ _ _ fun i _ => tendsto_const_nhds.mul ?_
      have hsumm_z : Summable (fun m : ℕ => (((m : ℂ) + 1) ^ (2 * (i + 1) + 1))⁻¹) := by
        have hreal : Summable (fun m : ℕ => (((m : ℝ) + 1) ^ (2 * (i + 1) + 1))⁻¹) := by
          have hp : (1 : ℝ) < ((2 * (i + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * (i + 1) + 1)
          have h1 := (Real.summable_nat_rpow_inv.mpr hp).comp_injective Nat.succ_injective
          exact h1.congr fun m => by
            dsimp only [Function.comp_def]
            rw [Nat.cast_succ, Real.rpow_natCast]
        refine Summable.of_norm ?_
        refine hreal.congr fun m => ?_
        rw [norm_inv, norm_pow]
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hcast : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      exact hsumm_z.hasSum.tendsto_sum_nat
    have htail_lim : Filter.Tendsto
        (fun N : ℕ => ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
          Audit.A4011.rivoalCoeff a r n i j *
            ∑ m ∈ Finset.range j, ((((N + m : ℕ) : ℂ) + 1) ^ i)⁻¹)
        Filter.atTop (nhds 0) := by
      have hzero : (0 : ℂ) = ∑ _i ∈ Finset.Icc 1 a, ∑ _j ∈ Finset.range (n + 1),
          Audit.A4011.rivoalCoeff a r n _i _j * ∑ _m ∈ Finset.range _j, (0 : ℂ) := by simp
      rw [hzero]
      refine tendsto_sum_finset _ _ _ fun i hi => tendsto_sum_finset _ _ _ fun j _ =>
        tendsto_const_nhds.mul (tendsto_sum_finset _ _ _ fun m _ => ?_)
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
          Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 0))
      rw [norm_inv, norm_pow, one_div]
      have hcast : ((((N + m : ℕ) : ℂ) + 1)) = ((((N + m : ℕ) : ℝ) + 1 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine inv_anti₀ (by positivity) ?_
      have hge1 : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (N + m)]
      calc (N : ℝ) + 1 ≤ ((N + m : ℕ) : ℝ) + 1 := by push_cast; linarith
        _ = (((N + m : ℕ) : ℝ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ (((N + m : ℕ) : ℝ) + 1) ^ i := pow_le_pow_right₀ hge1 hi1
    simpa using (tendsto_const_nhds.add hmain_lim).add htail_lim
  exact tendsto_nhds_unique (htend_lhs.congr hpart) htend_rhs

/- ============================================================
   Part 3: Denominator Integrality (claim_13)
   ============================================================ -/

lemma rivoalLCM_eq_lcmUpto (n : ℕ) : Audit.A4011.rivoalLCM n = Nat.lcmUpto n := by
  unfold Audit.A4011.rivoalLCM Nat.lcmUpto
  have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hIcc, Finset.lcm_image]
  rfl

lemma dvd_rivoalLCM {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) : d ∣ Audit.A4011.rivoalLCM n := by
  unfold Audit.A4011.rivoalLCM
  have hmem : d - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hdvd := Finset.dvd_lcm (f := fun k => k + 1) hmem
  rwa [Nat.sub_add_cancel hd1] at hdvd

lemma rivoalLCM_pos (n : ℕ) : 0 < Audit.A4011.rivoalLCM n := by
  rw [rivoalLCM_eq_lcmUpto]
  exact Nat.lcmUpto_pos n

lemma int_prod_consecutive_dvd_factorial (a : ℤ) (n : ℕ) :
    (n.factorial : ℤ) ∣ ∏ v ∈ Finset.range n, (a + (v : ℤ)) := by
  have hnat : ∀ m : ℕ, (n.factorial : ℕ) ∣ ∏ v ∈ Finset.range n, (m + v) := by
    intro m
    have hdesc : ∏ v ∈ Finset.range n, (m + v) = Nat.descFactorial (m + n - 1) n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · induction n generalizing m with
        | zero => omega
        | succ k ih =>
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · rw [Finset.prod_range_succ, ih m hk]
            have hsub1 : m + (k + 1) - 1 = (m + k - 1) + 1 := by omega
            have h1 : Nat.descFactorial ((m + k - 1) + 1) (k + 1) =
                ((m + k - 1) + 1) * Nat.descFactorial (m + k - 1) k :=
              Nat.succ_descFactorial_succ (m + k - 1) k
            have heq : m + k = (m + k - 1) + 1 := by omega
            rw [hsub1, h1, mul_comm]
            exact congrArg (· * Nat.descFactorial (m + k - 1) k) heq
    rw [hdesc]
    exact Nat.factorial_dvd_descFactorial (m + n - 1) n
  by_cases ha0 : 0 ≤ a
  · lift a to ℕ using ha0
    have hcast : (∏ v ∈ Finset.range n, ((a : ℤ) + (v : ℤ))) =
        ((∏ v ∈ Finset.range n, (a + v) : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast]
    exact_mod_cast hnat a
  · by_cases hzero : ∃ v ∈ Finset.range n, a + (v : ℤ) = 0
    · obtain ⟨v, hv, hv0⟩ := hzero
      rw [Finset.prod_eq_zero hv hv0]
      exact dvd_zero _
    · push Not at hzero
      have hall_neg : a + (n : ℤ) ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have hv_lt : (-a).toNat < n := by omega
        have hv0 : a + ((-a).toNat : ℤ) = 0 := by omega
        exact hzero (-a).toNat (Finset.mem_range.mpr hv_lt) hv0
      set m : ℕ := (-(a + (n : ℤ)) + 1).toNat
      have hm_eq : (m : ℤ) = -(a + (n : ℤ)) + 1 := by omega
      have hprod_eq : ∏ v ∈ Finset.range n, (a + (v : ℤ)) =
          (-1 : ℤ) ^ n * ((∏ v ∈ Finset.range n, (m + v) : ℕ) : ℤ) := by
        rw [← Finset.prod_range_reflect (fun v => a + (v : ℤ)) n]
        have hconst : (-1 : ℤ) ^ n = ∏ _v ∈ Finset.range n, (-1 : ℤ) := by simp
        rw [hconst, Nat.cast_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v hv => ?_
        have hvlt := Finset.mem_range.mp hv
        have hsub : ((n - 1 - v : ℕ) : ℤ) = (n : ℤ) - 1 - (v : ℤ) := by omega
        rw [hsub, Nat.cast_add, hm_eq]
        ring
      rw [hprod_eq]
      exact dvd_mul_of_dvd_right (by exact_mod_cast hnat m) _

lemma prod_erase_sub_eq (n l : ℕ) (hl : l ≤ n) :
    (∏ m ∈ (Finset.range (n + 1)).erase l, ((m : ℂ) - (l : ℂ))) =
      (-1 : ℂ) ^ l * (l.factorial : ℂ) * ((n - l).factorial : ℂ) := by
  have hsplit : (Finset.range (n + 1)).erase l =
      Finset.range l ∪ (Finset.range (n - l)).image (fun k => l + 1 + k) := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨hne, hlt⟩
      by_cases hml : m < l
      · exact Or.inl hml
      · exact Or.inr ⟨m - (l + 1), by omega, by omega⟩
    · rintro (hml | ⟨k, hk, rfl⟩)
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
  have hdisj : Disjoint (Finset.range l) ((Finset.range (n - l)).image (fun k => l + 1 + k)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := Finset.mem_range.mp hm1
    rcases Finset.mem_image.mp hm2 with ⟨k, _, rfl⟩
    omega
  rw [hsplit, Finset.prod_union hdisj, Finset.prod_image (fun x _ y _ h => by omega)]
  have hfac : ∀ d : ℕ, (d.factorial : ℂ) = ∏ k ∈ Finset.range d, ((k : ℂ) + 1) := by
    intro d
    induction d with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  have hleft : (∏ m ∈ Finset.range l, ((m : ℂ) - (l : ℂ))) = (-1 : ℂ) ^ l * (l.factorial : ℂ) := by
    rw [← Finset.prod_range_reflect (fun m => (m : ℂ) - (l : ℂ)) l]
    have hconst : (-1 : ℂ) ^ l = ∏ _m ∈ Finset.range l, (-1 : ℂ) := by simp
    rw [hconst, hfac l, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hklt := Finset.mem_range.mp hk
    have hsub : ((l - 1 - k : ℕ) : ℂ) = (l : ℂ) - 1 - (k : ℂ) := by
      have : l - 1 - k + (k + 1) = l := by omega
      have hc : ((l - 1 - k : ℕ) : ℂ) + ((k : ℂ) + 1) = (l : ℂ) := by exact_mod_cast this
      linear_combination hc
    rw [hsub]; ring
  have hright : (∏ k ∈ Finset.range (n - l), (((l + 1 + k : ℕ) : ℂ) - (l : ℂ))) =
      ((n - l).factorial : ℂ) := by
    rw [hfac (n - l)]
    refine Finset.prod_congr rfl fun k _ => ?_
    push_cast; ring
  rw [hleft, hright]

lemma iteratedDeriv_inv_add_const (d : ℂ) :
    ∀ (m : ℕ) (x : ℂ), x + d ≠ 0 →
      iteratedDeriv m (fun t : ℂ => (t + d)⁻¹) x =
        (-1 : ℂ) ^ m * (m.factorial : ℂ) / (x + d) ^ (m + 1) := by
  intro m
  induction m with
  | zero => intro x _; simp [div_eq_mul_inv]
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun t : ℂ => (t + d)⁻¹) =ᶠ[nhds x]
        fun t : ℂ => (-1 : ℂ) ^ m * (m.factorial : ℂ) / (t + d) ^ (m + 1) := by
      have hopen : ∀ᶠ t in nhds x, t + d ≠ 0 :=
        (continuousAt_id.add continuousAt_const).eventually_ne hx
      filter_upwards [hopen] with t ht using ih t ht
    rw [hev.deriv_eq]
    have hderiv : HasDerivAt (fun t : ℂ => (-1 : ℂ) ^ m * (m.factorial : ℂ) / (t + d) ^ (m + 1))
        ((-1 : ℂ) ^ (m + 1) * ((m + 1).factorial : ℂ) / (x + d) ^ (m + 2)) x := by
      have h1 : HasDerivAt (fun t : ℂ => (t + d) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (x + d) ^ m) x := by
        have h1' := (hasDerivAt_pow (m + 1) (x + d)).comp x ((hasDerivAt_id x).add_const d)
        rw [mul_one] at h1'
        exact h1'
      have h2 := h1.inv (pow_ne_zero (m + 1) hx)
      have h3 := h2.const_mul ((-1 : ℂ) ^ m * (m.factorial : ℂ))
      have heq_fn : (fun t : ℂ => (-1 : ℂ) ^ m * (m.factorial : ℂ) / (t + d) ^ (m + 1)) =
          fun t : ℂ => (-1 : ℂ) ^ m * (m.factorial : ℂ) * ((t + d) ^ (m + 1))⁻¹ := by
        ext t; exact div_eq_mul_inv _ _
      rw [heq_fn]
      convert h3 using 1
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hpow1 : (x + d) ^ (m + 2) = (x + d) ^ m * (x + d) ^ 2 := by rw [← pow_add]
      have hpow2 : ((x + d) ^ (m + 1)) ^ 2 = (x + d) ^ m * (x + d) ^ m * (x + d) ^ 2 := by
        rw [pow_succ]; ring
      rw [hpow1, hpow2]
      field_simp [hx, pow_ne_zero m hx]
    exact hderiv.deriv

lemma iteratedDeriv_const_succ (c : ℂ) (m : ℕ) (x : ℂ) :
    iteratedDeriv (m + 1) (fun _ : ℂ => c) x = 0 := by
  induction m generalizing x with
  | zero => simp [iteratedDeriv_succ]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have h0 : iteratedDeriv (m + 1) (fun _ : ℂ => c) = fun _ => 0 := funext ih
    rw [h0, deriv_const]

def IsLcmScaled (n : ℕ) (t₀ : ℂ) (f : ℂ → ℂ) (K : ℕ) : Prop :=
  ContDiffAt ℂ K f t₀ ∧
  ∀ m ≤ K, ∃ z : ℤ,
    (Audit.A4011.rivoalLCM n : ℂ) ^ m * (iteratedDeriv m f t₀ / (m.factorial : ℂ)) = (z : ℂ)

lemma isLcmScaled_one (n : ℕ) (t₀ : ℂ) (K : ℕ) :
    IsLcmScaled n t₀ (fun _ : ℂ => (1 : ℂ)) K := by
  refine ⟨contDiffAt_const, fun m _ => ?_⟩
  rcases m with _ | m
  · exact ⟨1, by simp⟩
  · refine ⟨0, ?_⟩
    rw [iteratedDeriv_const_succ, zero_div, mul_zero, Int.cast_zero]

lemma isLcmScaled_mul {n : ℕ} {t₀ : ℂ} {f g : ℂ → ℂ} {K : ℕ}
    (hf : IsLcmScaled n t₀ f K) (hg : IsLcmScaled n t₀ g K) :
    IsLcmScaled n t₀ (fun t => f t * g t) K := by
  refine ⟨hf.1.mul hg.1, fun m hm => ?_⟩
  have hm_le : (m : WithTop ℕ∞) ≤ (K : WithTop ℕ∞) := by exact_mod_cast hm
  rw [iteratedDeriv_fun_mul (hf.1.of_le hm_le) (hg.1.of_le hm_le)]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ∃ z : ℤ,
        (Audit.A4011.rivoalLCM n : ℂ) ^ m *
          (((m.choose k : ℂ) * iteratedDeriv k f t₀ * iteratedDeriv (m - k) g t₀) /
            (m.factorial : ℂ)) = (z : ℂ) := by
    intro k hk
    have hkm : k ≤ m := Finset.mem_range_succ_iff.mp hk
    obtain ⟨zf, hzf⟩ := hf.2 k (le_trans hkm hm)
    obtain ⟨zg, hzg⟩ := hg.2 (m - k) (le_trans (Nat.sub_le m k) hm)
    refine ⟨zf * zg, ?_⟩
    rw [Int.cast_mul, ← hzf, ← hzg]
    have hch : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) = (m.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hpow : (Audit.A4011.rivoalLCM n : ℂ) ^ m =
        (Audit.A4011.rivoalLCM n : ℂ) ^ k * (Audit.A4011.rivoalLCM n : ℂ) ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkm]
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmkf : ((m - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    have hcn : (m.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    rw [hpow, ← hch]
    field_simp [hkf, hmkf, hcn]
  choose zf hzf using hterm
  refine ⟨∑ k ∈ Finset.range (m + 1), if hk : k ∈ Finset.range (m + 1) then zf k hk else 0, ?_⟩
  rw [Finset.sum_div, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [dif_pos hk]
  exact hzf k hk

lemma isLcmScaled_pow {n : ℕ} {t₀ : ℂ} {f : ℂ → ℂ} {K : ℕ}
    (hf : IsLcmScaled n t₀ f K) (e : ℕ) :
    IsLcmScaled n t₀ (fun t => f t ^ e) K := by
  induction e with
  | zero => simpa using isLcmScaled_one n t₀ K
  | succ e ih =>
    have heq : (fun t => f t ^ (e + 1)) = fun t => f t ^ e * f t := by ext t; exact pow_succ _ e
    rw [heq]
    exact isLcmScaled_mul ih hf

lemma isLcmScaled_prod {ι : Type*} [DecidableEq ι] {n : ℕ} {t₀ : ℂ} {K : ℕ}
    (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, IsLcmScaled n t₀ (f i) K) :
    IsLcmScaled n t₀ (fun t => ∏ i ∈ s, f i t) K := by
  induction s using Finset.induction_on with
  | empty => simpa using isLcmScaled_one n t₀ K
  | @insert x s hx ih =>
    have heq : (fun t => ∏ i ∈ insert x s, f i t) = fun t => f x t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert hx
    rw [heq]
    exact isLcmScaled_mul (hf x (Finset.mem_insert_self x s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isLcmScaled_simple_frac {n j K : ℕ} (hj : j ≤ n) (P : Polynomial ℂ) (c : ℤ)
    (hdeg : P.natDegree ≤ n) (hcoeff : P.coeff n = (c : ℂ))
    (heval : ∀ l ∈ Finset.range (n + 1), ∃ z : ℤ, P.eval (-((l : ℂ) + 1)) = (z : ℂ) * (n.factorial : ℂ)) :
    IsLcmScaled n (-((j : ℂ) + 1))
      (fun t : ℂ => P.eval t / ∏ l ∈ (Finset.range (n + 1)).erase j, (t + (l : ℂ) + 1)) K := by
  set t₀ : ℂ := -((j : ℂ) + 1)
  set D_poly : Polynomial ℂ :=
    ∏ l ∈ (Finset.range (n + 1)).erase j, (Polynomial.X + Polynomial.C ((l : ℂ) + 1))
  set D_fun : ℂ → ℂ := fun t => ∏ l ∈ (Finset.range (n + 1)).erase j, (t + (l : ℂ) + 1)
  have hD_eval : ∀ t : ℂ, D_poly.eval t = D_fun t := by
    intro t; dsimp only [D_poly, D_fun]
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; ring
  have hj_mem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hcard : ((Finset.range (n + 1)).erase j).card = n := by
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_range]; omega
  have hD_monic : D_poly.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _
  have hD_deg : D_poly.natDegree = n := by
    dsimp only [D_poly]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, hcard, smul_eq_mul, mul_one]
  have hD_ne : D_fun t₀ ≠ 0 := by
    dsimp only [D_fun]
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    have hlj := (Finset.mem_erase.mp hl).1
    intro h0; apply hlj
    have : (l : ℂ) = (j : ℂ) := by dsimp only [t₀] at h0; linear_combination h0
    exact Nat.cast_injective this
  have hcd : ContDiffAt ℂ K (fun t : ℂ => P.eval t / D_fun t) t₀ := by
    have hD_cd : ContDiffAt ℂ K D_fun t₀ := by
      have : D_fun = fun t => D_poly.eval t := funext fun t => (hD_eval t).symm
      rw [this]; exact poly_eval_contDiffAt D_poly K t₀
    exact (poly_eval_contDiffAt P K t₀).div hD_cd hD_ne
  refine ⟨hcd, fun m _ => ?_⟩
  rcases m with _ | m
  · -- m = 0: P(-(j+1)) / D_fun(-(j+1)) = z_j * (-1)^j * C(n, j)
    obtain ⟨zj, hzj⟩ := heval j hj_mem
    refine ⟨zj * (-1 : ℤ) ^ j * (n.choose j : ℤ), ?_⟩
    simp only [pow_zero, one_mul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have hD_val : D_fun t₀ = (-1 : ℂ) ^ j * (j.factorial : ℂ) * ((n - j).factorial : ℂ) := by
      have h1 : D_fun t₀ = ∏ l ∈ (Finset.range (n + 1)).erase j, ((l : ℂ) - (j : ℂ)) := by
        dsimp only [D_fun, t₀]
        refine Finset.prod_congr rfl fun l _ => by ring
      rw [h1, prod_erase_sub_eq n j hj]
    change P.eval t₀ / D_fun t₀ = _
    rw [hzj, hD_val]
    have hch : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) = (n.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnjf : ((n - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have hne1 : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    rw [← hch]
    push_cast
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero hne1 hjf) hnjf)]
    calc (zj : ℂ) * ((n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ))
        = (zj : ℂ) * (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) * 1 := by ring
      _ = (zj : ℂ) * (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) *
            ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) := by rw [hsign]
      _ = (zj : ℂ) * (-1 : ℂ) ^ j * (n.choose j : ℂ) *
            ((-1 : ℂ) ^ j * (j.factorial : ℂ) * ((n - j).factorial : ℂ)) := by ring
  · -- m + 1 >= 1: simple pole decomposition
    -- For each l in (range (n+1)).erase j, define b_l = z_l * (-1)^l * C(n, l) and A_l = ((j : C) - l) * b_l
    choose zl hzl using heval
    let b_int : ℕ → ℤ := fun l =>
      if hl : l ∈ Finset.range (n + 1) then zl l hl * (-1 : ℤ) ^ l * (n.choose l : ℤ) else 0
    let A_res : ℕ → ℂ := fun l => ((j : ℂ) - (l : ℂ)) * (b_int l : ℂ)
    have hA_eq : ∀ l ∈ (Finset.range (n + 1)).erase j,
        A_res l * (∏ k ∈ ((Finset.range (n + 1)).erase j).erase l, ((k : ℂ) - (l : ℂ))) =
          P.eval (-((l : ℂ) + 1)) := by
      intro l hl
      have hl_mem : l ∈ Finset.range (n + 1) := (Finset.mem_erase.mp hl).2
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl_mem)
      have hj_in_l : j ∈ (Finset.range (n + 1)).erase l := Finset.mem_erase.mpr ⟨hlj.symm, hj_mem⟩
      have herase_comm : ((Finset.range (n + 1)).erase j).erase l =
          ((Finset.range (n + 1)).erase l).erase j := Finset.erase_right_comm
      have hprod_full : ((j : ℂ) - (l : ℂ)) *
          (∏ k ∈ ((Finset.range (n + 1)).erase j).erase l, ((k : ℂ) - (l : ℂ))) =
          (-1 : ℂ) ^ l * (l.factorial : ℂ) * ((n - l).factorial : ℂ) := by
        have hmpe := Finset.mul_prod_erase ((Finset.range (n + 1)).erase l)
          (fun k : ℕ => (k : ℂ) - (l : ℂ)) hj_in_l
        rw [herase_comm, hmpe, prod_erase_sub_eq n l hl_le]
      dsimp only [A_res, b_int]
      rw [dif_pos hl_mem, hzl l hl_mem]
      have hch : (n.choose l : ℂ) * (l.factorial : ℂ) * ((n - l).factorial : ℂ) = (n.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl_le
      have hsign : (-1 : ℂ) ^ l * (-1 : ℂ) ^ l = 1 := by rw [← mul_pow]; norm_num
      push_cast
      calc ((j : ℂ) - (l : ℂ)) * ((zl l hl_mem : ℂ) * (-1 : ℂ) ^ l * (n.choose l : ℂ)) *
            ∏ k ∈ ((Finset.range (n + 1)).erase j).erase l, ((k : ℂ) - (l : ℂ))
          = (zl l hl_mem : ℂ) * (-1 : ℂ) ^ l * (n.choose l : ℂ) *
              (((j : ℂ) - (l : ℂ)) *
                ∏ k ∈ ((Finset.range (n + 1)).erase j).erase l, ((k : ℂ) - (l : ℂ))) := by ring
        _ = (zl l hl_mem : ℂ) * (-1 : ℂ) ^ l * (n.choose l : ℂ) *
              ((-1 : ℂ) ^ l * (l.factorial : ℂ) * ((n - l).factorial : ℂ)) := by rw [hprod_full]
        _ = (zl l hl_mem : ℂ) * ((-1 : ℂ) ^ l * (-1 : ℂ) ^ l) *
              ((n.choose l : ℂ) * (l.factorial : ℂ) * ((n - l).factorial : ℂ)) := by ring
        _ = (zl l hl_mem : ℂ) * (n.factorial : ℂ) := by rw [hsign, hch, mul_one]
    -- Prove polynomial identity P = C c * D_poly + ∑_{l ≠ j} C (A_res l) * ∏_{k ≠ j, l} (X + k + 1)
    let R_poly : Polynomial ℂ :=
      Polynomial.C (c : ℂ) * D_poly +
        ∑ l ∈ (Finset.range (n + 1)).erase j,
          Polynomial.C (A_res l) *
            ∏ k ∈ ((Finset.range (n + 1)).erase j).erase l,
              (Polynomial.X + Polynomial.C ((k : ℂ) + 1))
    have hP_eq_R : P = R_poly := by
      set diff := P - R_poly
      have hdiff_deg : diff.natDegree < n ∨ diff = 0 := by
        by_cases h0 : diff = 0
        · exact Or.inr h0
        · left
          -- Both P and R_poly have degree <= n and same coeff at n (equal to c)!
          have hR_deg_le : R_poly.natDegree ≤ n := by
            dsimp only [R_poly]
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
            · exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, hD_deg, zero_add])
            · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
              change ((Finset.range (n + 1)).erase j).sup _ ≤ n
              rw [Finset.sup_le_iff]
              intro l hl
              have hcard2 : (((Finset.range (n + 1)).erase j).erase l).card = n - 1 := by
                rw [Finset.card_erase_of_mem hl, hcard]
              have hpd : (∏ k ∈ ((Finset.range (n + 1)).erase j).erase l,
                  (Polynomial.X + Polynomial.C ((k : ℂ) + 1))).natDegree = n - 1 := by
                rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
                simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, hcard2, smul_eq_mul, mul_one]
              exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, hpd]; omega)
          have hdiff_le : diff.natDegree ≤ n :=
            le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg hR_deg_le)
          have hdiff_coeff_n : diff.coeff n = 0 := by
            have hDc : D_poly.coeff n = 1 := by
              rw [← hD_deg]; exact hD_monic.coeff_natDegree
            dsimp only [diff, R_poly]
            rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
              hDc, mul_one, hcoeff, poly_coeff_sum]
            have hsum0 : ∑ l ∈ (Finset.range (n + 1)).erase j,
                (Polynomial.C (A_res l) *
                  ∏ k ∈ ((Finset.range (n + 1)).erase j).erase l,
                    (Polynomial.X + Polynomial.C ((k : ℂ) + 1))).coeff n = 0 := by
              refine Finset.sum_eq_zero fun l hl => ?_
              apply Polynomial.coeff_eq_zero_of_natDegree_lt
              have hn_pos : 1 ≤ n := by
                have hne := (Finset.mem_erase.mp hl).1
                have hlt := Finset.mem_range.mp (Finset.mem_erase.mp hl).2
                omega
              have hcard2 : (((Finset.range (n + 1)).erase j).erase l).card = n - 1 := by
                rw [Finset.card_erase_of_mem hl, hcard]
              have hpd : (∏ k ∈ ((Finset.range (n + 1)).erase j).erase l,
                  (Polynomial.X + Polynomial.C ((k : ℂ) + 1))).natDegree = n - 1 := by
                rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
                simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, hcard2, smul_eq_mul, mul_one]
              have hlt1 : (Polynomial.C (A_res l) *
                  ∏ k ∈ ((Finset.range (n + 1)).erase j).erase l,
                    (Polynomial.X + Polynomial.C ((k : ℂ) + 1))).natDegree ≤ n - 1 := by
                refine le_trans Polynomial.natDegree_mul_le ?_
                rw [Polynomial.natDegree_C, hpd, zero_add]
              omega
            rw [hsum0, add_zero, sub_self]
          exact lt_of_le_of_ne hdiff_le fun heq =>
            Polynomial.leadingCoeff_ne_zero.mpr h0 (by rw [Polynomial.leadingCoeff, heq, hdiff_coeff_n])
      rcases hdiff_deg with hlt | h0
      · have hroots : ∀ l ∈ (Finset.range (n + 1)).erase j, diff.eval (-((l : ℂ) + 1)) = 0 := by
          intro l hl
          dsimp only [diff, R_poly]
          rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            hD_eval, poly_eval_sum]
          have hDl : D_fun (-((l : ℂ) + 1)) = 0 := by
            dsimp only [D_fun]
            exact Finset.prod_eq_zero hl (by ring)
          rw [hDl, mul_zero, zero_add, ← Finset.add_sum_erase _ _ hl]
          have hrest0 : ∑ l' ∈ ((Finset.range (n + 1)).erase j).erase l,
              (Polynomial.C (A_res l') *
                ∏ k ∈ ((Finset.range (n + 1)).erase j).erase l',
                  (Polynomial.X + Polynomial.C ((k : ℂ) + 1))).eval (-((l : ℂ) + 1)) = 0 := by
            refine Finset.sum_eq_zero fun l' hl' => ?_
            rw [Polynomial.eval_mul, Polynomial.eval_prod]
            have hl_in : l ∈ ((Finset.range (n + 1)).erase j).erase l' :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl').1.symm, hl⟩
            rw [Finset.prod_eq_zero hl_in (by simp), mul_zero]
          rw [hrest0, add_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
          have hprod_eval : (∏ k ∈ ((Finset.range (n + 1)).erase j).erase l,
              (Polynomial.X + Polynomial.C ((k : ℂ) + 1)).eval (-((l : ℂ) + 1))) =
              ∏ k ∈ ((Finset.range (n + 1)).erase j).erase l, ((k : ℂ) - (l : ℂ)) := by
            refine Finset.prod_congr rfl fun k _ => ?_
            simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; ring
          rw [hprod_eval, hA_eq l hl, sub_self]
        let S_roots : Finset ℂ := ((Finset.range (n + 1)).erase j).image (fun l : ℕ => -((l : ℂ) + 1))
        have hS_card : S_roots.card = n := by
          dsimp only [S_roots]
          rw [Finset.card_image_of_injective _ (fun x y h => by
            have : (x : ℂ) = (y : ℂ) := by linear_combination -h
            exact Nat.cast_injective this), hcard]
        have hdiff0 : diff = 0 := by
          refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' diff S_roots ?_ (by omega)
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
          exact hroots l hl
        exact sub_eq_zero.mp hdiff0
      · exact sub_eq_zero.mp h0
    -- Now on a neighborhood of t₀, f t = c + ∑_{l ≠ j} A_res l / (t + l + 1)!
    have hev : (fun t : ℂ => P.eval t / D_fun t) =ᶠ[nhds t₀]
        fun t : ℂ => (c : ℂ) + ∑ l ∈ (Finset.range (n + 1)).erase j, A_res l * (t + ((l : ℂ) + 1))⁻¹ := by
      have hopen : ∀ᶠ t in nhds t₀, D_fun t ≠ 0 := by
        have hD_cd : ContinuousAt D_fun t₀ := by
          have : D_fun = fun t => D_poly.eval t := funext fun t => (hD_eval t).symm
          rw [this]; exact (poly_eval_contDiffAt D_poly 0 t₀).continuousAt
        exact hD_cd.eventually_ne hD_ne
      filter_upwards [hopen] with t ht
      rw [hP_eq_R]
      dsimp only [R_poly]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hD_eval, poly_eval_sum,
        add_div, mul_div_cancel_right₀ _ ht, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have htl_ne : t + (l : ℂ) + 1 ≠ 0 := by
        intro h0; apply ht
        dsimp only [D_fun]
        exact Finset.prod_eq_zero hl h0
      have hD_split : D_fun t = (t + (l : ℂ) + 1) *
          ∏ k ∈ ((Finset.range (n + 1)).erase j).erase l, (t + (k : ℂ) + 1) := by
        dsimp only [D_fun]; exact (Finset.mul_prod_erase _ _ hl).symm
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, hD_split]
      have hpe : (∏ k ∈ ((Finset.range (n + 1)).erase j).erase l,
          (Polynomial.X + Polynomial.C ((k : ℂ) + 1)).eval t) =
          ∏ k ∈ ((Finset.range (n + 1)).erase j).erase l, (t + (k : ℂ) + 1) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; ring
      rw [hpe]
      have hprod_ne : ∏ k ∈ ((Finset.range (n + 1)).erase j).erase l, (t + (k : ℂ) + 1) ≠ 0 := by
        intro h0; apply ht; rw [hD_split, h0, mul_zero]
      have hadd : t + ((l : ℂ) + 1) = t + (l : ℂ) + 1 := by ring
      rw [hadd, mul_div_mul_right _ _ hprod_ne, div_eq_mul_inv]
    rw [hev.iteratedDeriv_eq (m + 1)]
    have hsum_cd : ∀ l ∈ (Finset.range (n + 1)).erase j,
        ContDiffAt ℂ (m + 1) (fun t : ℂ => A_res l * (t + ((l : ℂ) + 1))⁻¹) t₀ := by
      intro l hl
      have hne : t₀ + ((l : ℂ) + 1) ≠ 0 := by
        have hlj := (Finset.mem_erase.mp hl).1
        intro h0; apply hlj
        have : (l : ℂ) = (j : ℂ) := by dsimp only [t₀] at h0; linear_combination h0
        exact Nat.cast_injective this
      exact contDiffAt_const.mul ((contDiffAt_id.add contDiffAt_const).inv hne)
    rw [iteratedDeriv_fun_add contDiffAt_const (ContDiffAt.sum hsum_cd),
      iteratedDeriv_const_succ (c : ℂ) m t₀, zero_add,
      iteratedDeriv_fun_sum hsum_cd]
    have hterm_int : ∀ l ∈ (Finset.range (n + 1)).erase j,
        ∃ z : ℤ,
          (Audit.A4011.rivoalLCM n : ℂ) ^ (m + 1) *
            (iteratedDeriv (m + 1) (fun t : ℂ => A_res l * (t + ((l : ℂ) + 1))⁻¹) t₀ /
              ((m + 1).factorial : ℂ)) = (z : ℂ) := by
      intro l hl
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hl).2)
      have hne : t₀ + ((l : ℂ) + 1) ≠ 0 := by
        intro h0; apply hlj
        have : (l : ℂ) = (j : ℂ) := by dsimp only [t₀] at h0; linear_combination h0
        exact Nat.cast_injective this
      rw [iteratedDeriv_const_mul_field (A_res l), iteratedDeriv_inv_add_const _ (m + 1) t₀ hne]
      have hpt : t₀ + ((l : ℂ) + 1) = (l : ℂ) - (j : ℂ) := by dsimp only [t₀]; ring
      rw [hpt]
      have hlj_ne : (l : ℂ) - (j : ℂ) ≠ 0 := by rwa [← hpt]
      have hdvd_nat : Int.natAbs ((l : ℤ) - (j : ℤ)) ∣ Audit.A4011.rivoalLCM n :=
        dvd_rivoalLCM (by omega) (by omega)
      have hdvd_int : ((l : ℤ) - (j : ℤ)) ∣ (Audit.A4011.rivoalLCM n : ℤ) := by
        obtain ⟨q0, hq0⟩ := hdvd_nat
        rcases le_total (j : ℤ) (l : ℤ) with hle | hle
        · refine ⟨(q0 : ℤ), ?_⟩
          have h1 : (Int.natAbs ((l : ℤ) - (j : ℤ)) : ℤ) = (l : ℤ) - (j : ℤ) := by omega
          have h2 : (Audit.A4011.rivoalLCM n : ℤ) =
              (Int.natAbs ((l : ℤ) - (j : ℤ)) : ℤ) * (q0 : ℤ) := by exact_mod_cast hq0
          rw [h2, h1]
        · refine ⟨-(q0 : ℤ), ?_⟩
          have h1 : (Int.natAbs ((l : ℤ) - (j : ℤ)) : ℤ) = (j : ℤ) - (l : ℤ) := by omega
          have h2 : (Audit.A4011.rivoalLCM n : ℤ) =
              (Int.natAbs ((l : ℤ) - (j : ℤ)) : ℤ) * (q0 : ℤ) := by exact_mod_cast hq0
          rw [h2, h1]; ring
      obtain ⟨q, hq⟩ := hdvd_int
      refine ⟨-(b_int l) * (-1 : ℤ) ^ (m + 1) * q ^ (m + 1), ?_⟩
      have hq_c : (Audit.A4011.rivoalLCM n : ℂ) = ((l : ℂ) - (j : ℂ)) * (q : ℂ) := by
        exact_mod_cast hq
      have hfac_ne : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      dsimp only [A_res]
      rw [hq_c, mul_pow, pow_succ]
      push_cast
      field_simp [hfac_ne, hlj_ne, pow_ne_zero (m + 1) hlj_ne]
      ring
    choose zt hzt using hterm_int
    refine ⟨∑ l ∈ (Finset.range (n + 1)).erase j,
      if hl : l ∈ (Finset.range (n + 1)).erase j then zt l hl else 0, ?_⟩
    rw [Finset.sum_div, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [dif_pos hl]
    exact hzt l hl

lemma rising_mul_split (t : ℂ) (n : ℕ) :
    ∀ r : ℕ, Audit.A4011.rising t (r * n) =
      ∏ u ∈ Finset.range r, Audit.A4011.rising (t + ((u * n : ℕ) : ℂ)) n := by
  intro r
  induction r with
  | zero => simp [Audit.A4011.rising]
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih]
    unfold Audit.A4011.rising
    rw [show (r + 1) * n = r * n + n by ring, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; ring

lemma rivoalCoeff_lcm_int {a r n i j : ℕ} (ar : Audit.A4011.admissibleRivoal a r)
    (hi : 1 ≤ i) (hia : i ≤ a) (hj : j ≤ n) :
    ∃ z : ℤ,
      (Audit.A4011.rivoalLCM n : ℂ) ^ (a - i) * Audit.A4011.rivoalCoeff a r n i j = (z : ℂ) := by
  set t₀ : ℂ := -((j : ℂ) + 1)
  set D_fun : ℂ → ℂ := fun t => ∏ l ∈ (Finset.range (n + 1)).erase j, (t + (l : ℂ) + 1)
  have hfactor : (fun t : ℂ => Audit.A4011.rivoalNumerator a r n t /
      ∏ l ∈ (Finset.range (n + 1)).erase j, (t + (l : ℂ) + 1) ^ a) =
      fun t : ℂ =>
        (((n.factorial : ℂ) / D_fun t) ^ (a - 2 * r)) *
        (∏ u ∈ Finset.range r, Audit.A4011.rising (t - ((r * n : ℕ) : ℂ) + 1 + ((u * n : ℕ) : ℂ)) n / D_fun t) *
        (∏ u ∈ Finset.range r, Audit.A4011.rising (t + (n : ℂ) + 2 + ((u * n : ℕ) : ℂ)) n / D_fun t) := by
    ext t
    unfold Audit.A4011.rivoalNumerator
    rw [rising_mul_split _ n r, rising_mul_split _ n r, Finset.prod_pow,
      Finset.prod_div_distrib, Finset.prod_div_distrib, div_pow, Finset.prod_const,
      Finset.card_range]
    have ha_split : a = (a - 2 * r) + r + r := by have := ar.2; omega
    have hD_pow : D_fun t ^ a = D_fun t ^ (a - 2 * r) * D_fun t ^ r * D_fun t ^ r := by
      conv_lhs => rw [ha_split]
      rw [pow_add, pow_add]
    change _ / D_fun t ^ a = _
    rw [hD_pow]
    ring
  have hf1 : IsLcmScaled n t₀ (fun t : ℂ => (n.factorial : ℂ) / D_fun t) a := by
    have hP : (fun t : ℂ => (n.factorial : ℂ) / D_fun t) =
        fun t => (Polynomial.C (n.factorial : ℂ)).eval t / D_fun t := by ext t; simp
    rw [hP]
    refine isLcmScaled_simple_frac hj (Polynomial.C (n.factorial : ℂ))
      (if n = 0 then 1 else 0) (by simp) ?_ (fun l _ => ⟨1, by simp⟩)
    rcases n with _ | n'
    · simp
    · simp [Polynomial.coeff_C]
  have hf2 : ∀ u ∈ Finset.range r,
      IsLcmScaled n t₀ (fun t : ℂ =>
        Audit.A4011.rising (t - ((r * n : ℕ) : ℂ) + 1 + ((u * n : ℕ) : ℂ)) n / D_fun t) a := by
    intro u _
    set c_shift : ℂ := 1 - ((r * n : ℕ) : ℂ) + ((u * n : ℕ) : ℂ)
    have hP : (fun t : ℂ => Audit.A4011.rising (t - ((r * n : ℕ) : ℂ) + 1 + ((u * n : ℕ) : ℂ)) n / D_fun t) =
        fun t => (risingPoly c_shift n).eval t / D_fun t := by
      ext t; rw [risingPoly_eval]; congr 2; dsimp only [c_shift]; ring
    rw [hP]
    refine isLcmScaled_simple_frac hj (risingPoly c_shift n) 1
      (risingPoly_natDegree c_shift n).le
      (by have h := (risingPoly_monic c_shift n).coeff_natDegree; rw [risingPoly_natDegree] at h; simpa using h) ?_
    intro l _
    rw [risingPoly_eval]
    unfold Audit.A4011.rising
    set a_int : ℤ := (u * n : ℤ) - (r * n : ℤ) - (l : ℤ)
    obtain ⟨q, hq⟩ := int_prod_consecutive_dvd_factorial a_int n
    refine ⟨q, ?_⟩
    have hprod_c : (∏ v ∈ Finset.range n, (-((l : ℂ) + 1) + c_shift + (v : ℂ))) =
        ((∏ v ∈ Finset.range n, (a_int + (v : ℤ)) : ℤ) : ℂ) := by
      rw [Int.cast_prod]
      refine Finset.prod_congr rfl fun v _ => ?_
      dsimp only [c_shift, a_int]; push_cast; ring
    rw [hprod_c, hq, Int.cast_mul, Int.cast_natCast, mul_comm]
  have hf3 : ∀ u ∈ Finset.range r,
      IsLcmScaled n t₀ (fun t : ℂ =>
        Audit.A4011.rising (t + (n : ℂ) + 2 + ((u * n : ℕ) : ℂ)) n / D_fun t) a := by
    intro u _
    set c_shift : ℂ := (n : ℂ) + 2 + ((u * n : ℕ) : ℂ)
    have hP : (fun t : ℂ => Audit.A4011.rising (t + (n : ℂ) + 2 + ((u * n : ℕ) : ℂ)) n / D_fun t) =
        fun t => (risingPoly c_shift n).eval t / D_fun t := by
      ext t; rw [risingPoly_eval]; congr 2; dsimp only [c_shift]; ring
    rw [hP]
    refine isLcmScaled_simple_frac hj (risingPoly c_shift n) 1
      (risingPoly_natDegree c_shift n).le
      (by have h := (risingPoly_monic c_shift n).coeff_natDegree; rw [risingPoly_natDegree] at h; simpa using h) ?_
    intro l _
    rw [risingPoly_eval]
    unfold Audit.A4011.rising
    set a_int : ℤ := (n : ℤ) + 1 + (u * n : ℤ) - (l : ℤ)
    obtain ⟨q, hq⟩ := int_prod_consecutive_dvd_factorial a_int n
    refine ⟨q, ?_⟩
    have hprod_c : (∏ v ∈ Finset.range n, (-((l : ℂ) + 1) + c_shift + (v : ℂ))) =
        ((∏ v ∈ Finset.range n, (a_int + (v : ℤ)) : ℤ) : ℂ) := by
      rw [Int.cast_prod]
      refine Finset.prod_congr rfl fun v _ => ?_
      dsimp only [c_shift, a_int]; push_cast; ring
    rw [hprod_c, hq, Int.cast_mul, Int.cast_natCast, mul_comm]
  have hall : IsLcmScaled n t₀
      (fun t : ℂ => Audit.A4011.rivoalNumerator a r n t /
        ∏ l ∈ (Finset.range (n + 1)).erase j, (t + (l : ℂ) + 1) ^ a) a := by
    rw [hfactor]
    exact isLcmScaled_mul (isLcmScaled_mul (isLcmScaled_pow hf1 (a - 2 * r))
      (isLcmScaled_prod (Finset.range r) _ hf2))
      (isLcmScaled_prod (Finset.range r) _ hf3)
  have _ := hi
  exact hall.2 (a - i) (Nat.sub_le a i)

theorem prove_claim_13 : Audit.A4011.claim_13 := by
  intro a r n i ar hia
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · -- i = 0
    unfold Audit.A4011.rivoalP
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Nat.sub_zero]
    have hterm : ∀ l ∈ Finset.range a, ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range (j + 1),
        ∃ z : ℤ,
          (Audit.A4011.rivoalLCM n : ℂ) ^ a *
            (Audit.A4011.rivoalCoeff a r n (l + 1) (j + 1) *
              ((1 : ℂ) ^ (j + 1 - k) / ((k : ℂ) + 1) ^ (l + 1))) = (z : ℂ) := by
      intro l hl j hj k hk
      have hll : l + 1 ≤ a := Nat.succ_le_of_lt (Finset.mem_range.mp hl)
      have hjj : j + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have hkk : k + 1 ≤ n := by have := Finset.mem_range.mp hk; omega
      obtain ⟨zc, hzc⟩ := rivoalCoeff_lcm_int (n := n) ar (Nat.succ_pos l) hll hjj
      obtain ⟨qd, hqd⟩ := dvd_rivoalLCM (Nat.succ_pos k) hkk
      refine ⟨zc * (qd : ℤ) ^ (l + 1), ?_⟩
      have hpow : (Audit.A4011.rivoalLCM n : ℂ) ^ a =
          (Audit.A4011.rivoalLCM n : ℂ) ^ (a - (l + 1)) *
            (Audit.A4011.rivoalLCM n : ℂ) ^ (l + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hll]
      have hqd_c : (Audit.A4011.rivoalLCM n : ℂ) = ((k : ℂ) + 1) * (qd : ℂ) := by
        exact_mod_cast hqd
      have hk_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      rw [one_pow, hpow, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← hzc]
      calc (Audit.A4011.rivoalLCM n : ℂ) ^ (a - (l + 1)) * (Audit.A4011.rivoalLCM n : ℂ) ^ (l + 1) *
            (Audit.A4011.rivoalCoeff a r n (l + 1) (j + 1) * (1 / ((k : ℂ) + 1) ^ (l + 1)))
          = ((Audit.A4011.rivoalLCM n : ℂ) ^ (a - (l + 1)) *
              Audit.A4011.rivoalCoeff a r n (l + 1) (j + 1)) *
            (((Audit.A4011.rivoalLCM n : ℂ) / ((k : ℂ) + 1)) ^ (l + 1)) := by
            rw [div_pow]; ring
        _ = _ := by rw [hqd_c, mul_div_cancel_left₀ _ hk_ne]
    choose zt hzt using hterm
    refine ⟨-(∑ l ∈ Finset.range a, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (j + 1),
      if hl : l ∈ Finset.range a then
        if hj : j ∈ Finset.range n then
          if hk : k ∈ Finset.range (j + 1) then zt l hl j hj k hk else 0
        else 0
      else 0), ?_⟩
    rw [mul_neg, Int.cast_neg]
    congr 1
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [dif_pos hl, dif_pos hj, dif_pos hk]
    exact hzt l hl j hj k hk
  · -- i >= 1
    unfold Audit.A4011.rivoalP
    rw [ite_eq_right_iff.mpr (fun h => by omega)]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ∃ z : ℤ,
          (Audit.A4011.rivoalLCM n : ℂ) ^ (a - i) *
            (Audit.A4011.rivoalCoeff a r n i j * (1 : ℂ) ^ j) = (z : ℂ) := by
      intro j hj
      rw [one_pow, mul_one]
      exact rivoalCoeff_lcm_int ar hipos hia (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    choose zt hzt using hterm
    refine ⟨∑ j ∈ Finset.range (n + 1), if hj : j ∈ Finset.range (n + 1) then zt j hj else 0, ?_⟩
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [dif_pos hj]
    exact hzt j hj

/- ============================================================
   Part 4: Positivity of Limit and Dimension Bound (claim_14)
   ============================================================ -/

lemma factorial_pow_le_factorial_mul (k n : ℕ) :
    (n.factorial) ^ k ≤ (k * n).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show (k + 1) * n = k * n + n by ring]
    have hdvd : (k * n).factorial * n.factorial ∣ (k * n + n).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add (k * n) n
    have hle : (k * n).factorial * n.factorial ≤ (k * n + n).factorial :=
      Nat.le_of_dvd (Nat.factorial_pos _) hdvd
    exact le_trans (Nat.mul_le_mul_right n.factorial ih) hle

lemma finset_prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ f x := hf x (Finset.mem_insert_self x s)
    have hxs : f x ≤ g x := hfg x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hss : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hxs hss hs0 (le_trans hx0 hxs)

lemma rivoalSeries_real_and_lower {a r : ℕ} (ar : Audit.A4011.admissibleRivoal a r) :
    ∃ c_low : ℝ, 0 < c_low ∧
      ∀ n : ℕ,
        (Audit.A4011.rivoalSeries a r n 1).im = 0 ∧
        ((1 / 2 : ℝ) ^ (a + 1)) * c_low ^ n ≤ (Audit.A4011.rivoalSeries a r n 1).re := by
  set c_low : ℝ := ((1 / 4 : ℝ) ^ (r + 1)) ^ (a + 1)
  have hc_pos : 0 < c_low := by dsimp only [c_low]; positivity
  refine ⟨c_low, hc_pos, fun n => ?_⟩
  have hser := Audit.A4011.prove_claim_10 a r n 1 ar (by simp)
  rw [one_zpow, mul_one] at hser
  let F : (Fin (a + 1) → ℝ) → ℝ := fun x =>
    Audit.A4011.rivoalAmplitude a r x ^ n * Audit.A4011.rivoalDensity x
  have hInt_eq : (∫ x in Audit.A4011.rivoalCube a, Audit.A4011.rivoalIntegrand a r n 1 x) =
      ((∫ x in Audit.A4011.rivoalCube a, F x : ℝ) : ℂ) := by
    have hfun : (fun x => Audit.A4011.rivoalIntegrand a r n 1 x) = fun x => (F x : ℂ) := by
      ext x
      rw [Audit.A4011.rivoal_integrand_as_real a r n x]
      dsimp only [F]
      rw [mul_comm]
    rw [hfun, integral_complex_ofReal]
  have hfac_eq : (((2 * r + 1) * n + 1).factorial : ℂ) / ((n.factorial : ℂ) ^ (2 * r + 1)) =
      (((((2 * r + 1) * n + 1).factorial : ℝ) / ((n.factorial : ℝ) ^ (2 * r + 1)) : ℝ) : ℂ) := by
    push_cast; rfl
  have hser_real : Audit.A4011.rivoalSeries a r n 1 =
      (((((2 * r + 1) * n + 1).factorial : ℝ) / ((n.factorial : ℝ) ^ (2 * r + 1)) *
        ∫ x in Audit.A4011.rivoalCube a, F x : ℝ) : ℂ) := by
    rw [hser, hInt_eq, hfac_eq, ← Complex.ofReal_mul]
  constructor
  · rw [hser_real, Complex.ofReal_im]
  · rw [hser_real, Complex.ofReal_re]
    have hfac_ge1 : (1 : ℝ) ≤ (((2 * r + 1) * n + 1).factorial : ℝ) / ((n.factorial : ℝ) ^ (2 * r + 1)) := by
      rw [one_le_div (pow_pos (by exact_mod_cast Nat.factorial_pos n) _)]
      have h1 : (n.factorial) ^ (2 * r + 1) ≤ ((2 * r + 1) * n).factorial :=
        factorial_pow_le_factorial_mul (2 * r + 1) n
      have h2 : ((2 * r + 1) * n).factorial ≤ ((2 * r + 1) * n + 1).factorial :=
        Nat.factorial_le (Nat.le_succ _)
      exact_mod_cast le_trans h1 h2
    -- Prove F is integrable on rivoalCube a and bounded below by c_low^n on Q = [1/4, 3/4]^(a+1)
    let μ : MeasureTheory.Measure (Fin (a + 1) → ℝ) :=
      MeasureTheory.volume.restrict (Audit.A4011.rivoalCube a)
    have hrestrict : ∀ᵐ x ∂μ, x ∈ Audit.A4011.rivoalCube a ∧ Audit.A4011.rivoalRealProduct x < 1 := by
      filter_upwards [MeasureTheory.ae_restrict_mem (Audit.A4011.rivoal_cube_measurable a),
        Audit.A4011.rivoal_coord_lt_one a] with x hx hg
      refine ⟨hx, ?_⟩
      have heq : Audit.A4011.coordProduct x = (Audit.A4011.rivoalRealProduct x : ℂ) := by
        unfold Audit.A4011.coordProduct Audit.A4011.rivoalRealProduct; push_cast; rfl
      have hp : 0 ≤ Audit.A4011.rivoalRealProduct x :=
        Finset.prod_nonneg fun i _ => (hx i (Set.mem_univ i)).1
      rwa [heq, Complex.norm_real, Real.norm_of_nonneg hp] at hg
    set B_amp : ℝ := ((r * a + r : ℕ) : ℝ) ^ (r * a + r) * ((a - 2 * r : ℕ) : ℝ) ^ (a - 2 * r) /
      ((r * a + a - r : ℕ) : ℝ) ^ (r * a + a - r)
    have hF_meas : Measurable F := by
      unfold F Audit.A4011.rivoalAmplitude Audit.A4011.rivoalDensity Audit.A4011.rivoalRealProduct
      fun_prop
    have hF_int : MeasureTheory.IntegrableOn F (Audit.A4011.rivoalCube a) MeasureTheory.volume := by
      rw [MeasureTheory.IntegrableOn]
      have hdens_fin : ∫⁻ x, ENNReal.ofReal (Audit.A4011.rivoalDensity x) ∂μ < ⊤ :=
        Audit.A4011.rivoal_density_finite ar
      have hF_le : ∀ᵐ x ∂μ, ENNReal.ofReal ‖F x‖ ≤
          ENNReal.ofReal (B_amp ^ n) * ENNReal.ofReal (Audit.A4011.rivoalDensity x) := by
        filter_upwards [hrestrict] with x hx
        have hb := Audit.A4011.rivoal_amplitude_bound ar x hx.1 hx.2
        have hd0 : 0 ≤ Audit.A4011.rivoalDensity x := inv_nonneg.mpr (sq_nonneg _)
        have hF0 : 0 ≤ F x := mul_nonneg (pow_nonneg hb.1 n) hd0
        rw [Real.norm_of_nonneg hF0, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2 n) hd0)
      refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
      unfold MeasureTheory.HasFiniteIntegral
      calc ∫⁻ x, ‖F x‖ₑ ∂μ
          = ∫⁻ x, ENNReal.ofReal ‖F x‖ ∂μ := by
            refine MeasureTheory.lintegral_congr fun x => (ENNReal.ofReal_eq_coe_nnreal _).symm
        _ ≤ ∫⁻ x, ENNReal.ofReal (B_amp ^ n) * ENNReal.ofReal (Audit.A4011.rivoalDensity x) ∂μ :=
            MeasureTheory.lintegral_mono_ae hF_le
        _ = ENNReal.ofReal (B_amp ^ n) * ∫⁻ x, ENNReal.ofReal (Audit.A4011.rivoalDensity x) ∂μ :=
            MeasureTheory.lintegral_const_mul _ (by unfold Audit.A4011.rivoalDensity Audit.A4011.rivoalRealProduct; fun_prop)
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdens_fin
    let Q : Set (Fin (a + 1) → ℝ) := Set.pi Set.univ fun _ => Set.Icc (1 / 4 : ℝ) (3 / 4)
    have hQ_sub : Q ⊆ Audit.A4011.rivoalCube a := by
      intro x hx i hi
      have hxi := hx i hi
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    have hQ_meas : MeasurableSet Q :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hQ_vol : MeasureTheory.volume Q = ENNReal.ofReal ((1 / 2 : ℝ) ^ (a + 1)) := by
      change MeasureTheory.Measure.pi (fun _ : Fin (a + 1) => (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (Set.univ.pi fun _ => Set.Icc (1 / 4 : ℝ) (3 / 4)) = _
      rw [MeasureTheory.Measure.pi_pi]
      simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num, ENNReal.ofReal_pow (by norm_num)]
    have hQ_real : MeasureTheory.volume.real Q = (1 / 2 : ℝ) ^ (a + 1) := by
      rw [MeasureTheory.measureReal_def, hQ_vol, ENNReal.toReal_ofReal (by positivity)]
    have hF_nn : ∀ᵐ x ∂μ, 0 ≤ F x := by
      filter_upwards [hrestrict] with x hx
      have hb := Audit.A4011.rivoal_amplitude_bound ar x hx.1 hx.2
      exact mul_nonneg (pow_nonneg hb.1 n) (inv_nonneg.mpr (sq_nonneg _))
    have hF_on_Q : ∀ x ∈ Q, c_low ^ n ≤ F x := by
      intro x hx
      have hprod_le : Audit.A4011.rivoalRealProduct x ≤ (3 / 4 : ℝ) ^ (a + 1) := by
        unfold Audit.A4011.rivoalRealProduct
        calc ∏ i : Fin (a + 1), x i
            ≤ ∏ _i : Fin (a + 1), (3 / 4 : ℝ) :=
              finset_prod_le_prod_real Finset.univ x (fun _ => (3 / 4 : ℝ))
                (fun i _ => by linarith [(hx i (Set.mem_univ i)).1])
                (fun i _ => (hx i (Set.mem_univ i)).2)
          _ = (3 / 4 : ℝ) ^ (a + 1) := by
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hprod_nn : 0 ≤ Audit.A4011.rivoalRealProduct x :=
        Finset.prod_nonneg fun i _ => by linarith [(hx i (Set.mem_univ i)).1]
      have hprod_lt1 : Audit.A4011.rivoalRealProduct x < 1 := by
        have h1 : (3 / 4 : ℝ) ^ (a + 1) ≤ (3 / 4 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos a)
        linarith
      have h1sub_pos : 0 < 1 - Audit.A4011.rivoalRealProduct x := by linarith
      have h1sub_le1 : 1 - Audit.A4011.rivoalRealProduct x ≤ 1 := by linarith
      have hdens_ge1 : 1 ≤ Audit.A4011.rivoalDensity x := by
        unfold Audit.A4011.rivoalDensity
        rw [one_le_inv₀ (pow_pos h1sub_pos 2)]
        exact pow_le_one₀ h1sub_pos.le h1sub_le1
      have hamp_ge : c_low ≤ Audit.A4011.rivoalAmplitude a r x := by
        unfold Audit.A4011.rivoalAmplitude
        have hnum_eq : Audit.A4011.rivoalRealProduct x ^ r * ∏ i : Fin (a + 1), (1 - x i) =
            ∏ i : Fin (a + 1), x i ^ r * (1 - x i) := by
          unfold Audit.A4011.rivoalRealProduct
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        have hnum_ge : c_low ≤ ∏ i : Fin (a + 1), x i ^ r * (1 - x i) := by
          dsimp only [c_low]
          calc ((1 / 4 : ℝ) ^ (r + 1)) ^ (a + 1)
              = ∏ _i : Fin (a + 1), ((1 / 4 : ℝ) ^ r * (1 / 4 : ℝ)) := by
                simp [pow_succ]
            _ ≤ ∏ i : Fin (a + 1), (x i ^ r * (1 - x i)) := by
                refine finset_prod_le_prod_real Finset.univ
                  (fun _ => (1 / 4 : ℝ) ^ r * (1 / 4 : ℝ))
                  (fun i => x i ^ r * (1 - x i)) (fun _ _ => by positivity) fun i _ => ?_
                have hxi := hx i (Set.mem_univ i)
                exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hxi.1 r) (by linarith [hxi.2])
                  (by norm_num) (pow_nonneg (by linarith [hxi.1]) r)
        have hden_le1 : (1 - Audit.A4011.rivoalRealProduct x) ^ (2 * r + 1) ≤ 1 :=
          pow_le_one₀ h1sub_pos.le h1sub_le1
        have hden_pos : 0 < (1 - Audit.A4011.rivoalRealProduct x) ^ (2 * r + 1) :=
          pow_pos h1sub_pos _
        rw [hnum_eq]
        exact le_trans hnum_ge (le_div_self (le_trans hc_pos.le hnum_ge) hden_pos hden_le1)
      have h1 : c_low ^ n ≤ Audit.A4011.rivoalAmplitude a r x ^ n :=
        pow_le_pow_left₀ hc_pos.le hamp_ge n
      exact le_trans h1 (le_mul_of_one_le_right (pow_nonneg (le_trans hc_pos.le hamp_ge) n) hdens_ge1)
    have hint_ge : ((1 / 2 : ℝ) ^ (a + 1)) * c_low ^ n ≤ ∫ x in Audit.A4011.rivoalCube a, F x := by
      have hconst_int : MeasureTheory.IntegrableOn (fun _ : Fin (a + 1) → ℝ => c_low ^ n) Q MeasureTheory.volume := by
        refine ⟨MeasureTheory.aestronglyMeasurable_const, ?_⟩
        unfold MeasureTheory.HasFiniteIntegral
        rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ, hQ_vol]
        exact ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
      have h1 : ∫ x in Q, (c_low ^ n : ℝ) ≤ ∫ x in Q, F x :=
        MeasureTheory.setIntegral_mono_on hconst_int (hF_int.mono_set hQ_sub) hQ_meas hF_on_Q
      have h2 : ∫ x in Q, F x ≤ ∫ x in Audit.A4011.rivoalCube a, F x :=
        MeasureTheory.setIntegral_mono_set hF_int hF_nn (Filter.Eventually.of_forall hQ_sub)
      have h3 : ∫ _x in Q, (c_low ^ n : ℝ) = ((1 / 2 : ℝ) ^ (a + 1)) * c_low ^ n := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, hQ_real]
      linarith
    exact le_trans hint_ge (le_mul_of_one_le_left (le_trans (by positivity) hint_ge) hfac_ge1)

lemma rivoalZetaAt_cast_eq_zetaPositive (m : ℕ) :
    ((Audit.A4011.rivoalZetaAt m : ℝ) : ℂ) = Audit.A4011.zetaPositive m := by
  unfold Audit.A4011.rivoalZetaAt Audit.A4011.zetaPositive
  rw [Complex.ofReal_tsum]
  congr 1; ext k; push_cast; rfl

lemma log_rivoalLCM_sublinear :
    ∃ err : ℕ → ℝ, Audit.A4011.sublinearError err ∧
      ∀ n : ℕ, Real.log (Audit.A4011.rivoalLCM n : ℝ) = (n : ℝ) + err n := by
  obtain ⟨e, he, hval⟩ := Audit.A4011.prove_claim_17
  refine ⟨e, he, fun n => ?_⟩
  rw [rivoalLCM_eq_lcmUpto, hval n, Real.log_exp]

lemma rivoalBoundG_pos {a r : ℕ} (ha3 : 3 ≤ a) (hr1 : 1 ≤ r) (h2r : 2 * r < a) :
    0 < Audit.A4011.rivoalBoundG a r := by
  unfold Audit.A4011.rivoalBoundG
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hsub_nn : (0 : ℝ) ≤ (a : ℝ) - 2 * (r : ℝ) := by
    have : (2 * r : ℝ) ≤ (a : ℝ) := by exact_mod_cast h2r.le
    linarith
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h2r1_ge1 : (1 : ℝ) ≤ 2 * (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hlog2r1_nn : 0 ≤ Real.log (2 * (r : ℝ) + 1) := Real.log_nonneg h2r1_ge1
  have h1 : 0 ≤ ((a : ℝ) - 2 * (r : ℝ)) * Real.log 2 := mul_nonneg hsub_nn hlog2_nn
  have h2 : 0 ≤ (2 * (r : ℝ) + 1) * Real.log (2 * (r : ℝ) + 1) :=
    mul_nonneg (by positivity) hlog2r1_nn
  linarith

lemma rivoalDelta_pos (a : ℕ) : 1 ≤ Audit.A4011.rivoalDelta a := by
  unfold Audit.A4011.rivoalDelta
  let V := Submodule.span ℚ
    (insert (1 : ℝ) (Audit.A4011.rivoalZetaAt '' {j : ℕ | 3 ≤ j ∧ j ≤ a ∧ Odd j}))
  have hfin : Module.Finite ℚ V := by
    have hset : ({j : ℕ | 3 ≤ j ∧ j ≤ a ∧ Odd j} : Set ℕ).Finite :=
      (Set.finite_Icc 3 a).subset fun j hj => ⟨hj.1, hj.2.1⟩
    exact Module.Finite.span_of_finite ℚ ((hset.image Audit.A4011.rivoalZetaAt).insert 1)
  have hV_ne : V ≠ ⊥ := by
    intro hbot
    have h1 : (1 : ℝ) ∈ V := Submodule.subset_span (Set.mem_insert 1 _)
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  by_contra hlt
  change ¬ 1 ≤ Module.finrank ℚ V at hlt
  have h0 : Module.finrank ℚ V = 0 := by omega
  exact hV_ne (Submodule.finrank_eq_zero.mp h0)

theorem prove_claim_14 : Audit.A4011.claim_14 := by
  intro a r ha_odd ha3 hr1 h2r
  have ar : Audit.A4011.admissibleRivoal a r := ⟨hr1, h2r⟩
  have hG_pos : 0 < Audit.A4011.rivoalBoundG a r := rivoalBoundG_pos ha3 hr1 h2r
  obtain ⟨limit, hlim_tend, hlim_le⟩ := Audit.A4011.prove_claim_11 a r ar
  obtain ⟨c_low, hc_pos, hser_low⟩ := rivoalSeries_real_and_lower ar
  have hlim_pos : 0 < limit := by
    have hlow_tend : Filter.Tendsto
        (fun n : ℕ => (((1 / 2 : ℝ) ^ (a + 1)) * c_low ^ n) ^ (1 / (n : ℝ)))
        Filter.atTop (nhds c_low) := by
      have hc1 : Filter.Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ (a + 1)) ^ (1 / (n : ℝ)))
          Filter.atTop (nhds 1) := by
        simpa only [one_div] using
          Audit.A4011.rivoal_nthRoot_const_limit ((1 / 2 : ℝ) ^ (a + 1)) (by positivity)
      have hmul := hc1.mul_const c_low
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      rw [Real.mul_rpow (by positivity) (pow_nonneg hc_pos.le n), one_div, one_div,
        Real.pow_rpow_inv_natCast hc_pos.le hn.ne']
    have hge : ∀ᶠ n : ℕ in Filter.atTop,
        (((1 / 2 : ℝ) ^ (a + 1)) * c_low ^ n) ^ (1 / (n : ℝ)) ≤
          ‖Audit.A4011.rivoalSeries a r n 1‖ ^ (1 / (n : ℝ)) := by
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      have ⟨him, hre⟩ := hser_low n
      have hnorm : ‖Audit.A4011.rivoalSeries a r n 1‖ = (Audit.A4011.rivoalSeries a r n 1).re := by
        have hreal : Audit.A4011.rivoalSeries a r n 1 =
            ((Audit.A4011.rivoalSeries a r n 1).re : ℂ) := Complex.ext rfl (by simp [him])
        conv_lhs => rw [hreal]
        rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by positivity) hre)]
      rw [hnorm]
      exact Real.rpow_le_rpow (by positivity) hre (by positivity)
    exact lt_of_lt_of_le hc_pos (le_of_tendsto_of_tendsto' hlow_tend hlim_tend fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have ⟨him, hre⟩ := hser_low n
        have hnorm : ‖Audit.A4011.rivoalSeries a r n 1‖ = (Audit.A4011.rivoalSeries a r n 1).re := by
          have hreal : Audit.A4011.rivoalSeries a r n 1 =
              ((Audit.A4011.rivoalSeries a r n 1).re : ℂ) := Complex.ext rfl (by simp [him])
          conv_lhs => rw [hreal]
          rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by positivity) hre)]
        rw [hnorm]
        exact Real.rpow_le_rpow (by positivity) hre (by positivity))
  set α₀ : ℝ := Real.exp (a : ℝ) * limit
  set β₀ : ℝ := Real.exp (a : ℝ) * (2 : ℝ) ^ (a - 2 * r) * (2 * (r : ℝ) + 1) ^ (2 * r + 1)
  have hα₀_pos : 0 < α₀ := mul_pos (Real.exp_pos _) hlim_pos
  have hβ₀_pos : 0 < β₀ := by dsimp only [β₀]; positivity
  have hlog_β₀ : Real.log β₀ = Audit.A4011.rivoalBoundG a r := by
    dsimp only [β₀]
    unfold Audit.A4011.rivoalBoundG
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_pow, Real.log_pow, Nat.cast_sub h2r.le]
    push_cast; ring
  have hβ₀_gt1 : 1 < β₀ := by
    rw [← Real.log_pos_iff hβ₀_pos.le, hlog_β₀]; exact hG_pos
  have hlog_diff : Audit.A4011.rivoalBoundF a r ≤ Real.log β₀ - Real.log α₀ := by
    have hlim_log : Real.log limit ≤
        (2 * (r : ℝ) + 1) * Real.log (2 * (r : ℝ) + 1) +
        ((r : ℝ) * (a : ℝ) + (r : ℝ)) * Real.log ((r : ℝ) * (a : ℝ) + (r : ℝ)) +
        ((a - 2 * r : ℕ) : ℝ) * Real.log ((a - 2 * r : ℕ) : ℝ) -
        ((r * a + a - r : ℕ) : ℝ) * Real.log ((r * a + a - r : ℕ) : ℝ) := by
      have h1 : 0 < r * a + r := by nlinarith
      have h2 : 0 < a - 2 * r := by omega
      have h3 : 0 < r * a + a - r := by
        have : r ≤ r * a := Nat.le_mul_of_pos_right r (by omega)
        omega
      have hr1' : (0 : ℝ) < ((r * a + r : ℕ) : ℝ) := by exact_mod_cast h1
      have hr2' : (0 : ℝ) < ((a - 2 * r : ℕ) : ℝ) := by exact_mod_cast h2
      have hr3' : (0 : ℝ) < ((r * a + a - r : ℕ) : ℝ) := by exact_mod_cast h3
      have hle := Real.log_le_log hlim_pos hlim_le
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hle
      push_cast at hle
      linarith
    have hlog_α₀ : Real.log α₀ = (a : ℝ) + Real.log limit := by
      dsimp only [α₀]
      rw [Real.log_mul (Real.exp_pos _).ne' hlim_pos.ne', Real.log_exp]
    rw [hlog_β₀, hlog_α₀]
    unfold Audit.A4011.rivoalBoundF Audit.A4011.rivoalBoundG
    have hcast2 : ((a - 2 * r : ℕ) : ℝ) = (a : ℝ) - 2 * (r : ℝ) := by
      rw [Nat.cast_sub h2r.le]; push_cast; ring
    have hcast3 : ((r * a + a - r : ℕ) : ℝ) = (r : ℝ) * (a : ℝ) + (a : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub (by nlinarith : r ≤ r * a + a)]; push_cast; ring
    rw [hcast2, hcast3] at hlim_log
    linarith
  by_cases hα_ge1 : 1 ≤ α₀
  · -- Trivial case: α₀ >= 1 => log α₀ >= 0 => F <= G => F / G <= 1 <= rivoalDelta a
    have hlog_nn : 0 ≤ Real.log α₀ := Real.log_nonneg hα_ge1
    have hF_le_G : Audit.A4011.rivoalBoundF a r ≤ Audit.A4011.rivoalBoundG a r := by
      linarith [hlog_diff, hlog_β₀]
    have hdiv_le1 : Audit.A4011.rivoalBoundF a r / Audit.A4011.rivoalBoundG a r ≤ 1 :=
      (div_le_one hG_pos).mpr hF_le_G
    have hdelta_ge1 : (1 : ℝ) ≤ (Audit.A4011.rivoalDelta a : ℝ) := by
      exact_mod_cast rivoalDelta_pos a
    linarith
  · -- Main case: 0 < α₀ < 1 -> apply Nesterenko's criterion (prove_claim_8) along even n = 2*m!
    push Not at hα_ge1
    set N : ℕ := (a - 1) / 2 + 1
    have hN2 : 2 ≤ N := by dsimp only [N]; omega
    let θ : Fin N → ℝ := fun k =>
      if k.val = 0 then 1 else Audit.A4011.rivoalZetaAt (2 * k.val + 1)
    -- Extract integer coefficients from prove_claim_13 at n = 2*m
    have hcoeff_int : ∀ (k : Fin N) (m : ℕ),
        ∃ z : ℤ,
          (Audit.A4011.rivoalLCM (2 * m) : ℂ) ^ a *
            Audit.A4011.rivoalP a r (2 * m) (if k.val = 0 then 0 else 2 * k.val + 1) 1 = (z : ℂ) := by
      intro k m
      by_cases hk0 : k.val = 0
      · rw [ite_eq_left_iff.mpr (fun h => absurd hk0 h)]
        simpa using prove_claim_13 a r (2 * m) 0 ar (Nat.zero_le a)
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hk0)]
        have hk_le : 2 * k.val + 1 ≤ a := by
          have := k.isLt; dsimp only [N] at this; omega
        obtain ⟨b, hb⟩ := prove_claim_13 a r (2 * m) (2 * k.val + 1) ar hk_le
        refine ⟨(Audit.A4011.rivoalLCM (2 * m) : ℤ) ^ (2 * k.val + 1) * b, ?_⟩
        have hpow : (Audit.A4011.rivoalLCM (2 * m) : ℂ) ^ a =
            (Audit.A4011.rivoalLCM (2 * m) : ℂ) ^ (2 * k.val + 1) *
              (Audit.A4011.rivoalLCM (2 * m) : ℂ) ^ (a - (2 * k.val + 1)) := by
          rw [← pow_add, Nat.add_sub_of_le hk_le]
        rw [hpow, mul_assoc, hb]
        push_cast; rfl
    choose p hp using hcoeff_int
    have hlin_eq : ∀ m : ℕ,
        ∑ k : Fin N, (p k m : ℝ) * θ k =
          (Audit.A4011.rivoalLCM (2 * m) : ℝ) ^ a * (Audit.A4011.rivoalSeries a r (2 * m) 1).re := by
      intro m
      have h9 := prove_claim_9 a r (2 * m) ar (even_two_mul m) ha_odd ha3
      have hmul := congrArg (fun z : ℂ => (Audit.A4011.rivoalLCM (2 * m) : ℂ) ^ a * z) h9
      rw [mul_add, Finset.mul_sum] at hmul
      have hsum_c : (∑ k : Fin N, ((p k m : ℝ) * θ k : ℂ)) =
          (Audit.A4011.rivoalLCM (2 * m) : ℂ) ^ a * Audit.A4011.rivoalSeries a r (2 * m) 1 := by
        rw [Fin.sum_univ_succ]
        have h0 : ((p 0 m : ℝ) * θ 0 : ℂ) =
            (Audit.A4011.rivoalLCM (2 * m) : ℂ) ^ a * Audit.A4011.rivoalP a r (2 * m) 0 1 := by
          have hp0 := hp 0 m
          simp only [Fin.val_zero, ↓reduceIte] at hp0
          simp only [θ, Fin.val_zero, ↓reduceIte, Complex.ofReal_one, mul_one, Complex.ofReal_intCast]
          exact hp0.symm
        have hrest : ∑ i : Fin ((a - 1) / 2), ((p i.succ m : ℝ) * θ i.succ : ℂ) =
            ∑ i ∈ Finset.range ((a - 1) / 2),
              (Audit.A4011.rivoalLCM (2 * m) : ℂ) ^ a *
                (Audit.A4011.rivoalP a r (2 * m) (2 * (i + 1) + 1) 1 *
                  Audit.A4011.zetaPositive (2 * (i + 1) + 1)) := by
          let g_fun : ℕ → ℂ := fun i =>
            if h : i < (a - 1) / 2 then
              ((p ⟨i + 1, by dsimp only [N]; omega⟩ m : ℝ) *
                θ ⟨i + 1, by dsimp only [N]; omega⟩ : ℂ)
            else 0
          have hfin : ∑ i : Fin ((a - 1) / 2), ((p i.succ m : ℝ) * θ i.succ : ℂ) =
              ∑ i : Fin ((a - 1) / 2), g_fun i.val := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [g_fun]
            rw [dif_pos i.isLt]
            rfl
          rw [hfin, Fin.sum_univ_eq_sum_range g_fun]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hilt := Finset.mem_range.mp hi
          dsimp only [g_fun]
          rw [dif_pos hilt]
          have hpi := hp ⟨i + 1, by dsimp only [N]; omega⟩ m
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hpi
          dsimp only [θ]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          rw [Complex.ofReal_intCast, ← mul_assoc, ← hpi, rivoalZetaAt_cast_eq_zetaPositive]
        rw [h0, hrest, ← hmul]
      have hre := congrArg Complex.re hsum_c
      have hlhs_re : (∑ k : Fin N, ((p k m : ℝ) * θ k : ℂ)).re = ∑ k : Fin N, (p k m : ℝ) * θ k := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      have hrhs_re : ((Audit.A4011.rivoalLCM (2 * m) : ℂ) ^ a *
          Audit.A4011.rivoalSeries a r (2 * m) 1).re =
          (Audit.A4011.rivoalLCM (2 * m) : ℝ) ^ a * (Audit.A4011.rivoalSeries a r (2 * m) 1).re := by
        have hcast : (Audit.A4011.rivoalLCM (2 * m) : ℂ) ^ a =
            (((Audit.A4011.rivoalLCM (2 * m) : ℝ) ^ a : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.re_ofReal_mul]
      rw [← hlhs_re, ← hrhs_re, hre]
    obtain ⟨err_lcm, herr_lcm, hlog_lcm⟩ := log_rivoalLCM_sublinear
    -- Form asymptotic for prove_claim_8 with α = α₀^2, β = β₀^2
    have hform_8 : ∃ error : ℕ → ℝ, Audit.A4011.sublinearError error ∧
        ∀ᶠ m : ℕ in Filter.atTop,
          (∑ k : Fin N, (p k m : ℝ) * θ k) ≠ 0 ∧
          Real.log |∑ k : Fin N, (p k m : ℝ) * θ k| = (m : ℝ) * Real.log (α₀ ^ 2) + error m := by
      let error : ℕ → ℝ := fun m =>
        (a : ℝ) * err_lcm (2 * m) +
        (Real.log ‖Audit.A4011.rivoalSeries a r (2 * m) 1‖ - (2 * m : ℝ) * Real.log limit)
      refine ⟨error, ?_, ?_⟩
      · -- sublinearError error
        have h1 : Filter.Tendsto (fun m : ℕ => (a : ℝ) * err_lcm (2 * m) / (m : ℝ))
            Filter.atTop (nhds 0) := by
          have h2m : Filter.Tendsto (fun m : ℕ => err_lcm (2 * m) / ((2 * m : ℕ) : ℝ))
              Filter.atTop (nhds 0) :=
            herr_lcm.comp (Filter.tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (by decide))
              Filter.tendsto_id)
          have hmul := h2m.const_mul (2 * (a : ℝ))
          rw [mul_zero] at hmul
          refine hmul.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop 0] with m hm
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
          push_cast; field_simp [hm_ne]
        have h2 : Filter.Tendsto
            (fun m : ℕ => (Real.log ‖Audit.A4011.rivoalSeries a r (2 * m) 1‖ - (2 * m : ℝ) * Real.log limit) / (m : ℝ))
            Filter.atTop (nhds 0) := by
          have hlog_lim : Filter.Tendsto
              (fun n : ℕ => Real.log (‖Audit.A4011.rivoalSeries a r n 1‖ ^ (1 / (n : ℝ))))
              Filter.atTop (nhds (Real.log limit)) :=
            (Real.continuousAt_log hlim_pos.ne').tendsto.comp hlim_tend
          have hsub : Filter.Tendsto
              (fun n : ℕ => Real.log (‖Audit.A4011.rivoalSeries a r n 1‖ ^ (1 / (n : ℝ))) - Real.log limit)
              Filter.atTop (nhds 0) := by
            simpa only [sub_self] using hlog_lim.sub (tendsto_const_nhds (x := Real.log limit))
          have h2m_tend : Filter.Tendsto (fun m : ℕ => 2 * m) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_mono (fun m : ℕ => Nat.le_mul_of_pos_left m (show 0 < 2 by decide))
              Filter.tendsto_id
          have h2m := (hsub.comp h2m_tend).const_mul 2
          rw [mul_zero] at h2m
          refine h2m.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop 0] with m hm
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
          have hser_pos : 0 < ‖Audit.A4011.rivoalSeries a r (2 * m) 1‖ := by
            have ⟨him, hre⟩ := hser_low (2 * m)
            have hreal : Audit.A4011.rivoalSeries a r (2 * m) 1 =
                ((Audit.A4011.rivoalSeries a r (2 * m) 1).re : ℂ) := Complex.ext rfl (by simp [him])
            rw [hreal, Complex.norm_real, Real.norm_of_nonneg (le_trans (by positivity) hre)]
            exact lt_of_lt_of_le (by positivity) hre
          dsimp only [Function.comp_apply]
          rw [Real.log_rpow hser_pos]
          push_cast; field_simp [hm_ne]
        have hsum := h1.add h2
        rw [add_zero] at hsum
        exact hsum.congr fun m => by dsimp only [error]; rw [add_div]
      · filter_upwards [Filter.eventually_gt_atTop 0] with m _
        have ⟨him, hre⟩ := hser_low (2 * m)
        have hre_pos : 0 < (Audit.A4011.rivoalSeries a r (2 * m) 1).re :=
          lt_of_lt_of_le (by positivity) hre
        have hlcm_pos : (0 : ℝ) < (Audit.A4011.rivoalLCM (2 * m) : ℝ) := by
          exact_mod_cast rivoalLCM_pos (2 * m)
        have hval_pos : 0 < (Audit.A4011.rivoalLCM (2 * m) : ℝ) ^ a *
            (Audit.A4011.rivoalSeries a r (2 * m) 1).re :=
          mul_pos (pow_pos hlcm_pos a) hre_pos
        rw [hlin_eq m]
        refine ⟨hval_pos.ne', ?_⟩
        have hnorm : ‖Audit.A4011.rivoalSeries a r (2 * m) 1‖ =
            (Audit.A4011.rivoalSeries a r (2 * m) 1).re := by
          have hreal : Audit.A4011.rivoalSeries a r (2 * m) 1 =
              ((Audit.A4011.rivoalSeries a r (2 * m) 1).re : ℂ) := Complex.ext rfl (by simp [him])
          conv_lhs => rw [hreal]
          rw [Complex.norm_real, Real.norm_of_nonneg hre_pos.le]
        rw [abs_of_pos hval_pos, Real.log_mul (pow_pos hlcm_pos a).ne' hre_pos.ne',
          Real.log_pow, hlog_lcm (2 * m), ← hnorm, Real.log_pow]
        dsimp only [α₀, error]
        rw [Real.log_mul (Real.exp_pos _).ne' hlim_pos.ne', Real.log_exp]
        push_cast; ring
    -- Coefficient asymptotic for prove_claim_8 with β = β₀^2
    have hcoeff_8 : ∀ k : Fin N, ∃ error : ℕ → ℝ, Audit.A4011.sublinearError error ∧
        ∀ᶠ m : ℕ in Filter.atTop,
          p k m = 0 ∨ Real.log |(p k m : ℝ)| ≤ (m : ℝ) * Real.log (β₀ ^ 2) + error m := by
      intro k
      set idx : ℕ := if k.val = 0 then 0 else 2 * k.val + 1
      have hidx_le : idx ≤ a := by
        dsimp only [idx]
        by_cases hk0 : k.val = 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hk0 h)]; exact Nat.zero_le a
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hk0)]
          have := k.isLt; dsimp only [N] at this; omega
      set B_poly : ℝ := (2 : ℝ) ^ (a - 2 * r) * (2 * (r : ℝ) + 1) ^ (2 * r + 1)
      have hB_pos : 0 < B_poly := by dsimp only [B_poly]; positivity
      let err_p : ℕ → ℝ := fun m =>
        max 0 (Real.log ‖Audit.A4011.rivoalP a r (2 * m) idx 1‖ - (2 * m : ℝ) * Real.log B_poly)
      let error : ℕ → ℝ := fun m => (a : ℝ) * err_lcm (2 * m) + err_p m
      refine ⟨error, ?_, ?_⟩
      · have h1 : Filter.Tendsto (fun m : ℕ => (a : ℝ) * err_lcm (2 * m) / (m : ℝ))
            Filter.atTop (nhds 0) := by
          have h2m : Filter.Tendsto (fun m : ℕ => err_lcm (2 * m) / ((2 * m : ℕ) : ℝ))
              Filter.atTop (nhds 0) :=
            herr_lcm.comp (Filter.tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (by decide))
              Filter.tendsto_id)
          have hmul := h2m.const_mul (2 * (a : ℝ))
          rw [mul_zero] at hmul
          refine hmul.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop 0] with m hm
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
          push_cast; field_simp [hm_ne]
        have h2 : Filter.Tendsto (fun m : ℕ => err_p m / (m : ℝ)) Filter.atTop (nhds 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          set η : ℝ := B_poly * (Real.exp (ε / 4) - 1)
          have hη_pos : 0 < η := mul_pos hB_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
          have h12 := Audit.A4011.prove_claim_12 a r idx ar hidx_le η hη_pos
          obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp h12
          refine ⟨max M₀ 1, fun m hm => ?_⟩
          have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
          have h2m_ge : M₀ ≤ 2 * m := le_trans (le_max_left _ _) (le_trans hm (by omega))
          have hbd := hM₀ (2 * m) h2m_ge
          have hBη : B_poly + η = B_poly * Real.exp (ε / 4) := by dsimp only [η]; ring
          rw [show (2 : ℝ) ^ (a - 2 * r) * (2 * (r : ℝ) + 1) ^ (2 * r + 1) = B_poly from rfl,
            hBη] at hbd
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hnn : 0 ≤ err_p m / (m : ℝ) := div_nonneg (le_max_left _ _) hm_pos.le
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, div_lt_iff₀ hm_pos]
          refine max_lt (mul_pos hε hm_pos) ?_
          by_cases hP0 : ‖Audit.A4011.rivoalP a r (2 * m) idx 1‖ = 0
          · rw [hP0, Real.log_zero]
            have hlogB_nn : 0 ≤ Real.log B_poly := by
              apply Real.log_nonneg
              dsimp only [B_poly]
              have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (a - 2 * r) := one_le_pow₀ (by norm_num)
              have h2' : (1 : ℝ) ≤ (2 * (r : ℝ) + 1) ^ (2 * r + 1) :=
                one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
              nlinarith
            have : (0 : ℝ) ≤ (2 * m : ℝ) * Real.log B_poly := mul_nonneg (by positivity) hlogB_nn
            linarith [mul_pos hε hm_pos]
          · have hP_pos : 0 < ‖Audit.A4011.rivoalP a r (2 * m) idx 1‖ :=
              lt_of_le_of_ne (norm_nonneg _) (Ne.symm hP0)
            have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos hP_pos _) hbd
            rw [Real.log_rpow hP_pos, Real.log_mul hB_pos.ne' (Real.exp_pos _).ne',
              Real.log_exp] at hlog_le
            have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
            have hmul2 := mul_le_mul_of_nonneg_left hlog_le h2m_pos.le
            have hlhs : ((2 * m : ℕ) : ℝ) * (1 / ((2 * m : ℕ) : ℝ) *
                Real.log ‖Audit.A4011.rivoalP a r (2 * m) idx 1‖) =
                Real.log ‖Audit.A4011.rivoalP a r (2 * m) idx 1‖ := by
              field_simp [h2m_pos.ne']
            rw [hlhs] at hmul2
            push_cast at hmul2
            linarith [mul_pos hε hm_pos]
        have hsum := h1.add h2
        rw [add_zero] at hsum
        exact hsum.congr fun m => by dsimp only [error]; rw [add_div]
      · refine Filter.Eventually.of_forall fun m => ?_
        by_cases hp0 : p k m = 0
        · exact Or.inl hp0
        · right
          have hpk_eq : |(p k m : ℝ)| =
              (Audit.A4011.rivoalLCM (2 * m) : ℝ) ^ a * ‖Audit.A4011.rivoalP a r (2 * m) idx 1‖ := by
            have h1 := congrArg norm (hp k m)
            simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast] at h1
            exact h1.symm
          have hpk_pos : 0 < |(p k m : ℝ)| := abs_pos.mpr (by exact_mod_cast hp0)
          have hlcm_pos : (0 : ℝ) < (Audit.A4011.rivoalLCM (2 * m) : ℝ) := by
            exact_mod_cast rivoalLCM_pos (2 * m)
          have hP_pos : 0 < ‖Audit.A4011.rivoalP a r (2 * m) idx 1‖ := by
            by_contra hnp
            have h0 : ‖Audit.A4011.rivoalP a r (2 * m) idx 1‖ = 0 :=
              le_antisymm (not_lt.mp hnp) (norm_nonneg _)
            rw [h0, mul_zero] at hpk_eq
            linarith
          rw [hpk_eq, Real.log_mul (pow_pos hlcm_pos a).ne' hP_pos.ne',
            Real.log_pow, hlog_lcm (2 * m), Real.log_pow]
          have hβ_log : Real.log β₀ = (a : ℝ) + Real.log B_poly := by
            dsimp only [β₀, B_poly]
            rw [mul_assoc, Real.log_mul (Real.exp_pos _).ne' hB_pos.ne', Real.log_exp]
          rw [hβ_log]
          have herr_ge : Real.log ‖Audit.A4011.rivoalP a r (2 * m) idx 1‖ -
              (2 * m : ℝ) * Real.log B_poly ≤ err_p m := le_max_right _ _
          dsimp only [error]
          push_cast
          linarith
    have hnest := prove_claim_8 N θ hN2 p (α₀ ^ 2) (β₀ ^ 2)
      (pow_pos hα₀_pos 2) (by nlinarith) (by nlinarith) hform_8 hcoeff_8
    have hrange_eq : Set.range θ =
        insert (1 : ℝ) (Audit.A4011.rivoalZetaAt '' {j : ℕ | 3 ≤ j ∧ j ≤ a ∧ Odd j}) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, rfl⟩
        dsimp only [θ]
        by_cases hk0 : k.val = 0
        · left; rw [ite_eq_left_iff.mpr (fun h => absurd hk0 h)]
        · right
          rw [ite_eq_right_iff.mpr (fun h => absurd h hk0)]
          have hklt := k.isLt; dsimp only [N] at hklt
          exact ⟨2 * k.val + 1, ⟨by omega, by omega, ⟨k.val, rfl⟩⟩, rfl⟩
      · rintro (rfl | ⟨j, ⟨hj3, hja, ⟨m, rfl⟩⟩, rfl⟩)
        · refine ⟨⟨0, by omega⟩, ?_⟩; simp [θ]
        · refine ⟨⟨m, by dsimp only [N]; omega⟩, ?_⟩
          dsimp only [θ]
          rw [ite_eq_right_iff.mpr (fun h => by omega)]
    rw [hrange_eq] at hnest
    change 1 - Real.log (α₀ ^ 2) / Real.log (β₀ ^ 2) ≤ (Audit.A4011.rivoalDelta a : ℝ) at hnest
    have hrat_eq : 1 - Real.log (α₀ ^ 2) / Real.log (β₀ ^ 2) =
        (Real.log β₀ - Real.log α₀) / Real.log β₀ := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      have hlog_β_ne : Real.log β₀ ≠ 0 := (Real.log_pos hβ₀_gt1).ne'
      field_simp [hlog_β_ne]
    rw [hrat_eq, hlog_β₀] at hnest
    rw [hlog_β₀] at hlog_diff
    exact le_trans (div_le_div_of_nonneg_right hlog_diff hG_pos.le) hnest

/- ============================================================
   Part 5: Final Assembly (theorem solution : Audit.A4011.claim_1)
   ============================================================ -/

theorem solution : Audit.A4011.claim_1 := by
  intro ε hε
  let r_seq : ℕ → ℕ := fun a => ⌊Audit.A4011.rivoalIdealR a + 1 / 2⌋₊
  have hr_ideal_div : Filter.Tendsto (fun a : ℕ => Audit.A4011.rivoalIdealR a / (a : ℝ))
      Filter.atTop (nhds 0) := by
    have hlog2 : Filter.Tendsto (fun a : ℕ => (Real.log (a : ℝ))⁻¹ ^ (2 : ℕ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun a : ℕ => (Real.log (a : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp Audit.A4011.rivoal_log_large
      simpa using h1.pow 2
    refine hlog2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with a ha
    have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    unfold Audit.A4011.rivoalIdealR
    field_simp [ha_ne]
  have hr_ev : ∀ᶠ a : ℕ in Filter.atTop,
      Audit.A4011.rivoalNearestR a (r_seq a) ∧ 1 ≤ r_seq a ∧ 2 * r_seq a < a := by
    have h1 := Audit.A4011.rivoal_ideal_large.eventually (Filter.eventually_ge_atTop (2 : ℝ))
    have h2 := hr_ideal_div.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
    filter_upwards [h1, h2, Filter.eventually_ge_atTop (16 : ℕ)] with a ha_big ha_div ha16
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hId_lt : Audit.A4011.rivoalIdealR a < (a : ℝ) / 4 := by
      have := (div_lt_iff₀ ha_pos).mp ha_div
      linarith
    have hr_lo : Audit.A4011.rivoalIdealR a - 1 / 2 < (r_seq a : ℝ) := by
      have := Nat.lt_floor_add_one (Audit.A4011.rivoalIdealR a + 1 / 2)
      dsimp only [r_seq]; linarith
    have hr_hi : (r_seq a : ℝ) ≤ Audit.A4011.rivoalIdealR a + 1 / 2 :=
      Nat.floor_le (by linarith)
    have hr1 : 1 ≤ r_seq a := by
      have : (1 : ℝ) ≤ (r_seq a : ℝ) := by linarith
      exact_mod_cast this
    have h2r : 2 * r_seq a < a := by
      have : (2 * (r_seq a : ℝ)) < (a : ℝ) := by
        have ha16_r : (16 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha16
        linarith
      exact_mod_cast this
    refine ⟨⟨h2r, fun s _ => ?_⟩, hr1, h2r⟩
    have hdist_r : |(r_seq a : ℝ) - Audit.A4011.rivoalIdealR a| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    by_cases hsr : s = r_seq a
    · rw [hsr]
    · have hdist_s : 1 / 2 ≤ |(s : ℝ) - Audit.A4011.rivoalIdealR a| := by
        rcases lt_or_gt_of_ne hsr with hlt | hgt
        · have hs_le : (s : ℝ) + 1 ≤ (r_seq a : ℝ) := by exact_mod_cast (by omega : s + 1 ≤ r_seq a)
          have hneg : (s : ℝ) - Audit.A4011.rivoalIdealR a ≤ -1 / 2 := by linarith
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hs_ge : (r_seq a : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (by omega : r_seq a + 1 ≤ s)
          have hpos : 1 / 2 ≤ (s : ℝ) - Audit.A4011.rivoalIdealR a := by linarith
          rw [abs_of_nonneg (by linarith)]; linarith
      exact le_trans hdist_r hdist_s
  have h16 := (Audit.A4011.prove_claim_16 r_seq (hr_ev.mono fun _ h => h.1)).2.2
  have hclose := h16.eventually (lt_mem_nhds (show (1 - ε : ℝ) < 1 by linarith))
  -- Also combine with hr_ev and a >= 3 along a = 2*n + 1
  have hcomb : ∀ᶠ a : ℕ in Filter.atTop,
      1 - ε < (Audit.A4011.rivoalBoundF a (r_seq a) / Audit.A4011.rivoalBoundG a (r_seq a)) /
        (Real.log (a : ℝ) / (1 + Real.log 2)) ∧
      1 ≤ r_seq a ∧ 2 * r_seq a < a ∧ 3 ≤ a := by
    filter_upwards [hclose, hr_ev, Filter.eventually_ge_atTop 3] with a h1 h2 h3
    exact ⟨h1, h2.2.1, h2.2.2, h3⟩
  obtain ⟨A₀, hA₀⟩ := Filter.eventually_atTop.mp hcomb
  refine ⟨max A₀ 2, fun n hn => ?_⟩
  set a : ℕ := 2 * n + 1
  have ha_ge : A₀ ≤ a := by
    have : A₀ ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn)
    omega
  have hn_ge2 : 2 ≤ n := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hn)
  obtain ⟨hrat_gt, hr1, h2r, ha3⟩ := hA₀ a ha_ge
  have ha_odd : Odd a := ⟨n, rfl⟩
  have h14 := prove_claim_14 a (r_seq a) ha_odd ha3 hr1 h2r
  have hlog2_pos : 0 < 1 + Real.log 2 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); linarith
  have hloga_pos : 0 < Real.log (a : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hden_pos : 0 < Real.log (a : ℝ) / (1 + Real.log 2) := div_pos hloga_pos hlog2_pos
  have h1 : (1 - ε) * (Real.log (a : ℝ) / (1 + Real.log 2)) ≤
      Audit.A4011.rivoalBoundF a (r_seq a) / Audit.A4011.rivoalBoundG a (r_seq a) :=
    le_of_lt ((lt_div_iff₀ hden_pos).mp hrat_gt)
  have hspan_eq : Audit.A4011.oddZetaSpan n =
      Submodule.span ℚ
        (insert (1 : ℝ) (Audit.A4011.rivoalZetaAt '' {j : ℕ | 3 ≤ j ∧ j ≤ a ∧ Odd j})) := by
    unfold Audit.A4011.oddZetaSpan
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨k, ⟨hk1, hkn⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨2 * k + 1, ⟨by omega, by omega, ⟨k, rfl⟩⟩, rfl⟩
    · rintro (rfl | ⟨j, ⟨hj3, hja, ⟨k, rfl⟩⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨k, ⟨by omega, by omega⟩, rfl⟩
  have hfinrank_eq : Module.finrank ℚ (Audit.A4011.oddZetaSpan n) = Audit.A4011.rivoalDelta a := by
    unfold Audit.A4011.rivoalDelta
    rw [hspan_eq]
  rw [hfinrank_eq]
  by_cases h1e : 1 - ε ≤ 0
  · have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hneg : (1 - ε) / (1 + Real.log 2) * Real.log (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h1e hlog2_pos.le) hlogn_nn
    exact le_trans hneg (Nat.cast_nonneg _)
  · push Not at h1e
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (a : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
        (by exact_mod_cast (by omega : n ≤ a))
    have h2 : (1 - ε) / (1 + Real.log 2) * Real.log (n : ℝ) ≤
        (1 - ε) * (Real.log (a : ℝ) / (1 + Real.log 2)) := by
      have hrew1 : (1 - ε) / (1 + Real.log 2) * Real.log (n : ℝ) =
          ((1 - ε) / (1 + Real.log 2)) * Real.log (n : ℝ) := rfl
      have hrew2 : (1 - ε) * (Real.log (a : ℝ) / (1 + Real.log 2)) =
          ((1 - ε) / (1 + Real.log 2)) * Real.log (a : ℝ) := by ring
      rw [hrew2]
      exact mul_le_mul_of_nonneg_left hlog_le (div_nonneg h1e.le hlog2_pos.le)
    exact le_trans h2 (le_trans h1 h14)

end Sub.S6434

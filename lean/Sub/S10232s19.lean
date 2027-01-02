import Mathlib
import Audit.A10232
import Audit.A10232s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s19

open Matrix MeasureTheory ProbabilityTheory

-- Helper: restrict a matrix satisfying gramInv X T G to the T × T block
private def blockOf {p : ℕ} (T : Finset (Fin p)) (G : Matrix (Fin p) (Fin p) ℝ) :
    Matrix {j : Fin p // j ∈ T} {j : Fin p // j ∈ T} ℝ :=
  fun i j => G i.1 j.1

-- Helper: embed a T × T matrix into p × p padded with zeros
private def padMatrix {p : ℕ} (T : Finset (Fin p))
    (H : Matrix {j : Fin p // j ∈ T} {j : Fin p // j ∈ T} ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j => if hi : i ∈ T then (if hj : j ∈ T then H ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0

private lemma sum_eq_sum_coe {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) (f : α → ℝ)
    (hz : ∀ x, x ∉ T → f x = 0) :
    ∑ x : α, f x = ∑ x : {k : α // k ∈ T}, f x.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => hz x hx)]
  exact (Finset.sum_coe_sort T f).symm

private lemma gramInv_block_mul {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (G : Matrix (Fin p) (Fin p) ℝ) (hG : Audit.A10232.gramInv X T G) :
    blockOf T G * Audit.A10232s19.gram X T = 1 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have hij := hG.2.2 i j hj
  simp only [blockOf, Audit.A10232s19.gram, Audit.A10232s19.colSubmatrix,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.one_apply,
    Subtype.mk.injEq] at hij ⊢
  rw [← hij]
  calc ∑ x : {k : Fin p // k ∈ T}, G i x.1 * ∑ r : Fin n, X r x.1 * X r j
      = ∑ x : Fin p, G i x * ∑ r : Fin n, X r x * X r j :=
          (sum_eq_sum_coe T (fun x => G i x * ∑ r : Fin n, X r x * X r j) fun x hx => by
            have hz : G i x = 0 := hG.1 i x hx
            rw [hz, zero_mul]).symm
    _ = ∑ r : Fin n, (∑ x : Fin p, G i x * X r x) * X r j := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm

private lemma gramInv_det_ne_zero {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (G : Matrix (Fin p) (Fin p) ℝ) (hG : Audit.A10232.gramInv X T G) :
    (Audit.A10232s19.gram X T).det ≠ 0 := by
  intro h0
  have hmul := gramInv_block_mul X T G hG
  have hdet := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at hdet
  exact zero_ne_one hdet

private lemma gramInv_eq_pad {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (G : Matrix (Fin p) (Fin p) ℝ) (hG : Audit.A10232.gramInv X T G) :
    G = padMatrix T (Audit.A10232s19.gram X T)⁻¹ := by
  have hdet := isUnit_iff_ne_zero.mpr (gramInv_det_ne_zero X T G hG)
  have hblk : blockOf T G = (Audit.A10232s19.gram X T)⁻¹ := by
    calc blockOf T G
        = blockOf T G * 1 := by simp
      _ = blockOf T G * (Audit.A10232s19.gram X T * (Audit.A10232s19.gram X T)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hdet]
      _ = (blockOf T G * Audit.A10232s19.gram X T) * (Audit.A10232s19.gram X T)⁻¹ := by
            rw [Matrix.mul_assoc]
      _ = (Audit.A10232s19.gram X T)⁻¹ := by rw [gramInv_block_mul X T G hG, one_mul]
  ext i j
  by_cases hi : i ∈ T
  · by_cases hj : j ∈ T
    · simp only [padMatrix, hi, hj, ↓reduceDIte]
      have := congr_fun (congr_fun hblk ⟨i, hi⟩) ⟨j, hj⟩
      exact this
    · simp only [padMatrix, hi, hj, ↓reduceDIte]
      exact hG.1 i j hj
  · simp only [padMatrix, hi, ↓reduceDIte]
    exact congr_fun (hG.2.1 i hi) j

private lemma pad_gramInv {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (hdet : (Audit.A10232s19.gram X T).det ≠ 0) :
    Audit.A10232.gramInv X T (padMatrix T (Audit.A10232s19.gram X T)⁻¹) := by
  refine ⟨fun i j hj => by by_cases hi : i ∈ T <;> simp [padMatrix, hi, hj],
    fun i hi => funext fun j => by simp [padMatrix, hi],
    fun i j hj => ?_⟩
  by_cases hi : i ∈ T
  · have hmul := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
    have hij := congr_fun (congr_fun hmul ⟨i, hi⟩) ⟨j, hj⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq,
      Audit.A10232s19.gram, Audit.A10232s19.colSubmatrix, Matrix.transpose_apply,
      Matrix.submatrix_apply] at hij ⊢
    rw [← hij]
    calc ∑ r : Fin n, (∑ x : Fin p, padMatrix T (Audit.A10232s19.gram X T)⁻¹ i x * X r x) * X r j
        = ∑ x : Fin p, padMatrix T (Audit.A10232s19.gram X T)⁻¹ i x * ∑ r : Fin n, X r x * X r j := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      _ = ∑ x : {k : Fin p // k ∈ T}, (Audit.A10232s19.gram X T)⁻¹ ⟨i, hi⟩ x *
            ∑ r : Fin n, X r x.1 * X r j := by
          rw [sum_eq_sum_coe T _ fun x hx => by simp [padMatrix, hi, hx]]
          refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ => by simp [padMatrix, hi, hx]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, padMatrix, hi, ↓reduceDIte,
      zero_mul, Finset.sum_const_zero, Matrix.one_apply]
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    simp [hne]

private lemma pad_mulVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (H : Matrix {j : Fin p // j ∈ T} {j : Fin p // j ∈ T} ℝ)
    (y : Fin n → ℝ) :
    (padMatrix T H * Xᵀ).mulVec y =
      Audit.A10232s19.extendVec T (H.mulVec ((Audit.A10232s19.colSubmatrix X T)ᵀ.mulVec y)) := by
  ext i
  by_cases hi : i ∈ T
  · simp only [Audit.A10232s19.extendVec, hi, ↓reduceDIte, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, padMatrix, Audit.A10232s19.colSubmatrix,
      Matrix.submatrix_apply]
    calc ∑ r : Fin n, (∑ x : Fin p, (if hx : x ∈ T then H ⟨i, hi⟩ ⟨x, hx⟩ else 0) * X r x) * y r
        = ∑ x : Fin p, (if hx : x ∈ T then H ⟨i, hi⟩ ⟨x, hx⟩ else 0) * ∑ r : Fin n, X r x * y r := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      _ = ∑ x : {k : Fin p // k ∈ T}, H ⟨i, hi⟩ x * ∑ r : Fin n, X r x.1 * y r := by
          rw [sum_eq_sum_coe T _ fun x hx => by simp [hx]]
          refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ => by simp [hx]
  · simp [Audit.A10232s19.extendVec, hi, Matrix.mulVec, dotProduct, Matrix.mul_apply, padMatrix]

private lemma trace_pad {p : ℕ} (T : Finset (Fin p))
    (H : Matrix {j : Fin p // j ∈ T} {j : Fin p // j ∈ T} ℝ) :
    Matrix.trace (padMatrix T H) = Matrix.trace H := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [sum_eq_sum_coe T _ fun i hi => by simp [padMatrix, hi]]
  refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => by simp [padMatrix, hi]

private lemma noise_eq_gaussianVector (n : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) :
    Audit.A10232.noise n σ = Audit.A10232s19.gaussianVector n σ := by
  unfold Audit.A10232.noise Audit.A10232s19.gaussianVector
  congr 1; funext _
  apply congr_arg (gaussianReal 0)
  apply NNReal.eq
  simp [Real.coe_toNNReal σ hσ]; rfl

private lemma l2sq_extendVec {p : ℕ} (T : Finset (Fin p)) (v : {j : Fin p // j ∈ T} → ℝ) :
    Audit.A10232s19.l2sq (Audit.A10232s19.extendVec T v) = Audit.A10232s19.l2sq v := by
  unfold Audit.A10232s19.l2sq Audit.A10232s19.extendVec
  rw [sum_eq_sum_coe T _ fun i hi => by simp [hi]]
  refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => by simp [hi]

private lemma cut_compl_eq_trunc {p : ℕ} (T : Finset (Fin p)) (b : Fin p → ℝ) :
    Audit.A10232.cut b Tᶜ = Audit.A10232s19.truncVec (Finset.univ \ T) b := by
  ext i
  simp [Audit.A10232.cut, Audit.A10232s19.truncVec]

private lemma e2_eq_l2sq {p : ℕ} (v : Fin p → ℝ) :
    Audit.A10232.e2 v = Audit.A10232s19.l2sq v := by
  unfold Audit.A10232.e2 Audit.A10232s19.l2sq dotProduct
  refine Finset.sum_congr rfl fun i _ => by simp [sq]

theorem solution : Audit.A10232.claim_19 ↔ Audit.A10232s19.claim_1 := by
  constructor
  · intro h n p hn hp σ hσ X hunit β I hdet
    let G := padMatrix I (Audit.A10232s19.gram X I)⁻¹
    have hG := pad_gramInv X I hdet
    have hunit' : Audit.A10232.unitCols X := fun j => by
      simpa [Audit.A10232.e2, Audit.A10232s19.l2sq, dotProduct, Matrix.col, sq] using hunit j
    have hres := h X β I G σ hunit' hG hσ
    have hpred : ∀ z : Fin n → ℝ,
        Audit.A10232.predict X G β z = Audit.A10232s19.betaHatSubset X (X.mulVec β + z) I :=
      fun z => pad_mulVec X I (Audit.A10232s19.gram X I)⁻¹ (X.mulVec β + z)
    have hbias_eq : (G * Xᵀ).mulVec (X.mulVec (Audit.A10232.cut β Iᶜ)) =
        Audit.A10232s19.extendVec I
          ((Audit.A10232s19.gram X I)⁻¹.mulVec
            ((Audit.A10232s19.colSubmatrix X I)ᵀ.mulVec
              (X.mulVec (Audit.A10232s19.truncVec (Finset.univ \ I) β)))) := by
      rw [cut_compl_eq_trunc]; exact pad_mulVec X I _ _
    have hvar_eq : ∀ z : Fin n → ℝ, (G * Xᵀ).mulVec z =
        Audit.A10232s19.extendVec I
          ((Audit.A10232s19.gram X I)⁻¹.mulVec
            ((Audit.A10232s19.colSubmatrix X I)ᵀ.mulVec z)) :=
      fun z => pad_mulVec X I _ z
    have hext_add : ∀ u v : {j : Fin p // j ∈ I} → ℝ,
        Audit.A10232s19.extendVec I u + Audit.A10232s19.extendVec I v =
          Audit.A10232s19.extendVec I (u + v) := fun u v => by
      ext j; by_cases hj : j ∈ I <;> simp [Audit.A10232s19.extendVec, hj]
    refine ⟨fun z => ⟨?_, ?_⟩, ?_⟩
    · have := (hres.1 z).1
      rw [hpred z, e2_eq_l2sq, e2_eq_l2sq, e2_eq_l2sq] at this
      exact this
    · have := (hres.1 z).2
      rw [hpred z, hbias_eq, hvar_eq z, hext_add] at this
      exact this
    · have h2 := hres.2
      unfold Audit.A10232.risk at h2
      have hcut_eq : Audit.A10232.cut β I = Audit.A10232s19.truncVec I β := rfl
      simp only [hpred, noise_eq_gaussianVector n σ hσ, e2_eq_l2sq, hcut_eq] at h2
      rw [h2, hbias_eq, l2sq_extendVec, trace_pad]
  · intro h n p X b T G σ hunit hG hσ
    by_cases hp0 : p = 0
    · subst hp0
      have hb0 : ∀ (v : Fin 0 → ℝ), v = 0 := fun v => funext fun i => Fin.elim0 i
      refine ⟨fun z => ⟨by simp [Audit.A10232.e2], by funext i; exact Fin.elim0 i⟩, ?_⟩
      simp [Audit.A10232.risk, Audit.A10232.e2, Matrix.trace]
    · have hp : 0 < p := Nat.pos_of_ne_zero hp0
      have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 => by
        subst hn0; have := hunit ⟨0, hp⟩; simp [Audit.A10232.e2] at this
      have hdet := gramInv_det_ne_zero X T G hG
      have hGeq := gramInv_eq_pad X T G hG
      have hunit' : ∀ j : Fin p, Audit.A10232s19.l2sq (fun i : Fin n => X i j) = 1 := fun j => by
        simpa [Audit.A10232.e2, Audit.A10232s19.l2sq, dotProduct, Matrix.col, sq] using hunit j
      have hres := h n p hn hp σ hσ X hunit' b T hdet
      have hpred : ∀ z : Fin n → ℝ,
          Audit.A10232.predict X G b z = Audit.A10232s19.betaHatSubset X (X.mulVec b + z) T :=
        fun z => by rw [hGeq]; exact pad_mulVec X T _ (X.mulVec b + z)
      have hbias_eq : (G * Xᵀ).mulVec (X.mulVec (Audit.A10232.cut b Tᶜ)) =
          Audit.A10232s19.extendVec T
            ((Audit.A10232s19.gram X T)⁻¹.mulVec
              ((Audit.A10232s19.colSubmatrix X T)ᵀ.mulVec
                (X.mulVec (Audit.A10232s19.truncVec (Finset.univ \ T) b)))) := by
        rw [hGeq, cut_compl_eq_trunc]; exact pad_mulVec X T _ _
      have hvar_eq : ∀ z : Fin n → ℝ, (G * Xᵀ).mulVec z =
          Audit.A10232s19.extendVec T
            ((Audit.A10232s19.gram X T)⁻¹.mulVec
              ((Audit.A10232s19.colSubmatrix X T)ᵀ.mulVec z)) :=
        fun z => by rw [hGeq]; exact pad_mulVec X T _ z
      have hext_add : ∀ u v : {j : Fin p // j ∈ T} → ℝ,
          Audit.A10232s19.extendVec T (u + v) =
            Audit.A10232s19.extendVec T u + Audit.A10232s19.extendVec T v := fun u v => by
        ext j; by_cases hj : j ∈ T <;> simp [Audit.A10232s19.extendVec, hj]
      refine ⟨fun z => ⟨?_, ?_⟩, ?_⟩
      · have := (hres.1 z).1
        rw [← hpred z, ← e2_eq_l2sq, ← e2_eq_l2sq, ← e2_eq_l2sq] at this
        exact this
      · have := (hres.1 z).2
        rw [← hpred z, hext_add, ← hbias_eq, ← hvar_eq z] at this
        exact this
      · have h2 := hres.2
        unfold Audit.A10232.risk
        have hcut_eq : Audit.A10232.cut b T = Audit.A10232s19.truncVec T b := rfl
        simp only [hpred, noise_eq_gaussianVector n σ hσ, e2_eq_l2sq, hcut_eq]
        rw [h2, hbias_eq, l2sq_extendVec, hGeq, trace_pad]

end Sub.S10232s19

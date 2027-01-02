import Mathlib
import Audit.A10232
import Audit.A10232s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s15

open Matrix MeasureTheory ProbabilityTheory

private def blockOf {p : ℕ} (T : Finset (Fin p)) (G : Matrix (Fin p) (Fin p) ℝ) :
    Matrix {j : Fin p // j ∈ T} {j : Fin p // j ∈ T} ℝ :=
  fun i j => G i.1 j.1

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
    blockOf T G * Audit.A10232s15.gramMatrix X T = 1 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have hij := hG.2.2 i j hj
  simp only [blockOf, Audit.A10232s15.gramMatrix, Audit.A10232s15.subMatrix,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Subtype.mk.injEq] at hij ⊢
  rw [← hij]
  calc ∑ x : {k : Fin p // k ∈ T}, G i x.1 * ∑ r : Fin n, X r x.1 * X r j
      = ∑ x : Fin p, G i x * ∑ r : Fin n, X r x * X r j :=
          (sum_eq_sum_coe T (fun x => G i x * ∑ r : Fin n, X r x * X r j) fun x hx => by
            have hz : G i x = 0 := hG.1 i x hx
            rw [hz, zero_mul]).symm
    _ = ∑ r : Fin n, (∑ x : Fin p, G i x * X r x) * X r j := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

private lemma gramInv_det_ne_zero {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (G : Matrix (Fin p) (Fin p) ℝ) (hG : Audit.A10232.gramInv X T G) :
    (Audit.A10232s15.gramMatrix X T).det ≠ 0 := by
  intro h0
  have hdet := congr_arg Matrix.det (gramInv_block_mul X T G hG)
  rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at hdet
  exact zero_ne_one hdet

private lemma gramInv_eq_pad {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (G : Matrix (Fin p) (Fin p) ℝ) (hG : Audit.A10232.gramInv X T G) :
    G = padMatrix T (Audit.A10232s15.gramInv X T) := by
  have hdet := isUnit_iff_ne_zero.mpr (gramInv_det_ne_zero X T G hG)
  have hblk : blockOf T G = Audit.A10232s15.gramInv X T := by
    unfold Audit.A10232s15.gramInv
    calc blockOf T G
        = blockOf T G * 1 := by simp
      _ = blockOf T G * (Audit.A10232s15.gramMatrix X T * (Audit.A10232s15.gramMatrix X T)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hdet]
      _ = (blockOf T G * Audit.A10232s15.gramMatrix X T) * (Audit.A10232s15.gramMatrix X T)⁻¹ := by
            rw [Matrix.mul_assoc]
      _ = (Audit.A10232s15.gramMatrix X T)⁻¹ := by rw [gramInv_block_mul X T G hG, one_mul]
  ext i j
  by_cases hi : i ∈ T
  · by_cases hj : j ∈ T
    · simp only [padMatrix, hi, hj, ↓reduceDIte]
      exact congr_fun (congr_fun hblk ⟨i, hi⟩) ⟨j, hj⟩
    · simp only [padMatrix, hi, hj, ↓reduceDIte]; exact hG.1 i j hj
  · simp only [padMatrix, hi, ↓reduceDIte]; exact congr_fun (hG.2.1 i hi) j

private lemma pad_gramInv {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (hdet : (Audit.A10232s15.gramMatrix X T).det ≠ 0) :
    Audit.A10232.gramInv X T (padMatrix T (Audit.A10232s15.gramInv X T)) := by
  refine ⟨fun i j hj => by by_cases hi : i ∈ T <;> simp [padMatrix, hi, hj],
    fun i hi => funext fun j => by simp [padMatrix, hi],
    fun i j hj => ?_⟩
  by_cases hi : i ∈ T
  · have hmul := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
    have hij := congr_fun (congr_fun hmul ⟨i, hi⟩) ⟨j, hj⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq,
      Audit.A10232s15.gramMatrix, Audit.A10232s15.subMatrix, Matrix.transpose_apply] at hij ⊢
    rw [← hij]
    calc ∑ r : Fin n, (∑ x : Fin p, padMatrix T (Audit.A10232s15.gramInv X T) i x * X r x) * X r j
        = ∑ x : Fin p, padMatrix T (Audit.A10232s15.gramInv X T) i x * ∑ r : Fin n, X r x * X r j := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      _ = ∑ x : {k : Fin p // k ∈ T}, (Audit.A10232s15.gramMatrix X T)⁻¹ ⟨i, hi⟩ x *
            ∑ r : Fin n, X r x.1 * X r j := by
          rw [sum_eq_sum_coe T _ fun x hx => by simp [padMatrix, hi, hx]]
          refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ => by simp [padMatrix, hi, hx, Audit.A10232s15.gramInv]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, padMatrix, hi, ↓reduceDIte,
      zero_mul, Finset.sum_const_zero, Matrix.one_apply]
    simp [show i ≠ j from fun h => hi (h ▸ hj)]

private lemma pad_mulVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (H : Matrix {j : Fin p // j ∈ T} {j : Fin p // j ∈ T} ℝ)
    (y : Fin n → ℝ) :
    (padMatrix T H * Xᵀ).mulVec y =
      Audit.A10232s15.extendVec T (H.mulVec ((Audit.A10232s15.subMatrix X T)ᵀ.mulVec y)) := by
  ext i
  by_cases hi : i ∈ T
  · simp only [Audit.A10232s15.extendVec, hi, ↓reduceDIte, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, padMatrix, Audit.A10232s15.subMatrix]
    calc ∑ r : Fin n, (∑ x : Fin p, (if hx : x ∈ T then H ⟨i, hi⟩ ⟨x, hx⟩ else 0) * X r x) * y r
        = ∑ x : Fin p, (if hx : x ∈ T then H ⟨i, hi⟩ ⟨x, hx⟩ else 0) * ∑ r : Fin n, X r x * y r := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      _ = ∑ x : {k : Fin p // k ∈ T}, H ⟨i, hi⟩ x * ∑ r : Fin n, X r x.1 * y r := by
          rw [sum_eq_sum_coe T _ fun x hx => by simp [hx]]
          refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ => by simp [hx]
  · simp [Audit.A10232s15.extendVec, hi, Matrix.mulVec, dotProduct, Matrix.mul_apply, padMatrix]

private lemma trace_pad {p : ℕ} (T : Finset (Fin p))
    (H : Matrix {j : Fin p // j ∈ T} {j : Fin p // j ∈ T} ℝ) :
    Matrix.trace (padMatrix T H) = Matrix.trace H := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [sum_eq_sum_coe T _ fun i hi => by simp [padMatrix, hi]]
  refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => by simp [padMatrix, hi]

private lemma rip_set_eq15 {n p S : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    {d : ℝ | Audit.A10232.rip X S d} =
      {d : ℝ | 0 ≤ d ∧ Audit.A10232s15.RestrictedIsometryBound X S d} := by
  ext d
  constructor
  · rintro ⟨hd0, hd⟩
    refine ⟨hd0, fun T c hT => ?_⟩
    let v : Fin p → ℝ := Audit.A10232s15.extendVec T c
    have hv := hd v ⟨T, hT, fun j hj => by simp [v, Audit.A10232s15.extendVec, hj]⟩
    have hXv : X.mulVec v = (Audit.A10232s15.subMatrix X T).mulVec c := by
      ext i
      simp only [Matrix.mulVec, dotProduct, v, Audit.A10232s15.extendVec, Audit.A10232s15.subMatrix]
      rw [sum_eq_sum_coe T _ fun j hj => by simp [hj]]
      refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [hj]
    have hvc : Audit.A10232.e2 v = Audit.A10232s15.l2Sq c := by
      unfold Audit.A10232.e2 Audit.A10232s15.l2Sq dotProduct
      rw [sum_eq_sum_coe T _ fun j hj => by simp [v, Audit.A10232s15.extendVec, hj]]
      refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [v, Audit.A10232s15.extendVec, hj, sq]
    rw [hXv, hvc] at hv
    simpa [Audit.A10232.e2, Audit.A10232s15.l2Sq, dotProduct, sq] using hv
  · rintro ⟨hd0, hd⟩
    refine ⟨hd0, fun v ⟨T, hT, hv⟩ => ?_⟩
    let c : {j : Fin p // j ∈ T} → ℝ := fun j => v j.1
    have hres := hd T c hT
    have hXv : (Audit.A10232s15.subMatrix X T).mulVec c = X.mulVec v := by
      ext i
      simp only [Matrix.mulVec, dotProduct, c, Audit.A10232s15.subMatrix]
      exact (sum_eq_sum_coe T (fun j => X i j * v j) fun j hj => by rw [hv j hj, mul_zero]).symm
    have hvc : Audit.A10232s15.l2Sq c = Audit.A10232.e2 v := by
      unfold Audit.A10232s15.l2Sq Audit.A10232.e2 dotProduct
      rw [sum_eq_sum_coe T (fun j => v j * v j) fun j hj => by rw [hv j hj, mul_zero]]
      refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [c, sq]
    rw [hXv, hvc] at hres
    simpa [Audit.A10232.e2, Audit.A10232s15.l2Sq, dotProduct, sq] using hres

private lemma e2_nonneg15 {m : ℕ} (v : Fin m → ℝ) : 0 ≤ Audit.A10232.e2 v := by
  unfold Audit.A10232.e2 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma isLeast_sInf_rip15 {n p S : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Audit.A10232.delta X S (Audit.A10232s15.restrictedIsometryConstant X S) := by
  have hbdd : BddBelow {a : ℝ | Audit.A10232.rip X S a} := ⟨0, fun a ha => ha.1⟩
  let B : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2
  have hBnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hne : {a : ℝ | Audit.A10232.rip X S a}.Nonempty := by
    refine ⟨B, by positivity, fun v _ => ⟨?_, ?_⟩⟩
    · have hv := e2_nonneg15 v
      have hXv := e2_nonneg15 (X.mulVec v)
      nlinarith
    · have hcs : Audit.A10232.e2 (X.mulVec v) ≤
          (∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2) * Audit.A10232.e2 v := by
        unfold Audit.A10232.e2 dotProduct; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p)) (fun j => X i j) v
        have h2 : (X.mulVec v) i * (X.mulVec v) i = (∑ j : Fin p, X i j * v j) ^ 2 := by
          simp [Matrix.mulVec, dotProduct, sq]
        have h3 : (∑ j : Fin p, v j ^ 2) = ∑ j : Fin p, v j * v j :=
          Finset.sum_congr rfl fun j _ => sq (v j)
        rw [h2, ← h3]; exact h1
      have hv := e2_nonneg15 v
      nlinarith
  have hseq : Audit.A10232s15.restrictedIsometryConstant X S = sInf {a : ℝ | Audit.A10232.rip X S a} := by
    unfold Audit.A10232s15.restrictedIsometryConstant; rw [← rip_set_eq15]
  rw [hseq]
  refine ⟨⟨le_csInf hne fun a ha => ha.1, fun v hv => ⟨?_, ?_⟩⟩, fun b hb => csInf_le hbdd hb⟩
  · by_cases hv0 : Audit.A10232.e2 v = 0
    · rw [hv0, mul_zero]; exact e2_nonneg15 (X.mulVec v)
    · have hvpos : 0 < Audit.A10232.e2 v := lt_of_le_of_ne (e2_nonneg15 v) (Ne.symm hv0)
      have hbd : 1 - Audit.A10232.e2 (X.mulVec v) / Audit.A10232.e2 v ≤
          sInf {a : ℝ | Audit.A10232.rip X S a} :=
        le_csInf hne fun a ha => by
          have := (le_div_iff₀ hvpos).mpr (ha.2 v hv).1; linarith
      exact (le_div_iff₀ hvpos).mp (by linarith)
  · by_cases hv0 : Audit.A10232.e2 v = 0
    · rw [hv0, mul_zero]
      obtain ⟨a, ha⟩ := hne; have := (ha.2 v hv).2; rwa [hv0, mul_zero] at this
    · have hvpos : 0 < Audit.A10232.e2 v := lt_of_le_of_ne (e2_nonneg15 v) (Ne.symm hv0)
      have hbd : Audit.A10232.e2 (X.mulVec v) / Audit.A10232.e2 v - 1 ≤
          sInf {a : ℝ | Audit.A10232.rip X S a} :=
        le_csInf hne fun a ha => by
          have := (div_le_iff₀ hvpos).mpr (ha.2 v hv).2; linarith
      exact (div_le_iff₀ hvpos).mp (by linarith)

private lemma gram_det_ne_of_rip {n p S : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (d : ℝ) (hTS : T.card ≤ S) (hrip : Audit.A10232.rip X S d) (hd : d < 1) :
    (Audit.A10232s15.gramMatrix X T).det ≠ 0 := by
  intro hdet0
  have hnot_inj : ¬ Function.Injective (Audit.A10232s15.gramMatrix X T).mulVec := by
    intro hinj
    have hunit : IsUnit (Audit.A10232s15.gramMatrix X T).det := by
      have hlin := Matrix.mulVec_injective_iff_isUnit.mp hinj
      exact Matrix.isUnit_iff_isUnit_det _ |>.mp hlin
    exact hunit.ne_zero hdet0
  obtain ⟨c₁, c₂, heq, hne⟩ := Function.not_injective_iff.mp hnot_inj
  let c := c₁ - c₂
  have hc0 : c ≠ 0 := sub_ne_zero.mpr hne
  have hGc : (Audit.A10232s15.gramMatrix X T).mulVec c = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  let v := Audit.A10232s15.extendVec T c
  have hXveq : X.mulVec v = (Audit.A10232s15.subMatrix X T).mulVec c := by
    ext i
    simp only [Matrix.mulVec, dotProduct, v, Audit.A10232s15.extendVec, Audit.A10232s15.subMatrix]
    rw [sum_eq_sum_coe T _ fun j hj => by simp [hj]]
    refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [hj]
  have hXv0 : Audit.A10232.e2 (X.mulVec v) = 0 := by
    rw [hXveq]
    unfold Audit.A10232.e2
    have hdot : (Audit.A10232s15.subMatrix X T).mulVec c ⬝ᵥ (Audit.A10232s15.subMatrix X T).mulVec c =
        c ⬝ᵥ (Audit.A10232s15.gramMatrix X T).mulVec c := by
      calc (Audit.A10232s15.subMatrix X T).mulVec c ⬝ᵥ (Audit.A10232s15.subMatrix X T).mulVec c
          = ((Audit.A10232s15.subMatrix X T).mulVec c) ⬝ᵥ ((Audit.A10232s15.subMatrix X T).mulVec c) := rfl
        _ = (Audit.A10232s15.subMatrix X T).mulVec c ᵥ* (Audit.A10232s15.subMatrix X T) ⬝ᵥ c :=
              Matrix.dotProduct_mulVec _ _ _
        _ = ((Audit.A10232s15.subMatrix X T)ᵀ.mulVec ((Audit.A10232s15.subMatrix X T).mulVec c)) ⬝ᵥ c := by
              rw [Matrix.mulVec_transpose]
        _ = c ⬝ᵥ (Audit.A10232s15.gramMatrix X T).mulVec c := by
              unfold Audit.A10232s15.gramMatrix
              rw [Matrix.mulVec_mulVec, dotProduct_comm]
    rw [hdot, hGc]; simp
  have hlow := (hrip.2 v ⟨T, hTS, fun j hj => by simp [v, Audit.A10232s15.extendVec, hj]⟩).1
  rw [hXv0] at hlow
  obtain ⟨⟨j0, hj0⟩, hcj0⟩ : ∃ j : {j : Fin p // j ∈ T}, c j ≠ 0 := by
    by_contra hall; push_neg at hall; exact hc0 (funext hall)
  have hvpos : 0 < Audit.A10232.e2 v := Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨j0, Finset.mem_univ j0, by simp [v, Audit.A10232s15.extendVec, hj0, mul_self_pos.mpr hcj0]⟩
  nlinarith

private lemma noise_eq_stdNoise (n : ℕ) (σ : ℝ) :
    Audit.A10232.noise n (|σ|) = Audit.A10232s15.standardNoiseMeasure n σ := by
  unfold Audit.A10232.noise Audit.A10232s15.standardNoiseMeasure
  congr 1; funext _
  apply congr_arg (gaussianReal 0)
  apply NNReal.eq
  simp [Real.coe_toNNReal _ (sq_nonneg σ), sq_abs]

private lemma e2_eq_l2Sq15 {p : ℕ} (v : Fin p → ℝ) :
    Audit.A10232.e2 v = Audit.A10232s15.l2Sq v := by
  unfold Audit.A10232.e2 Audit.A10232s15.l2Sq dotProduct
  refine Finset.sum_congr rfl fun i _ => by simp [sq]

theorem solution : Audit.A10232.claim_15 ↔ Audit.A10232s15.claim_1 := by
  constructor
  · intro h n p S σ X β T0 hunit hT hcard hdlt
    have hδ := isLeast_sInf_rip15 (S := S) X
    have hdet := gram_det_ne_of_rip X T0 _ hcard.le hδ.1 hdlt
    let G := padMatrix T0 (Audit.A10232s15.gramInv X T0)
    have hG := pad_gramInv X T0 hdet
    have hunit' : Audit.A10232.unitCols X := fun j => by
      simpa [Audit.A10232.e2, dotProduct, Matrix.col, sq] using hunit j
    have hres := h X β T0 S G _ |σ| hunit' (abs_nonneg σ) hT hcard hδ hdlt hG
    have hpred : ∀ z : Fin n → ℝ,
        Audit.A10232.predict X G β z = Audit.A10232s15.oracleEstimator X T0 (Audit.A10232s15.modelY X β z) :=
      fun z => pad_mulVec X T0 (Audit.A10232s15.gramInv X T0) (X.mulVec β + z)
    have hvar : ∀ z : Fin n → ℝ, (G * Xᵀ).mulVec z =
        Audit.A10232s15.extendVec T0 ((Audit.A10232s15.gramInv X T0).mulVec ((Audit.A10232s15.subMatrix X T0)ᵀ.mulVec z)) :=
      fun z => pad_mulVec X T0 (Audit.A10232s15.gramInv X T0) z
    have hrisk : Audit.A10232.risk X G β β |σ| = Audit.A10232s15.oracleRisk n p σ X β T0 := by
      unfold Audit.A10232.risk Audit.A10232s15.oracleRisk
      simp only [hpred, noise_eq_stdNoise, e2_eq_l2Sq15]; rfl
    refine ⟨fun z => by rw [← hpred z, ← hvar z]; exact hres.1 z, ?_, ?_⟩
    · rw [← hrisk, hres.2.2.1, sq_abs, trace_pad]
    · rw [← hrisk]; simpa only [sq_abs] using hres.2.2.2
  · intro h n p X b T S G d σ hunit hσ hT hcard hd hdlt hG
    have hd_eq : Audit.A10232s15.restrictedIsometryConstant X S = d := by
      unfold Audit.A10232s15.restrictedIsometryConstant; rw [← rip_set_eq15]; exact hd.csInf_eq
    have hunit' : ∀ j : Fin p, Finset.sum Finset.univ (fun i : Fin n => X i j ^ 2) = 1 := fun j => by
      simpa [Audit.A10232.e2, dotProduct, Matrix.col, sq] using hunit j
    have hres := h n p S σ X b T hunit' hT hcard (by rwa [hd_eq])
    have hGeq := gramInv_eq_pad X T G hG
    have hpred : ∀ z : Fin n → ℝ,
        Audit.A10232.predict X G b z = Audit.A10232s15.oracleEstimator X T (Audit.A10232s15.modelY X b z) :=
      fun z => by rw [hGeq]; exact pad_mulVec X T (Audit.A10232s15.gramInv X T) (X.mulVec b + z)
    have hvar : ∀ z : Fin n → ℝ, (G * Xᵀ).mulVec z =
        Audit.A10232s15.extendVec T ((Audit.A10232s15.gramInv X T).mulVec ((Audit.A10232s15.subMatrix X T)ᵀ.mulVec z)) :=
      fun z => by rw [hGeq]; exact pad_mulVec X T (Audit.A10232s15.gramInv X T) z
    have hrisk : Audit.A10232.risk X G b b σ = Audit.A10232s15.oracleRisk n p σ X b T := by
      unfold Audit.A10232.risk Audit.A10232s15.oracleRisk
      rw [← abs_of_nonneg hσ, noise_eq_stdNoise, abs_of_nonneg hσ]
      simp only [hpred, e2_eq_l2Sq15]; rfl
    have h1 : ∀ z, Audit.A10232.predict X G b z = b + (G * Xᵀ).mulVec z :=
      fun z => by rw [hpred z, hvar z]; exact hres.1 z
    refine ⟨h1, ?_, ?_, ?_⟩
    · unfold Audit.A10232.risk
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp [h1 z]
    · rw [hrisk, hres.2.1, hGeq, trace_pad]
    · rw [hrisk, ← hd_eq]; exact hres.2.2

end Sub.S10232s15

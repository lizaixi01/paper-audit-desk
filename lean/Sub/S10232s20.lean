import Mathlib
import Audit.A10232
import Audit.A10232s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s20

open Matrix MeasureTheory ProbabilityTheory Finset Filter
open Audit.A10232s20 (restrictedMatrix restrictedIsometryConstant noiseMeasure
  leastSquaresCoefficient leastSquaresEstimator truncateVector subsetRisk
  optimalSubset idealRisk subsetProxy idealProxyMin squaredNorm vectorErrorSq)
open Audit.A10232 (V Mat Idx gramInv predict risk cut proxy e2 noise delta rip sparse unitCols)

noncomputable abbrev g0 (σ : ℝ) := gaussianReal 0 (σ.toNNReal ^ 2)
def pM {p : ℕ} (T : Idx p)
    (H : Matrix ↥T ↥T ℝ) : Mat p p :=
  fun i j => if hi : i ∈ T then if hj : j ∈ T then H ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

lemma sC {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) (f : α → ℝ)
    (hz : ∀ x, x ∉ T → f x = 0) : ∑ x : α, f x = ∑ x : {k : α // k ∈ T}, f x.1 := by
  rw [← sum_subset (subset_univ T) fun x _ hx => hz x hx]
  exact (sum_coe_sort T f).symm

lemma e2_nn {p : ℕ} (v : V p) : 0 ≤ e2 v := by
  unfold e2 dotProduct; exact sum_nonneg fun _ _ => mul_self_nonneg _

lemma iF {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | @insert a t ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a t)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma iS {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [sum_insert ha]
    rw [integral_add (hf a (mem_insert_self a t))
      (iF μ t f fun i hi => hf i (mem_insert_of_mem hi))]
    rw [ih fun i hi => hf i (mem_insert_of_mem hi)]

def blk {p : ℕ} (T : Idx p) (G : Mat p p) :
    Matrix ↥T ↥T ℝ :=
  fun i j => G i.1 j.1

lemma g1 {n p : ℕ} (X : Mat n p)
    (T : Idx p) (G : Mat p p) (hG : gramInv X T G) :
    blk T G * ((restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T) = 1 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have hij := hG.2.2 i j hj
  simp only [blk, restrictedMatrix, Matrix.mul_apply, transpose_apply, Matrix.one_apply, Subtype.mk.injEq] at hij ⊢
  calc ∑ x : ↥T, G i x.1 * ∑ r : Fin n, X r x.1 * X r j
      = ∑ x : Fin p, G i x * ∑ r : Fin n, X r x * X r j :=
          (sC T (fun x => G i x * ∑ r : Fin n, X r x * X r j) fun x hx => by rw [hG.1 i x hx, zero_mul]).symm
    _ = ∑ r : Fin n, (∑ x : Fin p, G i x * X r x) * X r j := by
          simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
    _ = if i = j then 1 else 0 := hij

lemma gdN {n p : ℕ} (X : Mat n p)
    (T : Idx p) (G : Mat p p) (hG : gramInv X T G) :
    ((restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T).det ≠ 0 := fun h0 => by
  have hd := congr_arg Matrix.det (g1 X T G hG)
  rw [det_mul, det_one, h0, mul_zero] at hd; exact zero_ne_one hd

lemma gEq {n p : ℕ} (X : Mat n p)
    (T : Idx p) (G : Mat p p) (hG : gramInv X T G) :
    G = pM T ((restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T)⁻¹ := by
  let A := (restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T
  have hd : IsUnit A.det := isUnit_iff_ne_zero.mpr (gdN X T G hG)
  have hblk : blk T G = A⁻¹ := by
    calc blk T G = blk T G * 1 := by simp
      _ = blk T G * (A * A⁻¹) := by rw [mul_nonsing_inv A hd]
      _ = (blk T G * A) * A⁻¹ := by rw [← Matrix.mul_assoc]
      _ = A⁻¹ := by rw [g1 X T G hG, one_mul]
  ext i j
  by_cases hi : i ∈ T
  · by_cases hj : j ∈ T
    · simp only [pM, hi, hj, ↓reduceDIte]; exact congr_fun (congr_fun hblk ⟨i, hi⟩) ⟨j, hj⟩
    · simp only [pM, hi, hj, ↓reduceDIte]; exact hG.1 i j hj
  · simp only [pM, hi, ↓reduceDIte]; exact congr_fun (hG.2.1 i hi) j

lemma pGi {n p : ℕ} (X : Mat n p) (T : Idx p)
    (hd : ((restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T).det ≠ 0) :
    gramInv X T (pM T ((restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T)⁻¹) := by
  let A := (restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T
  refine ⟨fun i j hj => by by_cases hi : i ∈ T <;> simp [pM, hi, hj],
    fun i hi => funext fun j => by simp [pM, hi], fun i j hj => ?_⟩
  by_cases hi : i ∈ T
  · have hij := congr_fun (congr_fun (nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hd)) ⟨i, hi⟩) ⟨j, hj⟩
    simp only [A, Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq, restrictedMatrix, transpose_apply] at hij ⊢
    change (pM T A⁻¹ * Xᵀ * X) i j = if i = j then 1 else 0
    simp only [Matrix.mul_apply, transpose_apply]
    calc ∑ r : Fin n, (∑ x : Fin p, pM T A⁻¹ i x * X r x) * X r j
        = ∑ x : Fin p, pM T A⁻¹ i x * ∑ r : Fin n, X r x * X r j := by
          simp only [sum_mul, mul_sum, mul_assoc]; exact sum_comm
      _ = ∑ x : ↥T, A⁻¹ ⟨i, hi⟩ x * ∑ r : Fin n, X r x.1 * X r j := by
          rw [sC T _ fun x hx => by simp [pM, hi, hx]]
          exact sum_congr rfl fun ⟨x, hx⟩ _ => by simp [pM, hi, hx]
      _ = if i = j then 1 else 0 := hij
  · simp [Matrix.mul_apply, pM, hi, one_apply, show i ≠ j from fun h => hi (h ▸ hj)]

lemma pPr {n p : ℕ} (X : Mat n p)
    (b : V p) (T : Idx p) (z : V n) :
    predict X (pM T ((restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T)⁻¹) b z =
      leastSquaresEstimator n p X b T z := by
  let A := (restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T
  ext i
  by_cases hi : i ∈ T
  · simp only [predict, leastSquaresEstimator, leastSquaresCoefficient, hi, ↓reduceDIte,
      mulVec, dotProduct, Matrix.mul_apply, transpose_apply, pM, restrictedMatrix]
    calc ∑ r : Fin n, (∑ x : Fin p, (if hx : x ∈ T then A⁻¹ ⟨i, hi⟩ ⟨x, hx⟩ else 0) * X r x) *
            ((X.mulVec b + z) r)
        = ∑ x : Fin p, (if hx : x ∈ T then A⁻¹ ⟨i, hi⟩ ⟨x, hx⟩ else 0) *
            ∑ r : Fin n, X r x * ((X.mulVec b + z) r) := by
          simp only [sum_mul, mul_sum, mul_assoc]; exact sum_comm
      _ = ∑ x : ↥T, A⁻¹ ⟨i, hi⟩ x * ∑ r : Fin n, X r x.1 * ((X.mulVec b + z) r) := by
          rw [sC T _ fun x hx => by simp [hx]]
          exact sum_congr rfl fun ⟨x, hx⟩ _ => by simp [hx]
  · simp [predict, leastSquaresEstimator, hi, mulVec, dotProduct, Matrix.mul_apply, pM]

lemma nEq (n : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) : noise n σ = noiseMeasure n σ := by
  unfold noise noiseMeasure; congr 1; funext _
  apply congr_arg (gaussianReal 0); apply NNReal.eq
  simp [Real.coe_toNNReal σ hσ, Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)]

lemma idG (σ : ℝ) : Integrable (fun x : ℝ => x) (g0 σ) :=
  memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)

lemma sqG (σ : ℝ) : Integrable (fun x : ℝ => x ^ 2) (g0 σ) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp (memLp_id_gaussianReal 2)

lemma ePi {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (i : Fin n) (g : ℝ → ℝ) (hg : AEStronglyMeasurable g μ) :
    ∫ z : V n, g (z i) ∂(Measure.pi fun _ => μ) = ∫ x : ℝ, g x ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin n => μ) i
  calc _ = ∫ x : ℝ, g x ∂((Measure.pi fun _ => μ).map (Function.eval i)) :=
          (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm
    _ = _ := by rw [hmp.map_eq]

lemma iEp {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (i : Fin n) (g : ℝ → ℝ) (hg : Integrable g μ) :
    Integrable (fun z : V n => g (z i)) (Measure.pi fun _ => μ) := by
  have hmp := measurePreserving_eval (fun _ : Fin n => μ) i
  exact (integrable_map_measure (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)
    hmp.measurable.aemeasurable).mp (by rw [hmp.map_eq]; exact hg)

lemma isG (σ : ℝ) (hσ : 0 ≤ σ) :
    ∫ x : ℝ, x ^ 2 ∂(g0 σ) = σ ^ 2 := by
  have hv : variance id (g0 σ) = (σ.toNNReal ^ 2 : ℝ) := by
    rw [variance_id_gaussianReal]; simp [NNReal.coe_pow]
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  have hm : ∫ x : ℝ, x ∂(g0 σ) = 0 := integral_id_gaussianReal
  simpa [hm, Real.coe_toNNReal σ hσ, max_eq_left hσ] using hv

lemma imI {n : ℕ} (σ : ℝ) (r s : Fin n) :
    Integrable (fun z : V n => z r * z s) (noise n σ) := by
  unfold noise
  have h1 := iEp (g0 σ) r (fun x : ℝ => x ^ 2) (sqG σ)
  have h2 := iEp (g0 σ) s (fun x : ℝ => x ^ 2) (sqG σ)
  refine ((h1.add h2).div_const 2).mono' ((continuous_apply r).mul (continuous_apply s)).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
      nlinarith [sq_nonneg (|z r| - |z s|), sq_abs (z r), sq_abs (z s)])

lemma imN {n : ℕ} (σ : ℝ) (hσ : 0 ≤ σ) (r s : Fin n) :
    ∫ z : V n, z r * z s ∂(noise n σ) = if r = s then σ ^ 2 else 0 := by
  unfold noise
  by_cases hrs : r = s
  · subst hrs; simp only [↓reduceIte]
    rw [show (fun z : V n => z r * z r) = fun z => (z r) ^ 2 by ext z; ring,
        ePi _ r (fun x : ℝ => x ^ 2) (continuous_pow 2).aestronglyMeasurable]
    exact isG σ hσ
  · simp only [hrs, ↓reduceIte]
    have hprod : (fun z : V n => z r * z s) =
        fun z => ∏ i : Fin n, if i = r then z i else if i = s then z i else 1 := by
      ext z
      rw [← mul_prod_erase _ _ (mem_univ r),
          ← mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hrs, mem_univ s⟩)]
      simp only [↓reduceIte, Ne.symm hrs]
      rw [prod_eq_one fun i hi => by
        have h1 := (mem_erase.mp hi).1
        have h2 := (mem_erase.mp (mem_erase.mp hi).2).1
        simp [h1, h2], mul_one]
    rw [hprod, integral_fintype_prod_eq_prod (f := fun (i : Fin n) (x : ℝ) => if i = r then x else if i = s then x else 1)]
    exact prod_eq_zero (mem_univ r) (by simp [integral_id_gaussianReal])

lemma iqN {n p : ℕ} (M : Matrix (Fin p) (Fin n) ℝ) (σ : ℝ) (hσ : 0 ≤ σ) :
    ∫ z : V n, e2 (M.mulVec z) ∂(noise n σ) = σ ^ 2 * (M * Mᵀ).trace := by
  have heq : (fun z : V n => e2 (M.mulVec z)) =
      fun z => ∑ i : Fin p, ∑ r : Fin n, ∑ s : Fin n, (M i r * M i s) * (z r * z s) := by
    ext z; unfold e2 dotProduct; refine sum_congr rfl fun i _ => ?_
    simp only [mulVec, dotProduct, sum_mul, mul_sum]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
  rw [heq, iS _ _ _ fun i _ => iF _ _ _ fun r _ =>
    iF _ _ _ fun s _ => (imI σ r s).const_mul _]
  have hr : ∀ i, ∫ z, ∑ r, ∑ s, (M i r * M i s) * (z r * z s) ∂noise n σ =
      σ ^ 2 * ∑ r, M i r * M i r := fun i => by
    rw [iS _ _ _ fun r _ => iF _ _ _ fun s _ => (imI σ r s).const_mul _]
    have hi : ∀ r, ∫ z, ∑ s, (M i r * M i s) * (z r * z s) ∂noise n σ = σ ^ 2 * (M i r * M i r) := fun r => by
      rw [iS _ _ _ fun s _ => (imI σ r s).const_mul _]
      simp [integral_const_mul, imN σ hσ r, mul_comm]
    simp_rw [hi, ← mul_sum]
  simp_rw [hr, ← mul_sum]
  simp [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]

lemma ilN {n p : ℕ} (v : V p) (M : Matrix (Fin p) (Fin n) ℝ) (σ : ℝ) :
    ∫ z : V n, v ⬝ᵥ M.mulVec z ∂(noise n σ) = 0 := by
  have heq : (fun z : V n => v ⬝ᵥ M.mulVec z) = fun z => ∑ i : Fin p, ∑ r : Fin n, (v i * M i r) * z r := by
    ext z; unfold dotProduct; refine sum_congr rfl fun i _ => ?_
    simp only [mulVec, dotProduct, mul_sum]; exact sum_congr rfl fun r _ => by ring
  have hint : ∀ r, Integrable (fun z : V n => z r) (noise n σ) := fun r =>
    iEp _ r (fun x : ℝ => x) (idG σ)
  have hmean : ∀ r, ∫ z : V n, z r ∂(noise n σ) = 0 := fun r => by
    unfold noise; rw [ePi _ r (fun x : ℝ => x) continuous_id.aestronglyMeasurable]
    exact integral_id_gaussianReal
  rw [heq, iS _ _ _ fun i _ => iF _ _ _ fun r _ => (hint r).const_mul _]
  refine sum_eq_zero fun i _ => ?_
  rw [iS _ _ _ fun r _ => (hint r).const_mul _]
  exact sum_eq_zero fun r _ => by rw [integral_const_mul, hmean r, mul_zero]

lemma rDc {n p : ℕ} (X : Mat n p)
    (b : V p) (T : Idx p) (σ : ℝ) (hσ : 0 ≤ σ)
    (hd : ((restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T).det ≠ 0) :
    let A := (restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T
    let G := pM T A⁻¹
    risk X G b (cut b T) σ = e2 ((G * Xᵀ).mulVec (X.mulVec (cut b Tᶜ))) + σ ^ 2 * A⁻¹.trace ∧
    risk X G b b σ = (∑ i ∈ Tᶜ, b i ^ 2) + e2 ((G * Xᵀ).mulVec (X.mulVec (cut b Tᶜ))) + σ ^ 2 * A⁻¹.trace := by
  intro A G
  haveI : IsProbabilityMeasure (noise n σ) := by unfold noise; infer_instance
  have hG := pGi X T hd
  have hbi : ∀ z, predict X G b z - cut b T =
      (G * Xᵀ).mulVec (X.mulVec (cut b Tᶜ)) + (G * Xᵀ).mulVec z := fun z => by
    have hsp : b = cut b T + cut b Tᶜ := by ext i; by_cases hi : i ∈ T <;> simp [cut, hi]
    have hrec : (G * Xᵀ).mulVec (X.mulVec (cut b T)) = cut b T := by
      rw [mulVec_mulVec]; ext i; simp only [mulVec, dotProduct, cut]
      rw [show ∑ j : Fin p, (G * Xᵀ * X) i j * (if j ∈ T then b j else 0) =
        ∑ j : Fin p, (1 : Mat p p) i j * (if j ∈ T then b j else 0) from
        sum_congr rfl fun j _ => by
          by_cases hj : j ∈ T
          · simp only [hj, ↓reduceIte]; congr 1
            simpa only [G, Matrix.mul_apply, transpose_apply, Matrix.one_apply] using hG.2.2 i j hj
          · simp [hj]]
      simp [Matrix.one_apply]
    unfold predict
    have hsplit : X.mulVec b = X.mulVec (cut b T) + X.mulVec (cut b Tᶜ) := by
      rw [← mulVec_add, ← hsp]
    rw [hsplit, mulVec_add, mulVec_add, hrec]; abel
  have htr : ((G * Xᵀ) * (G * Xᵀ)ᵀ).trace = A⁻¹.trace := by
    have hAt : Aᵀ = A := by simp [A, transpose_mul]
    have hAs : A⁻¹ᵀ = A⁻¹ := by
      have ht := congr_arg Matrix.transpose (nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hd))
      rw [transpose_mul, hAt, transpose_one] at ht
      exact (Matrix.inv_eq_right_inv ht).symm
    have hM : (G * Xᵀ) * (G * Xᵀ)ᵀ = pM T A⁻¹ := by
      ext i j; by_cases hi : i ∈ T
      · by_cases hj : j ∈ T
        · simp only [G, pM, hi, hj, ↓reduceDIte, Matrix.mul_apply, transpose_apply]
          have hst : ∀ r : Fin n,
              (∑ x : Fin p, (if hx : x ∈ T then A⁻¹ ⟨i, hi⟩ ⟨x, hx⟩ else 0) * X r x) *
              (∑ y : Fin p, (if hy : y ∈ T then A⁻¹ ⟨j, hj⟩ ⟨y, hy⟩ else 0) * X r y) =
              ∑ x : ↥T, ∑ y : ↥T,
                A⁻¹ ⟨i, hi⟩ x * (X r x.1 * X r y.1) * A⁻¹ ⟨j, hj⟩ y := fun r => by
            rw [sC T (fun x => (if hx : x ∈ T then A⁻¹ ⟨i, hi⟩ ⟨x, hx⟩ else 0) * X r x) fun x hx => by simp [hx]]
            rw [sC T (fun y => (if hy : y ∈ T then A⁻¹ ⟨j, hj⟩ ⟨y, hy⟩ else 0) * X r y) fun y hy => by simp [hy]]
            simp only [sum_mul, mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun ⟨x, hx⟩ _ => sum_congr rfl fun ⟨y, hy⟩ _ => by
              simp [hx, hy]; ring
          simp_rw [hst]
          calc ∑ r, ∑ x, ∑ y, A⁻¹ ⟨i, hi⟩ x * (X r x.1 * X r y.1) * A⁻¹ ⟨j, hj⟩ y
              = ∑ x, ∑ y, A⁻¹ ⟨i, hi⟩ x * A x y * A⁻¹ y ⟨j, hj⟩ := by
                rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
                rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
                have hsym : A⁻¹ ⟨j, hj⟩ y = A⁻¹ y ⟨j, hj⟩ := congr_fun (congr_fun hAs y) ⟨j, hj⟩
                rw [hsym]; simp only [A, Matrix.mul_apply, transpose_apply, restrictedMatrix, mul_sum, sum_mul]
            _ = (A⁻¹ * A * A⁻¹) ⟨i, hi⟩ ⟨j, hj⟩ := by simp [Matrix.mul_apply, sum_mul]; exact sum_comm
            _ = A⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ := by rw [nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hd), one_mul]
        · simp [G, pM, hi, hj, Matrix.mul_apply]
      · simp [G, pM, hi, Matrix.mul_apply]
    rw [hM]; simp only [Matrix.trace, diag_apply]
    rw [sC T (fun i => pM T A⁻¹ i i) fun i hi => by simp [pM, hi]]
    exact sum_congr rfl fun ⟨i, hi⟩ _ => by simp [pM, hi]
  let bias := (G * Xᵀ).mulVec (X.mulVec (cut b Tᶜ))
  have hli : Integrable (fun z : V n => 2 * (bias ⬝ᵥ (G * Xᵀ).mulVec z)) (noise n σ) :=
    ((iF (noise n σ) univ (fun i z => ∑ r : Fin n, (bias i * (G * Xᵀ) i r) * z r) fun i _ =>
      iF (noise n σ) univ (fun r z => (bias i * (G * Xᵀ) i r) * z r) fun r _ =>
        (iEp (g0 σ) r (fun x : ℝ => x) (idG σ)).const_mul
          (bias i * (G * Xᵀ) i r)).const_mul 2).congr
      (Eventually.of_forall fun z => by simp [dotProduct, mulVec, mul_sum, mul_assoc])
  have hqi : Integrable (fun z : V n => e2 ((G * Xᵀ).mulVec z)) (noise n σ) :=
    (iF (noise n σ) univ (fun i z => ∑ r : Fin n, ∑ s : Fin n, ((G * Xᵀ) i r * (G * Xᵀ) i s) * (z r * z s)) fun i _ =>
      iF (noise n σ) univ (fun r z => ∑ s : Fin n, ((G * Xᵀ) i r * (G * Xᵀ) i s) * (z r * z s)) fun r _ =>
        iF (noise n σ) univ (fun s z => ((G * Xᵀ) i r * (G * Xᵀ) i s) * (z r * z s)) fun s _ =>
          (imI σ r s).const_mul _).congr
      (Eventually.of_forall fun z => by
        unfold e2 dotProduct; refine sum_congr rfl fun i _ => ?_
        simp only [mulVec, dotProduct, sum_mul, mul_sum]
        exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring)
  have hexp : (fun z => e2 (predict X G b z - cut b T)) =
      fun z => e2 bias + 2 * (bias ⬝ᵥ (G * Xᵀ).mulVec z) + e2 ((G * Xᵀ).mulVec z) := by
    ext z; rw [hbi z]; unfold e2
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm ((G * Xᵀ).mulVec z) bias]; ring
  have h1 : risk X G b (cut b T) σ = e2 bias + σ ^ 2 * A⁻¹.trace := by
    unfold risk; rw [hexp]
    have hci : Integrable (fun _ : V n => e2 bias) (noise n σ) := integrable_const _
    have h12 : ∫ z : V n, (e2 bias + 2 * (bias ⬝ᵥ (G * Xᵀ).mulVec z)) + e2 ((G * Xᵀ).mulVec z) ∂(noise n σ) =
        ∫ z : V n, (e2 bias + 2 * (bias ⬝ᵥ (G * Xᵀ).mulVec z)) ∂(noise n σ) +
        ∫ z : V n, e2 ((G * Xᵀ).mulVec z) ∂(noise n σ) :=
      integral_add (hci.add hli) hqi
    rw [h12, integral_add hci hli, integral_const, probReal_univ, one_smul,
      integral_const_mul, ilN bias (G * Xᵀ) σ, mul_zero, add_zero,
      iqN (G * Xᵀ) σ hσ, htr]
  refine ⟨h1, ?_⟩
  have horth : ∀ z, e2 (predict X G b z - b) = (∑ i ∈ Tᶜ, b i ^ 2) + e2 (predict X G b z - cut b T) := fun z => by
    have hs : ∀ i, i ∉ T → predict X G b z i = 0 := fun i hi => by simp [predict, mulVec, dotProduct, Matrix.mul_apply, G, pM, hi]
    unfold e2 dotProduct
    simp only [Pi.sub_apply]
    rw [← sum_add_sum_compl T, ← sum_add_sum_compl T
      (fun i => (predict X G b z i - cut b T i) * (predict X G b z i - cut b T i))]
    have ha : ∑ i ∈ T, (predict X G b z i - b i) * (predict X G b z i - b i) =
        ∑ i ∈ T, (predict X G b z i - cut b T i) * (predict X G b z i - cut b T i) :=
      sum_congr rfl fun i hi => by simp [cut, hi]
    have hb : ∑ i ∈ Tᶜ, (predict X G b z i - b i) * (predict X G b z i - b i) = ∑ i ∈ Tᶜ, b i ^ 2 :=
      sum_congr rfl fun i hi => by simp [hs i (mem_compl.mp hi), sq]
    have hc : ∑ i ∈ Tᶜ, (predict X G b z i - cut b T i) * (predict X G b z i - cut b T i) = 0 :=
      sum_eq_zero fun i hi => by simp [hs i (mem_compl.mp hi), cut, mem_compl.mp hi]
    rw [ha, hb, hc, add_zero, add_comm]
  unfold risk; simp_rw [horth]
  have hall : Integrable (fun z => e2 (predict X G b z - cut b T)) (noise n σ) := by
    rw [hexp]; exact ((integrable_const _).add hli).add hqi
  rw [integral_add (integrable_const _) hall, integral_const, probReal_univ, one_smul]
  unfold risk at h1; linarith

lemma trG {n p : ℕ} (X : Mat n p) (T : Idx p)
    (hu : ∀ j : Fin p, ∑ i : Fin n, (X i j) ^ 2 = 1)
    (hd : ((restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T).det ≠ 0) :
    (T.card : ℝ) ≤ (((restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T)⁻¹).trace := by
  let XI := restrictedMatrix n p X T
  let A := XIᵀ * XI
  have hH : A.IsHermitian := by rw [IsHermitian]; simp [A, conjTranspose_eq_transpose_of_trivial, transpose_mul]
  let ev := hH.eigenvalues
  have hpos : ∀ i, 0 < ev i := fun i => by
    have hnn : 0 ≤ ev i := by
      have hdot : (hH.eigenvectorBasis i) ⬝ᵥ A.mulVec (hH.eigenvectorBasis i) =
          (XI.mulVec (hH.eigenvectorBasis i)) ⬝ᵥ (XI.mulVec (hH.eigenvectorBasis i)) := by
        calc _ = (hH.eigenvectorBasis i) ⬝ᵥ XIᵀ.mulVec (XI.mulVec (hH.eigenvectorBasis i)) := by rw [mulVec_mulVec]
          _ = _ := by rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
      have hnorm : (hH.eigenvectorBasis i) ⬝ᵥ (hH.eigenvectorBasis i) = 1 := by
        have hsq := congr_arg (· ^ 2) (hH.eigenvectorBasis.orthonormal.1 i)
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
        simpa [dotProduct, sq] using hsq
      have hsq_nn : 0 ≤ (XI.mulVec (hH.eigenvectorBasis i)) ⬝ᵥ (XI.mulVec (hH.eigenvectorBasis i)) :=
        sum_nonneg fun _ _ => mul_self_nonneg _
      rw [← hdot, hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hsq_nn
      exact hsq_nn
    exact lt_of_le_of_ne hnn fun h0 => hd (hH.det_eq_prod_eigenvalues ▸ prod_eq_zero (mem_univ i) h0.symm)
  have htrA : ∑ i, ev i = (T.card : ℝ) := by
    have htr := hH.trace_eq_sum_eigenvalues
    simp only [ev, RCLike.ofReal_real_eq_id, id_eq] at htr ⊢
    rw [← htr]
    simp [Matrix.trace, diag_apply, A, Matrix.mul_apply, transpose_apply, XI, restrictedMatrix,
      fun j : ↥T => show ∑ r : Fin n, X r j.1 * X r j.1 = 1 by simpa [sq] using hu j.1]
  have htrI : A⁻¹.trace = ∑ i, (ev i)⁻¹ := by
    let U : Matrix _ _ ℝ := hH.eigenvectorUnitary.val
    have hU1 : star U * U = 1 := hH.eigenvectorUnitary.prop.1
    have hU2 : U * star U = 1 := hH.eigenvectorUnitary.prop.2
    have hsp : A = U * diagonal ev * star U := by
      have := hH.spectral_theorem
      simpa [U, ev, RCLike.ofReal_real_eq_id, id_eq, conjTranspose_eq_transpose_of_trivial] using this
    have hAi : A⁻¹ = U * diagonal (fun i => (ev i)⁻¹) * star U := Matrix.inv_eq_right_inv <| by
      calc A * (U * diagonal (fun i => (ev i)⁻¹) * star U)
          = U * diagonal ev * (star U * U) * diagonal (fun i => (ev i)⁻¹) * star U := by
              rw [hsp]; simp only [Matrix.mul_assoc]
        _ = U * (diagonal ev * diagonal (fun i => (ev i)⁻¹)) * star U := by
              rw [hU1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by
              have h1 : diagonal (fun i => ev i * (ev i)⁻¹) = (1 : Matrix _ _ ℝ) := by
                ext i j; simp only [diagonal_apply, Matrix.one_apply]
                by_cases h : i = j
                · subst h; simp [(hpos i).ne']
                · simp [h]
              rw [diagonal_mul_diagonal, h1, Matrix.mul_one, hU2]
    rw [hAi, trace_mul_cycle, hU1, one_mul, trace_diagonal]
  rw [htrI]
  by_cases hT0 : T.card = 0
  · simp [hT0]; exact sum_nonneg fun i _ => inv_nonneg.mpr (hpos i).le
  · have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT0
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset ↥T)
      (fun i => Real.sqrt (ev i)) (fun i => (Real.sqrt (ev i))⁻¹)
    simp only [fun i => mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos i)).ne', sum_const, card_univ,
      Fintype.card_coe, nsmul_eq_mul, mul_one, fun i => Real.sq_sqrt (hpos i).le,
      fun i => show ((Real.sqrt (ev i))⁻¹) ^ 2 = (ev i)⁻¹ by rw [inv_pow, Real.sq_sqrt (hpos i).le]] at hcs
    rw [htrA] at hcs; nlinarith

lemma iLp {p : ℕ} (b : V p) (σ : ℝ) :
    IsLeast (Set.range fun I : Idx p => (∑ i ∈ Iᶜ, b i ^ 2) + (I.card : ℝ) * σ ^ 2) (proxy b σ) := by
  classical
  let F : Idx p := univ.filter fun i => σ ^ 2 ≤ b i ^ 2
  refine ⟨⟨F, ?_⟩, ?_⟩
  · unfold proxy; rw [← sum_add_sum_compl F]
    have ha : ∑ i ∈ F, min (b i ^ 2) (σ ^ 2) = (F.card : ℝ) * σ ^ 2 := by
      have h := sum_congr rfl fun i (hi : i ∈ F) => min_eq_right (mem_filter.mp hi).2
      rw [h, sum_const, nsmul_eq_mul]
    have hb : ∑ i ∈ Fᶜ, min (b i ^ 2) (σ ^ 2) = ∑ i ∈ Fᶜ, b i ^ 2 :=
      sum_congr rfl fun i hi => min_eq_left (le_of_not_ge fun hge => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i, hge⟩))
    rw [ha, hb, add_comm]
  · rintro _ ⟨I, rfl⟩; unfold proxy; rw [← sum_add_sum_compl I]
    have h1 : ∑ i ∈ I, min (b i ^ 2) (σ ^ 2) ≤ (I.card : ℝ) * σ ^ 2 :=
      (sum_le_sum fun i (_ : i ∈ I) => min_le_right (b i ^ 2) (σ ^ 2)).trans (by simp)
    have h2 : ∑ i ∈ Iᶜ, min (b i ^ 2) (σ ^ 2) ≤ ∑ i ∈ Iᶜ, b i ^ 2 :=
      sum_le_sum fun i _ => min_le_left _ _
    linarith

lemma sPq {p : ℕ} (b : V p) (σ : ℝ) (I : Idx p) :
    subsetProxy p b σ I = (∑ i ∈ Iᶜ, b i ^ 2) + (I.card : ℝ) * σ ^ 2 := by
  unfold subsetProxy; congr 1; rw [← sum_add_sum_compl I]
  rw [sum_eq_zero fun i hi => by simp [hi], zero_add]
  exact sum_congr rfl fun i hi => by simp [mem_compl.mp hi]

lemma dNr {n p S : ℕ} (X : Mat n p)
    (I : Idx p) (d : ℝ) (hIS : I.card ≤ S) (hrip : rip X S d) (hd : d < 1) :
    ((restrictedMatrix n p X I)ᵀ * restrictedMatrix n p X I).det ≠ 0 := fun hd0 => by
  let XI := restrictedMatrix n p X I
  let A := XIᵀ * XI
  have hni : ¬ Function.Injective A.mulVec := fun hi =>
    (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det A).mp (mulVec_injective_iff_isUnit.mp hi))) hd0
  unfold Function.Injective at hni; push Not at hni
  rcases hni with ⟨c1, c2, heq, hne⟩
  let c := c1 - c2; let v : V p := fun j => if hj : j ∈ I then c ⟨j, hj⟩ else 0
  have hXv : X.mulVec v = XI.mulVec c := by
    ext i; simp only [mulVec, dotProduct, v, XI, restrictedMatrix]
    rw [sC I _ fun j hj => by simp [hj]]; exact sum_congr rfl fun ⟨j, hj⟩ _ => by simp [hj]
  have hXv0 : e2 (X.mulVec v) = 0 := by
    rw [hXv]; unfold e2
    have hdot : XI.mulVec c ⬝ᵥ XI.mulVec c = c ⬝ᵥ A.mulVec c := by
      calc _ = XI.mulVec c ᵥ* XI ⬝ᵥ c := dotProduct_mulVec _ _ _
        _ = XIᵀ.mulVec (XI.mulVec c) ⬝ᵥ c := by rw [mulVec_transpose]
        _ = c ⬝ᵥ A.mulVec c := by rw [mulVec_mulVec, dotProduct_comm]
    rw [hdot, show A.mulVec c = 0 by simp [c, mulVec_sub, heq]]; simp
  have hlow := (hrip.2 v ⟨I, hIS, fun j hj => by simp [v, hj]⟩).1
  rw [hXv0] at hlow
  obtain ⟨⟨j0, hj0⟩, hjne⟩ : ∃ j, c j ≠ 0 := by by_contra h; push Not at h; exact sub_ne_zero.mpr hne (funext h)
  have hvp : 0 < e2 v := Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨j0, mem_univ j0, by simp [v, hj0, mul_self_pos.mpr hjne]⟩
  nlinarith

lemma rEq {n p S : ℕ} (X : Mat n p)
    (hu : ∀ j : Fin p, ∑ i : Fin n, (X i j) ^ 2 = 1) (hS : 1 ≤ S) (hp : 1 ≤ p) :
    delta X S (restrictedIsometryConstant n p X S) := by
  let S1 := {d : ℝ | rip X S d}
  have hS12 : S1 = {d : ℝ | ∀ (T : Idx p), T.card ≤ S → ∀ c : ↥T → ℝ,
      (1 - d) * squaredNorm c ≤ squaredNorm ((restrictedMatrix n p X T).mulVec c) ∧
      squaredNorm ((restrictedMatrix n p X T).mulVec c) ≤ (1 + d) * squaredNorm c} := by
    ext d; constructor
    · rintro ⟨_, hd⟩ T hT c
      let v : V p := fun j => if hj : j ∈ T then c ⟨j, hj⟩ else 0
      have hr := hd v ⟨T, hT, fun j hj => by simp [v, hj]⟩
      have h1 : e2 v = squaredNorm c := by
        unfold e2 squaredNorm dotProduct; rw [sC T _ fun j hj => by simp [v, hj]]
        exact sum_congr rfl fun ⟨j, hj⟩ _ => by simp [v, hj, sq]
      have hXv : X.mulVec v = (restrictedMatrix n p X T).mulVec c := by
        ext i; simp only [mulVec, dotProduct, v, restrictedMatrix]
        rw [sC T _ fun j hj => by simp [hj]]; exact sum_congr rfl fun ⟨j, hj⟩ _ => by simp [hj]
      have h2 : e2 (X.mulVec v) = squaredNorm ((restrictedMatrix n p X T).mulVec c) := by
        rw [hXv]; unfold e2 squaredNorm dotProduct; exact sum_congr rfl fun _ _ => by simp [sq]
      rwa [h1, h2] at hr
    · intro hd
      have hd0 : 0 ≤ d := by
        let j0 : Fin p := ⟨0, hp⟩
        have h := (hd {j0} (by simp; omega) fun _ => 1).1
        have h1 : squaredNorm (fun _ : {j : Fin p // j ∈ ({j0} : Idx p)} => (1 : ℝ)) = 1 := by simp [squaredNorm]
        have h2 : squaredNorm ((restrictedMatrix n p X {j0}).mulVec fun _ => 1) = 1 := by
          unfold squaredNorm; simp_rw [show ∀ i : Fin n, ((restrictedMatrix n p X {j0}).mulVec fun _ => 1) i ^ 2 = (X i j0) ^ 2 from
            fun i => by simp [mulVec, dotProduct, restrictedMatrix]]; exact hu j0
        rw [h1, h2] at h; linarith
      refine ⟨hd0, fun v ⟨T, hT, hv⟩ => ?_⟩
      let c : ↥T → ℝ := fun j => v j.1
      have hr := hd T hT c
      have h1 : e2 v = squaredNorm c := by
        unfold e2 squaredNorm dotProduct; rw [sC T _ fun j hj => by rw [hv j hj, mul_zero]]
        exact sum_congr rfl fun _ _ => by simp [c, sq]
      have hXv : X.mulVec v = (restrictedMatrix n p X T).mulVec c := by
        ext i; simp only [mulVec, dotProduct, restrictedMatrix, c]
        rw [sC T _ fun j hj => by rw [hv j hj, mul_zero]]
      have h2 : e2 (X.mulVec v) = squaredNorm ((restrictedMatrix n p X T).mulVec c) := by
        rw [hXv]; unfold e2 squaredNorm dotProduct; exact sum_congr rfl fun _ _ => by simp [sq]
      rwa [h1, h2]
  have hne : S1.Nonempty := ⟨(S : ℝ), Nat.cast_nonneg S, fun v ⟨T, hT, hv⟩ => by
    have hvnn := e2_nn v
    have hXvnn := e2_nn (X.mulVec v)
    refine ⟨by nlinarith [show (1 : ℝ) ≤ (S : ℝ) by exact_mod_cast hS], ?_⟩
    unfold e2 dotProduct
    have hsum : ∑ i : Fin n, X.mulVec v i * X.mulVec v i ≤
        (∑ j ∈ T, ∑ i : Fin n, (X i j) ^ 2) * ∑ j ∈ T, (v j) ^ 2 := by
      calc _ ≤ ∑ i : Fin n, (∑ j ∈ T, (X i j) ^ 2) * ∑ j ∈ T, (v j) ^ 2 := sum_le_sum fun i _ => by
              rw [show X.mulVec v i = ∑ j ∈ T, X i j * v j from
                (sum_subset (subset_univ T) fun j _ hj => by rw [hv j hj, mul_zero]).symm, ← sq]
              exact sum_mul_sq_le_sq_mul_sq T _ _
        _ = (∑ i : Fin n, ∑ j ∈ T, (X i j) ^ 2) * ∑ j ∈ T, (v j) ^ 2 := by rw [← sum_mul]
        _ = _ := by rw [sum_comm]
    rw [show ∑ j ∈ T, ∑ i : Fin n, (X i j) ^ 2 = (T.card : ℝ) by simp [hu],
        show ∑ j ∈ T, (v j) ^ 2 = ∑ j : Fin p, v j * v j by
          rw [sum_subset (subset_univ T) fun j _ hj => by rw [hv j hj]; simp]
          exact sum_congr rfl fun _ _ => by simp [sq]] at hsum
    have hTS : (T.card : ℝ) ≤ (S : ℝ) := by exact_mod_cast hT
    have hnn : 0 ≤ ∑ j : Fin p, v j * v j := sum_nonneg fun _ _ => mul_self_nonneg _
    nlinarith⟩
  have hbdd : BddBelow S1 := ⟨0, fun _ hd => hd.1⟩
  have hcl : IsClosed S1 := by
    rw [show S1 = {d : ℝ | 0 ≤ d} ∩ ⋂ v : V p, ⋂ (_ : sparse v S),
      {d : ℝ | (1 - d) * e2 v ≤ e2 (X.mulVec v) ∧ e2 (X.mulVec v) ≤ (1 + d) * e2 v} by ext d; simp [S1, rip]]
    refine (isClosed_le continuous_const continuous_id).inter (isClosed_iInter fun v => isClosed_iInter fun _ => ?_)
    exact (isClosed_le ((continuous_const.sub continuous_id).mul continuous_const) continuous_const).inter
      (isClosed_le continuous_const ((continuous_const.add continuous_id).mul continuous_const))
  have hl : IsLeast S1 (sInf S1) := ⟨hcl.csInf_mem hne hbdd, fun d hd => csInf_le hbdd hd⟩
  have hseq : sInf S1 = restrictedIsometryConstant n p X S := by
    unfold restrictedIsometryConstant; congr 1
  rwa [hseq] at hl

lemma sRq {n p : ℕ} (X : Mat n p) (b : V p)
    (σ : ℝ) (hσ : 0 ≤ σ) (I : Idx p) :
    subsetRisk n p X b σ I =
      risk X (pM I ((restrictedMatrix n p X I)ᵀ * restrictedMatrix n p X I)⁻¹) b b σ := by
  unfold subsetRisk risk; rw [nEq n σ hσ]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only; rw [pPr]; unfold vectorErrorSq e2 dotProduct
  exact sum_congr rfl fun _ _ => by simp [sq]

theorem solution : Audit.A10232.claim_20 ↔ Audit.A10232s20.claim_1 := by
  constructor
  · intro h n p S X b σ hσ hu hδS
    have hu' : unitCols X := fun j => by simpa [e2, dotProduct, Matrix.col, sq] using hu j
    have hdO : ∀ I : Idx p, I.card ≤ S →
        ((restrictedMatrix n p X I)ᵀ * restrictedMatrix n p X I).det ≠ 0 := fun I hIS => by
      by_cases hI0 : I.card = 0
      · have hIe := card_eq_zero.mp hI0; subst hIe
        simp [det_eq_one_of_card_eq_zero]
      · have hp1 : 1 ≤ p := le_trans (Nat.pos_of_ne_zero hI0) (by simpa using card_le_univ I)
        exact dNr X I _ hIS (rEq X hu (le_trans (Nat.pos_of_ne_zero hI0) hIS) hp1).1 hδS
    have h1 : ∀ I : Idx p, I.card ≤ S →
        (∫ z, vectorErrorSq (leastSquaresEstimator n p X b I z) (truncateVector p b I) ∂noiseMeasure n σ) ≥
          ((I.card : ℝ) * σ ^ 2) / (1 + restrictedIsometryConstant n p X I.card) := fun I hIS => by
      by_cases hI0 : I.card = 0
      · rw [hI0]; simp only [Nat.cast_zero, zero_mul, zero_div]
        exact integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _
      · have hp1 : 1 ≤ p := le_trans (Nat.pos_of_ne_zero hI0) (by simpa using card_le_univ I)
        have hres := (h X b I _ σ hu' hσ.le (pGi X I (hdO I hIS))).1 _ (rEq X hu (Nat.pos_of_ne_zero hI0) hp1)
        have heq : (∫ z, vectorErrorSq (leastSquaresEstimator n p X b I z) (truncateVector p b I) ∂noiseMeasure n σ) =
            risk X (pM I ((restrictedMatrix n p X I)ᵀ * restrictedMatrix n p X I)⁻¹) b (cut b I) σ := by
          unfold risk; rw [nEq n σ hσ.le]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only; rw [pPr]; unfold vectorErrorSq e2 dotProduct
          exact sum_congr rfl fun _ _ => by simp [cut, truncateVector, sq]
        rw [heq]; linarith [show 1 / (1 + restrictedIsometryConstant n p X I.card) * (I.card : ℝ) * σ ^ 2 =
          (I.card : ℝ) * σ ^ 2 / (1 + restrictedIsometryConstant n p X I.card) by ring]
    have h2 : ∀ I : Idx p, I.card ≤ S → subsetRisk n p X b σ I ≥ 1 / 2 * subsetProxy p b σ I := fun I hIS => by
      by_cases hI0 : I.card = 0
      · have hIe := card_eq_zero.mp hI0; subst hIe
        have hdet : ((restrictedMatrix n p X ∅)ᵀ * restrictedMatrix n p X ∅).det ≠ 0 := by
          simp [det_eq_one_of_card_eq_zero]
        rw [sRq X b σ hσ.le ∅, (rDc X b ∅ σ hσ.le hdet).2, sPq]
        have htr0 : (((restrictedMatrix n p X ∅)ᵀ * restrictedMatrix n p X ∅)⁻¹).trace = 0 := by simp [Matrix.trace]
        have hbn := e2_nn ((pM (∅ : Idx p) (((restrictedMatrix n p X ∅)ᵀ * restrictedMatrix n p X ∅)⁻¹) * Xᵀ).mulVec (X.mulVec (cut b ∅ᶜ)))
        have hsn : 0 ≤ ∑ i ∈ (∅ : Idx p)ᶜ, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        rw [htr0]; simp only [card_empty, Nat.cast_zero, zero_mul, mul_zero, add_zero]; linarith
      · have hp1 : 1 ≤ p := le_trans (Nat.pos_of_ne_zero hI0) (by simpa using card_le_univ I)
        have hres := (h X b I _ σ hu' hσ.le (pGi X I (hdO I hIS))).2.1 S _ hIS
          (rEq X hu (le_trans (Nat.pos_of_ne_zero hI0) hIS) hp1) hδS
        rwa [sRq X b σ hσ.le I, sPq]
    have hpeq : 1 / 2 * idealProxyMin p b σ = 1 / 2 * ∑ i : Fin p, min (b i ^ 2) (σ ^ 2) := by
      unfold idealProxyMin
      rw [show {x : ℝ | ∃ I : Idx p, x = subsetProxy p b σ I} =
        Set.range (fun I : Idx p => (∑ i ∈ Iᶜ, b i ^ 2) + (I.card : ℝ) * σ ^ 2) by
        ext x; simp [sPq, eq_comm], (iLp b σ).csInf_eq]; rfl
    have h3 : idealRisk n p X b σ ≥ 1 / 2 * idealProxyMin p b σ := by
      rw [hpeq]
      let Is := optimalSubset n p X b σ
      change subsetRisk n p X b σ Is ≥ _
      by_cases hd : ((restrictedMatrix n p X Is)ᵀ * restrictedMatrix n p X Is).det ≠ 0
      · rw [sRq X b σ hσ.le Is, (rDc X b Is σ hσ.le hd).2]
        have htr := trG X Is hu hd
        have hbn := e2_nn ((pM Is (((restrictedMatrix n p X Is)ᵀ * restrictedMatrix n p X Is)⁻¹) * Xᵀ).mulVec (X.mulVec (cut b Isᶜ)))
        have hlb := (iLp b σ).2 ⟨Is, rfl⟩; unfold proxy at hlb
        have hnn : 0 ≤ ∑ i : Fin p, min (b i ^ 2) (σ ^ 2) := sum_nonneg fun _ _ => le_min (sq_nonneg _) (sq_nonneg _)
        have := mul_le_mul_of_nonneg_left htr (sq_nonneg σ); linarith
      · push Not at hd
        have hi0 : ((restrictedMatrix n p X Is)ᵀ * restrictedMatrix n p X Is)⁻¹ = 0 :=
          nonsing_inv_apply_not_isUnit _ (by simpa [isUnit_iff_ne_zero] using hd)
        have he0 : ∀ z, leastSquaresEstimator n p X b Is z = 0 := fun z => by
          ext j; simp [leastSquaresEstimator, leastSquaresCoefficient, hi0]
        have hv0 : ∀ z : V n, vectorErrorSq (leastSquaresEstimator n p X b Is z) b = ∑ i : Fin p, b i ^ 2 :=
          fun z => by rw [he0 z]; simp [vectorErrorSq]
        unfold subsetRisk; simp_rw [hv0]; rw [integral_const]
        haveI : IsProbabilityMeasure (noiseMeasure n σ) := by unfold noiseMeasure; infer_instance
        rw [probReal_univ, one_smul]
        have hle := sum_le_sum fun i (_ : i ∈ univ) => min_le_left (b i ^ 2) (σ ^ 2)
        have hnn : 0 ≤ ∑ i : Fin p, min (b i ^ 2) (σ ^ 2) := sum_nonneg fun _ _ => le_min (sq_nonneg _) (sq_nonneg _)
        linarith
    exact ⟨h1, h2, h3, hpeq⟩
  · intro h n p X b T G σ hu hσ hG
    have husq : ∀ j : Fin p, ∑ i : Fin n, (X i j) ^ 2 = 1 := fun j => by simpa [e2, dotProduct, Matrix.col, sq] using hu j
    have hd := gdN X T G hG; have hGeq := gEq X T G hG
    have hdec := rDc X b T σ hσ hd; have htr := trG X T husq hd
    have hbn := e2_nn ((pM T (((restrictedMatrix n p X T)ᵀ * restrictedMatrix n p X T)⁻¹) * Xᵀ).mulVec (X.mulVec (cut b Tᶜ)))
    refine ⟨fun d hdel => ?_, fun S d hTS hdel hdlt => ?_, fun _ => ?_⟩
    · by_cases huse : 0 < σ ∧ d < 1 ∧ 0 < T.card
      · rcases huse with ⟨hσp, hdlt, hTp⟩
        have hp1 : 1 ≤ p := le_trans hTp (by simpa using card_le_univ T)
        have hdeq : restrictedIsometryConstant n p X T.card = d := (rEq X husq hTp hp1).unique hdel
        have hres := (h n p T.card X b σ hσp husq (by rwa [hdeq])).1 T le_rfl
        have heq : (∫ z, vectorErrorSq (leastSquaresEstimator n p X b T z) (truncateVector p b T) ∂noiseMeasure n σ) =
            risk X G b (cut b T) σ := by
          unfold risk; rw [nEq n σ hσ, hGeq]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only; rw [pPr]; unfold vectorErrorSq e2 dotProduct
          exact sum_congr rfl fun _ _ => by simp [cut, truncateVector, sq]
        rw [hdeq] at hres; rw [← heq]
        linarith [show 1 / (1 + d) * (T.card : ℝ) * σ ^ 2 = (T.card : ℝ) * σ ^ 2 / (1 + d) by ring]
      · rw [hGeq, hdec.1]
        have hf : 1 / (1 + d) ≤ 1 := (div_le_one (by linarith [hdel.1.1])).mpr (by linarith [hdel.1.1])
        nlinarith [hf, mul_nonneg (Nat.cast_nonneg T.card) (sq_nonneg σ), sq_nonneg σ]
    · by_cases huse : 0 < σ ∧ 0 < S ∧ 0 < p
      · rcases huse with ⟨hσp, hSp, hpp⟩
        have hdeq : restrictedIsometryConstant n p X S = d := (rEq X husq hSp hpp).unique hdel
        have hres := (h n p S X b σ hσp husq (by rwa [hdeq])).2.1 T hTS
        rwa [sRq X b σ hσ T, ← hGeq, sPq] at hres
      · rw [hGeq, hdec.2]
        have hsn : 0 ≤ ∑ i ∈ Tᶜ, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [sq_nonneg σ, mul_nonneg (Nat.cast_nonneg T.card) (sq_nonneg σ)]
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases (iLp b σ).1 with ⟨I, hI⟩; exact ⟨I, by dsimp only at hI ⊢; rw [hI]⟩
      · rintro _ ⟨I, rfl⟩; linarith [(iLp b σ).2 ⟨I, rfl⟩]
      · rw [hGeq, hdec.2]
        have hlb := (iLp b σ).2 ⟨T, rfl⟩
        have hnn : 0 ≤ proxy b σ := sum_nonneg fun _ _ => le_min (sq_nonneg _) (sq_nonneg _)
        nlinarith [sq_nonneg σ]

end Sub.S10232s20

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9432

open scoped BigOperators Matrix

-- Core definitions for Recht-Fazel-Parrilo (arXiv:0706.4138v1)

def frobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Aᵀ * B).trace

noncomputable def frobNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (frobInner A A)

noncomputable def vecNorm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ i, (v i) ^ 2)

noncomputable def opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup { r : ℝ | ∃ v : Fin n → ℝ, vecNorm v ≤ 1 ∧ r = vecNorm (A *ᵥ v) }

noncomputable def singVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℝ :=
  Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues j)

noncomputable def nuclearNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin n, singVal A j

def SatisfiesRIP {m n p : ℕ} (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] (Fin p → ℝ))
    (r : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ X : Matrix (Fin m) (Fin n) ℝ, X.rank ≤ r →
    (1 - δ) * frobNorm X ≤ vecNorm (𝒜 X) ∧ vecNorm (𝒜 X) ≤ (1 + δ) * frobNorm X

-- Basic vector & Frobenius helpers
private theorem vecNorm_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

private theorem vecNorm_sq {p : ℕ} (v : Fin p → ℝ) : (vecNorm v) ^ 2 = ∑ i, (v i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem vecNorm_sq_eq_dot {p : ℕ} (v : Fin p → ℝ) : (vecNorm v) ^ 2 = v ⬝ᵥ v := by
  rw [vecNorm_sq]; simp only [dotProduct, sq]

private theorem vecNorm_zero {p : ℕ} : vecNorm (0 : Fin p → ℝ) = 0 := by
  simp [vecNorm]

private theorem vecNorm_eq_zero {p : ℕ} {v : Fin p → ℝ} : vecNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : Fin p, (v i) ^ 2 = 0 := by rw [← vecNorm_sq, h]; norm_num
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hsq i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl; exact vecNorm_zero

private theorem vecNorm_smul {p : ℕ} (c : ℝ) (v : Fin p → ℝ) :
    vecNorm (c • v) = |c| * vecNorm v := by
  unfold vecNorm
  have h : ∑ i : Fin p, ((c • v) i) ^ 2 = c ^ 2 * ∑ i : Fin p, (v i) ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp [Pi.smul_apply]; ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem dotProduct_le_vecNorm {p : ℕ} (u v : Fin p → ℝ) :
    |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p)) u v
  have h1 : (u ⬝ᵥ v) ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [mul_pow, vecNorm_sq, vecNorm_sq]; simpa [dotProduct] using hcs
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))] at h2

private theorem vecNorm_add_le {p : ℕ} (u v : Fin p → ℝ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hsq : (vecNorm (u + v)) ^ 2 ≤ (vecNorm u + vecNorm v) ^ 2 := by
    rw [vecNorm_sq_eq_dot, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm v u, ← vecNorm_sq_eq_dot u, ← vecNorm_sq_eq_dot v]
    have hcs : u ⬝ᵥ v ≤ vecNorm u * vecNorm v := (abs_le.mp (dotProduct_le_vecNorm u v)).2
    nlinarith
  have h2 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_sq (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))] at h2

private theorem vecNorm_sub_ge {p : ℕ} (u v : Fin p → ℝ) :
    vecNorm u - vecNorm v ≤ vecNorm (u - v) := by
  have h := vecNorm_add_le (u - v) v
  rw [sub_add_cancel] at h; linarith

private theorem frobInner_eq_sum {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by
  unfold frobInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private theorem frobInner_comm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum, mul_comm]

private theorem frobInner_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

private theorem frobNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

private theorem frobNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (frobNorm A) ^ 2 = frobInner A A :=
  Real.sq_sqrt (frobInner_nonneg A)

private theorem frobNorm_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    frobNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : Fin m, ∑ j : Fin n, A i j * A i j = 0 := by
      rw [← frobInner_eq_sum, ← frobNorm_sq, h]; norm_num
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => mul_self_nonneg (A a b))).mp hsq i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_self_nonneg (A i b))).mp hi j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  · rintro rfl; simp [frobNorm, frobInner]

private theorem frobInner_add_left {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp only [frobInner, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

private theorem frobInner_add_right {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp only [frobInner, Matrix.mul_add, Matrix.trace_add]

private theorem frobInner_smul_left {m n : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private theorem frobInner_sum_left {m n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (∑ i ∈ s, f i) Y = ∑ i ∈ s, frobInner (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_left, ih]

private theorem vecMulVec_mulVec {m n : ℕ} (u : Fin m → ℝ) (v w : Fin n → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _; ring

private theorem vecMulVec_mul_vecMulVec {m n k : ℕ} (u : Fin m → ℝ) (v x : Fin n → ℝ)
    (y : Fin k → ℝ) :
    Matrix.vecMulVec u v * Matrix.vecMulVec x y = (v ⬝ᵥ x) • Matrix.vecMulVec u y := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, dotProduct, smul_eq_mul]
  calc ∑ t : Fin n, u i * v t * (x t * y j)
      = ∑ t : Fin n, v t * x t * (u i * y j) := by
          apply Finset.sum_congr rfl; intro t _; ring
    _ = (∑ t : Fin n, v t * x t) * (u i * y j) := by rw [← Finset.sum_mul]

private theorem frobInner_vecMulVec {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (Matrix.vecMulVec u v) Y = u ⬝ᵥ (Y *ᵥ v) := by
  rw [frobInner_eq_sum]
  simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

private theorem opNorm_bddAbove {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove { r : ℝ | ∃ v : Fin n → ℝ, vecNorm v ≤ 1 ∧ r = vecNorm (A *ᵥ v) } := by
  refine ⟨frobNorm A, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have hsq : (vecNorm (A *ᵥ v)) ^ 2 ≤ (frobNorm A) ^ 2 := by
    rw [vecNorm_sq, frobNorm_sq, frobInner_eq_sum]
    apply Finset.sum_le_sum; intro i _
    have hrow := dotProduct_le_vecNorm (fun j => A i j) v
    have h1 : (A *ᵥ v) i ^ 2 ≤ (vecNorm (fun j => A i j) * vecNorm v) ^ 2 := by
      have : |(A *ᵥ v) i| ≤ vecNorm (fun j => A i j) * vecNorm v := hrow
      nlinarith [sq_abs ((A *ᵥ v) i), abs_nonneg ((A *ᵥ v) i),
        mul_nonneg (vecNorm_nonneg (fun j => A i j)) (vecNorm_nonneg v)]
    have h2 : (vecNorm v) ^ 2 ≤ 1 := by nlinarith [vecNorm_nonneg v]
    have h3 : (vecNorm (fun j => A i j)) ^ 2 = ∑ j, A i j * A i j := by
      rw [vecNorm_sq]; apply Finset.sum_congr rfl; intro j _; ring
    rw [mul_pow, h3] at h1
    nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (A i j)]
  have h2 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_sq (frobNorm_nonneg _)] at h2

private theorem opNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ opNorm A := by
  unfold opNorm
  exact le_trans (vecNorm_nonneg (A *ᵥ 0))
    (le_csSup (opNorm_bddAbove A) ⟨0, by simp [vecNorm_zero], rfl⟩)

private theorem vecNorm_mulVec_le_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    vecNorm (A *ᵥ v) ≤ opNorm A * vecNorm v := by
  by_cases hv : vecNorm v = 0
  · have hv0 : v = 0 := vecNorm_eq_zero.mp hv
    subst hv0; simp [vecNorm_zero]
  · have hvpos : 0 < vecNorm v := lt_of_le_of_ne (vecNorm_nonneg v) (Ne.symm hv)
    let w : Fin n → ℝ := (vecNorm v)⁻¹ • v
    have hw : vecNorm w ≤ 1 := by
      rw [vecNorm_smul, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hv]
    have hle : vecNorm (A *ᵥ w) ≤ opNorm A := le_csSup (opNorm_bddAbove A) ⟨w, hw, rfl⟩
    have hscale : vecNorm (A *ᵥ w) = (vecNorm v)⁻¹ * vecNorm (A *ᵥ v) := by
      change vecNorm (A *ᵥ ((vecNorm v)⁻¹ • v)) = _
      rw [Matrix.mulVec_smul, vecNorm_smul, abs_of_pos (inv_pos.mpr hvpos)]
    rw [hscale] at hle
    have := mul_le_mul_of_nonneg_right hle hvpos.le
    rwa [mul_comm ((vecNorm v)⁻¹), mul_assoc, inv_mul_cancel₀ hv, mul_one] at this

private theorem opNorm_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) (ht : 0 ≤ t) :
    opNorm A ≤ t ↔ ∀ v : Fin n → ℝ, vecNorm (A *ᵥ v) ≤ t * vecNorm v := by
  constructor
  · intro h v
    exact le_trans (vecNorm_mulVec_le_opNorm A v) (mul_le_mul_of_nonneg_right h (vecNorm_nonneg v))
  · intro h
    unfold opNorm
    have hne : ({ r : ℝ | ∃ v : Fin n → ℝ, vecNorm v ≤ 1 ∧ r = vecNorm (A *ᵥ v) }).Nonempty :=
      ⟨0, 0, by simp [vecNorm_zero], by simp [vecNorm_zero]⟩
    apply csSup_le hne
    rintro r ⟨v, hv, rfl⟩
    exact le_trans (h v) (by nlinarith)

-- SVD spectral engine built on Aᴴ * A = Aᵀ * A
private theorem dotProduct_mulVec_self_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u v : Fin n → ℝ) :
    (A *ᵥ u) ⬝ᵥ (A *ᵥ v) = u ⬝ᵥ ((Aᴴ * A) *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _; ring

private theorem eig_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    0 ≤ (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues j := by
  have hH := Matrix.isHermitian_conjTranspose_mul_self A
  have heq := hH.eigenvalues_eq j
  have h1 : (⇑(hH.eigenvectorBasis j) : Fin n → ℝ) ⬝ᵥ ((Aᴴ * A) *ᵥ ⇑(hH.eigenvectorBasis j)) =
      (vecNorm (A *ᵥ ⇑(hH.eigenvectorBasis j))) ^ 2 := by
    rw [vecNorm_sq_eq_dot, dotProduct_mulVec_self_eq]
  rw [heq]
  simp only [star_trivial, RCLike.re_to_real]
  rw [h1]
  exact sq_nonneg _

private theorem singVal_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    0 ≤ singVal A j :=
  Real.sqrt_nonneg _

private theorem singVal_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    (singVal A j) ^ 2 = (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues j :=
  Real.sq_sqrt (eig_nonneg A j)

private noncomputable def rightSingVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : Fin n → ℝ :=
  ⇑((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis j)

private noncomputable def leftSingVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : Fin m → ℝ :=
  if singVal A j = 0 then 0 else (singVal A j)⁻¹ • (A *ᵥ rightSingVec A j)

private theorem rightSingVec_orthonormal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    rightSingVec A i ⬝ᵥ rightSingVec A j = if i = j then 1 else 0 := by
  have hH := Matrix.isHermitian_conjTranspose_mul_self A
  have ho := hH.eigenvectorBasis.orthonormal
  have hinner : @inner ℝ _ _ (hH.eigenvectorBasis j) (hH.eigenvectorBasis i) =
      rightSingVec A i ⬝ᵥ rightSingVec A j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [rightSingVec]
  rw [← hinner]
  by_cases h : i = j
  · subst h
    have hnorm := ho.1 i
    rw [if_pos rfl, real_inner_self_eq_norm_sq, hnorm, one_pow]
  · rw [if_neg h]; exact ho.2 (Ne.symm h)

private theorem mulVec_rightSingVec_dot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    (A *ᵥ rightSingVec A i) ⬝ᵥ (A *ᵥ rightSingVec A j) =
      if i = j then (singVal A i) ^ 2 else 0 := by
  have hH := Matrix.isHermitian_conjTranspose_mul_self A
  rw [dotProduct_mulVec_self_eq,
    show ((Aᴴ * A) *ᵥ rightSingVec A j) = (hH.eigenvalues j) • rightSingVec A j from
      hH.mulVec_eigenvectorBasis j,
    dotProduct_smul, smul_eq_mul, rightSingVec_orthonormal]
  split_ifs with h
  · subst h; rw [mul_one, singVal_sq]
  · rw [mul_zero]

private theorem mulVec_rightSingVec_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    A *ᵥ rightSingVec A j = singVal A j • leftSingVec A j := by
  unfold leftSingVec
  by_cases h : singVal A j = 0
  · simp only [h, ↓reduceIte, zero_smul]
    have hdot := mulVec_rightSingVec_dot A j j
    simp only [↓reduceIte, h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hdot
    have hvn : vecNorm (A *ᵥ rightSingVec A j) = 0 := by
      have hsq : (vecNorm (A *ᵥ rightSingVec A j)) ^ 2 = 0 := by rw [vecNorm_sq_eq_dot, hdot]
      exact sq_eq_zero_iff.mp hsq
    exact vecNorm_eq_zero.mp hvn
  · simp only [h, ↓reduceIte, smul_smul, mul_inv_cancel₀ h, one_smul]

private theorem leftSingVec_orthonormal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    leftSingVec A i ⬝ᵥ leftSingVec A j = if i = j ∧ singVal A i ≠ 0 then 1 else 0 := by
  unfold leftSingVec
  by_cases hi : singVal A i = 0
  · simp [hi]
  · by_cases hj : singVal A j = 0
    · by_cases hij : i = j
      · subst hij; exact absurd hj hi
      · simp [hi, hj, hij]
    · simp only [hi, hj, ↓reduceIte, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        mulVec_rightSingVec_dot]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, hi, not_false_eq_true, and_self, ne_eq]; field_simp [hi]
      · simp [hij]

private theorem rightSingVec_expansion {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x = ∑ j : Fin n, (rightSingVec A j ⬝ᵥ x) • rightSingVec A j := by
  have hH := Matrix.isHermitian_conjTranspose_mul_self A
  have hb := hH.eigenvectorBasis.sum_repr (WithLp.toLp 2 x)
  ext k
  have hk := congr_arg (fun y : EuclideanSpace ℝ (Fin n) => y k) hb.symm
  have hsum : (∑ j : Fin n, hH.eigenvectorBasis.repr (WithLp.toLp 2 x) j • hH.eigenvectorBasis j) k =
      ∑ j : Fin n, hH.eigenvectorBasis.repr (WithLp.toLp 2 x) j * (hH.eigenvectorBasis j) k := by
    simp [PiLp.toLp_apply]
  rw [show x k = (WithLp.toLp 2 x) k from rfl, hk, hsum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro j _
  have hr : hH.eigenvectorBasis.repr (WithLp.toLp 2 x) j = rightSingVec A j ⬝ᵥ x := by
    rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [rightSingVec, dotProduct_comm]
  rw [hr]; rfl

private theorem svd_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A = ∑ j : Fin n, singVal A j • Matrix.vecMulVec (leftSingVec A j) (rightSingVec A j) := by
  apply Matrix.ext_of_mulVec_single
  intro k
  have hexp := rightSingVec_expansion A (Pi.single k 1)
  conv_lhs => rw [hexp]
  rw [Matrix.mulVec_sum, Matrix.sum_mulVec]
  apply Finset.sum_congr rfl; intro j _
  rw [Matrix.mulVec_smul, mulVec_rightSingVec_eq, Matrix.smul_mulVec, vecMulVec_mulVec, smul_smul,
    smul_smul, mul_comm]

private theorem transpose_mulVec_leftSingVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    Aᵀ *ᵥ leftSingVec A j = singVal A j • rightSingVec A j := by
  by_cases hj : singVal A j = 0
  · simp [leftSingVec, hj]
  · unfold leftSingVec
    simp only [hj, ↓reduceIte, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have hH := Matrix.isHermitian_conjTranspose_mul_self A
    have heig : (Aᵀ * A) *ᵥ rightSingVec A j = (hH.eigenvalues j) • rightSingVec A j := by
      have h0 := hH.mulVec_eigenvectorBasis j
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, rightSingVec] using h0
    rw [heig, smul_smul, ← singVal_sq A j]
    congr 1; field_simp [hj]

private theorem vecNorm_sum_orth {p n : ℕ} (u : Fin n → Fin p → ℝ) (c : Fin n → ℝ)
    (horth : ∀ i j, i ≠ j → u i ⬝ᵥ u j = 0) :
    (vecNorm (∑ j : Fin n, c j • u j)) ^ 2 = ∑ j : Fin n, (c j) ^ 2 * (vecNorm (u j)) ^ 2 := by
  rw [vecNorm_sq_eq_dot, sum_dotProduct]
  apply Finset.sum_congr rfl; intro j _
  rw [dotProduct_sum, Finset.sum_eq_single j]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← vecNorm_sq_eq_dot]; ring
  · intro k _ hkj
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, horth j k (Ne.symm hkj), mul_zero, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem frobInner_svd_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A A = ∑ j : Fin n, (singVal A j) ^ 2 := by
  have hH := Matrix.isHermitian_conjTranspose_mul_self A
  have htr : (Aᴴ * A).trace = ∑ j : Fin n, hH.eigenvalues j := by
    have hsp := hH.spectral_theorem
    conv_lhs => rw [hsp, Unitary.conjStarAlgAut_apply]
    rw [Matrix.trace_mul_cycle]
    have hu : (star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) * (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rw [hu, one_mul, Matrix.trace_diagonal]; simp
  simp only [frobInner, singVal_sq]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using htr

private theorem rank_eq_card_singVal_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.rank = (Finset.univ.filter (fun j : Fin n => singVal A j ≠ 0)).card := by
  have hH := Matrix.isHermitian_conjTranspose_mul_self A
  rw [← Matrix.rank_conjTranspose_mul_self A, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  rw [← singVal_sq A j, sq_eq_zero_iff]

private theorem nuclearNorm_le_sqrt_rank_mul_frob {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    nuclearNorm A ≤ Real.sqrt (A.rank : ℝ) * frobNorm A := by
  let S := Finset.univ.filter (fun j : Fin n => singVal A j ≠ 0)
  have hsum : nuclearNorm A = ∑ j ∈ S, 1 * singVal A j := by
    unfold nuclearNorm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => singVal A j ≠ 0)]
    have hz : ∑ j ∈ Finset.univ.filter (fun j => ¬ singVal A j ≠ 0), singVal A j = 0 := by
      apply Finset.sum_eq_zero; intro j hj; simp at hj; exact hj
    rw [hz, add_zero]
    apply Finset.sum_congr rfl; intro j _; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => singVal A j)
  have h1 : (nuclearNorm A) ^ 2 ≤ (A.rank : ℝ) * (frobNorm A) ^ 2 := by
    rw [hsum, rank_eq_card_singVal_ne_zero A, frobNorm_sq, frobInner_svd_sum]
    have hle : ∑ j ∈ S, (singVal A j) ^ 2 ≤ ∑ j : Fin n, (singVal A j) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
    have hcard : ∑ _j ∈ S, (1 : ℝ) ^ 2 = (S.card : ℝ) := by simp
    rw [hcard] at hcs
    exact le_trans hcs (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
  have h2 := Real.sqrt_le_sqrt h1
  have hnn : 0 ≤ nuclearNorm A := Finset.sum_nonneg fun j _ => singVal_nonneg A j
  rwa [Real.sqrt_sq hnn, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (frobNorm_nonneg A)] at h2

-- Polar witness Y = ∑ u_j v_jᵀ
private noncomputable def polarWitness {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  ∑ j : Fin n, Matrix.vecMulVec (leftSingVec A j) (rightSingVec A j)

private theorem polarWitness_mulVec_norm_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) : vecNorm (polarWitness A *ᵥ v) ≤ vecNorm v := by
  have hexp : polarWitness A *ᵥ v = ∑ j : Fin n, (rightSingVec A j ⬝ᵥ v) • leftSingVec A j := by
    unfold polarWitness; rw [Matrix.sum_mulVec]
    apply Finset.sum_congr rfl; intro j _; exact vecMulVec_mulVec _ _ _
  have hv_sq : (vecNorm v) ^ 2 = ∑ j : Fin n, (rightSingVec A j ⬝ᵥ v) ^ 2 := by
    conv_lhs => rw [rightSingVec_expansion A v]
    rw [vecNorm_sum_orth (rightSingVec A) (fun j => rightSingVec A j ⬝ᵥ v)
      (fun i j hij => by rw [rightSingVec_orthonormal, if_neg hij])]
    apply Finset.sum_congr rfl; intro j _
    rw [vecNorm_sq_eq_dot, rightSingVec_orthonormal, if_pos rfl, mul_one]
  have hsq : (vecNorm (polarWitness A *ᵥ v)) ^ 2 ≤ (vecNorm v) ^ 2 := by
    rw [hexp, vecNorm_sum_orth (leftSingVec A) (fun j => rightSingVec A j ⬝ᵥ v)
      (fun i j hij => by rw [leftSingVec_orthonormal]; simp [hij]), hv_sq]
    apply Finset.sum_le_sum; intro j _
    have hul : (vecNorm (leftSingVec A j)) ^ 2 ≤ 1 := by
      rw [vecNorm_sq_eq_dot, leftSingVec_orthonormal]; split_ifs <;> linarith
    nlinarith [sq_nonneg (rightSingVec A j ⬝ᵥ v)]
  have h2 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_sq (vecNorm_nonneg _)] at h2

private theorem polarWitness_opNorm_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    opNorm (polarWitness A) ≤ 1 := by
  rw [opNorm_le_iff _ 1 zero_le_one]
  intro v; rw [one_mul]; exact polarWitness_mulVec_norm_le A v

private theorem polarWitness_mulVec_rightSingVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    polarWitness A *ᵥ rightSingVec A j = leftSingVec A j := by
  unfold polarWitness; rw [Matrix.sum_mulVec]
  rw [Finset.sum_eq_single j]
  · rw [vecMulVec_mulVec, rightSingVec_orthonormal, if_pos rfl, one_smul]
  · intro k _ hkj; rw [vecMulVec_mulVec, rightSingVec_orthonormal, if_neg hkj, zero_smul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem frobInner_polarWitness {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (polarWitness A) = nuclearNorm A := by
  set Y := polarWitness A with hY_def
  conv_lhs => rw [svd_eq_sum A]
  rw [frobInner_sum_left]
  unfold nuclearNorm
  apply Finset.sum_congr rfl; intro j _
  rw [frobInner_smul_left, frobInner_vecMulVec, hY_def, polarWitness_mulVec_rightSingVec,
    leftSingVec_orthonormal]
  by_cases hs : singVal A j = 0 <;> simp [hs]

private theorem frobInner_le_nuclearNorm_mul_opNorm {m n : ℕ}
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    frobInner X Y ≤ nuclearNorm X * opNorm Y := by
  conv_lhs => rw [svd_eq_sum X]
  rw [frobInner_sum_left]
  unfold nuclearNorm
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro j _
  rw [frobInner_smul_left, frobInner_vecMulVec]
  apply mul_le_mul_of_nonneg_left _ (singVal_nonneg X j)
  have h1 : leftSingVec X j ⬝ᵥ (Y *ᵥ rightSingVec X j) ≤
      vecNorm (leftSingVec X j) * vecNorm (Y *ᵥ rightSingVec X j) :=
    (abs_le.mp (dotProduct_le_vecNorm _ _)).2
  have hu : vecNorm (leftSingVec X j) ≤ 1 := by
    have hsq : (vecNorm (leftSingVec X j)) ^ 2 ≤ 1 := by
      rw [vecNorm_sq_eq_dot, leftSingVec_orthonormal]; split_ifs <;> linarith
    have h2 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_one] at h2
  have hv : vecNorm (rightSingVec X j) = 1 := by
    have hsq : (vecNorm (rightSingVec X j)) ^ 2 = 1 := by
      rw [vecNorm_sq_eq_dot, rightSingVec_orthonormal, if_pos rfl]
    have h2 := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_one] at h2
  have hyv := vecNorm_mulVec_le_opNorm Y (rightSingVec X j)
  rw [hv, mul_one] at hyv
  exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hyv (vecNorm_nonneg _))
    (mul_le_of_le_one_left (opNorm_nonneg Y) hu))

-- Proposition 2.1: Dual norm of operator norm is nuclear norm
def helperProp3 : Prop :=
  ∀ (m n : ℕ) (X : Matrix (Fin m) (Fin n) ℝ),
    nuclearNorm X = sSup { r : ℝ | ∃ Y : Matrix (Fin m) (Fin n) ℝ, opNorm Y ≤ 1 ∧ r = frobInner X Y }

set_option maxHeartbeats 1000000 in
theorem helperProof3 : helperProp3 := by
  intro m n X
  have hnn : 0 ≤ nuclearNorm X := Finset.sum_nonneg fun j _ => singVal_nonneg X j
  have hbd : ∀ r ∈ { r : ℝ | ∃ Y : Matrix (Fin m) (Fin n) ℝ, opNorm Y ≤ 1 ∧ r = frobInner X Y },
      r ≤ nuclearNorm X := by
    rintro r ⟨Y, hY, rfl⟩
    exact le_trans (frobInner_le_nuclearNorm_mul_opNorm X Y) (mul_le_of_le_one_right hnn hY)
  have hne : ({ r : ℝ | ∃ Y : Matrix (Fin m) (Fin n) ℝ, opNorm Y ≤ 1 ∧ r = frobInner X Y }).Nonempty :=
    ⟨nuclearNorm X, polarWitness X, polarWitness_opNorm_le_one X, (frobInner_polarWitness X).symm⟩
  exact le_antisymm
    (le_csSup ⟨nuclearNorm X, hbd⟩ ⟨polarWitness X, polarWitness_opNorm_le_one X, (frobInner_polarWitness X).symm⟩)
    (csSup_le hne hbd)

private theorem nuclearNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    nuclearNorm (A + B) ≤ nuclearNorm A + nuclearNorm B := by
  rw [← frobInner_polarWitness (A + B), frobInner_add_left]
  have hA := frobInner_le_nuclearNorm_mul_opNorm A (polarWitness (A + B))
  have hB := frobInner_le_nuclearNorm_mul_opNorm B (polarWitness (A + B))
  have hY := polarWitness_opNorm_le_one (A + B)
  have hnnA : 0 ≤ nuclearNorm A := Finset.sum_nonneg fun j _ => singVal_nonneg A j
  have hnnB : 0 ≤ nuclearNorm B := Finset.sum_nonneg fun j _ => singVal_nonneg B j
  nlinarith

private theorem nuclearNorm_smul {m n : ℕ} (c : ℝ) (hc : 0 ≤ c) (A : Matrix (Fin m) (Fin n) ℝ) :
    nuclearNorm (c • A) = c * nuclearNorm A := by
  have hnnA : 0 ≤ nuclearNorm A := Finset.sum_nonneg fun j _ => singVal_nonneg A j
  have hnnC : 0 ≤ nuclearNorm (c • A) := Finset.sum_nonneg fun j _ => singVal_nonneg _ j
  apply le_antisymm
  · rw [← frobInner_polarWitness (c • A), frobInner_smul_left]
    have h1 := frobInner_le_nuclearNorm_mul_opNorm A (polarWitness (c • A))
    have h2 := polarWitness_opNorm_le_one (c • A)
    have h3 : frobInner A (polarWitness (c • A)) ≤ nuclearNorm A := by nlinarith
    nlinarith
  · have h1 := frobInner_le_nuclearNorm_mul_opNorm (c • A) (polarWitness A)
    have h2 := polarWitness_opNorm_le_one A
    rw [frobInner_smul_left, frobInner_polarWitness A] at h1
    nlinarith

-- Lemma 2.3: AB' = 0 and A'B = 0 implies ||A + B||_* = ||A||_* + ||B||_*
def helperProp5 : Prop :=
  ∀ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ),
    A * Bᵀ = 0 → Aᵀ * B = 0 → nuclearNorm (A + B) = nuclearNorm A + nuclearNorm B

set_option maxHeartbeats 1000000 in
theorem helperProof5 : helperProp5 := by
  intro m n A B hAB hAtB
  apply le_antisymm (nuclearNorm_add_le A B)
  have hleft_orth : ∀ i j, leftSingVec A i ⬝ᵥ leftSingVec B j = 0 := by
    intro i j
    unfold leftSingVec
    by_cases hi : singVal A i = 0
    · simp [hi]
    · by_cases hj : singVal B j = 0
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hdot : (A *ᵥ rightSingVec A i) ⬝ᵥ (B *ᵥ rightSingVec B j) = 0 := by
          have hBtA : Bᵀ * A = 0 := by
            have := congr_arg Matrix.transpose hAtB
            simpa [Matrix.transpose_mul] using this
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
            hBtA, Matrix.zero_mulVec, zero_dotProduct]
        rw [hdot, mul_zero, mul_zero]
  have hright_orth : ∀ i j, singVal A i ≠ 0 → singVal B j ≠ 0 →
      rightSingVec A i ⬝ᵥ rightSingVec B j = 0 := by
    intro i j hi hj
    have h1 : (Aᵀ *ᵥ leftSingVec A i) ⬝ᵥ (Bᵀ *ᵥ leftSingVec B j) = 0 := by
      have hBAt : B * Aᵀ = 0 := by
        have := congr_arg Matrix.transpose hAB
        simpa [Matrix.transpose_mul] using this
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hBAt, Matrix.zero_mulVec, zero_dotProduct]
    rw [transpose_mulVec_leftSingVec, transpose_mulVec_leftSingVec, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have hmul : singVal A i * singVal B j ≠ 0 := mul_ne_zero hi hj
    have h2 : singVal A i * singVal B j * (rightSingVec A i ⬝ᵥ rightSingVec B j) = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hmul
  have hABw : frobInner A (polarWitness B) = 0 := by
    conv_lhs => rw [svd_eq_sum A]
    rw [frobInner_sum_left]
    apply Finset.sum_eq_zero; intro i _
    rw [frobInner_smul_left, frobInner_vecMulVec]
    unfold polarWitness
    rw [Matrix.sum_mulVec, dotProduct_sum]
    have hterm : ∀ j, leftSingVec A i ⬝ᵥ (Matrix.vecMulVec (leftSingVec B j) (rightSingVec B j) *ᵥ rightSingVec A i) = 0 := by
      intro j; rw [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, hleft_orth i j, mul_zero]
    simp [hterm]
  have hBAw : frobInner B (polarWitness A) = 0 := by
    conv_lhs => rw [svd_eq_sum B]
    rw [frobInner_sum_left]
    apply Finset.sum_eq_zero; intro j _
    rw [frobInner_smul_left, frobInner_vecMulVec]
    unfold polarWitness
    rw [Matrix.sum_mulVec, dotProduct_sum]
    have hterm : ∀ i, leftSingVec B j ⬝ᵥ (Matrix.vecMulVec (leftSingVec A i) (rightSingVec A i) *ᵥ rightSingVec B j) = 0 := by
      intro i; rw [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm (leftSingVec B j), hleft_orth i j, mul_zero]
    simp [hterm]
  have hop : opNorm (polarWitness A + polarWitness B) ≤ 1 := by
    rw [opNorm_le_iff _ 1 zero_le_one]
    intro v; rw [one_mul]
    let SA := Finset.univ.filter (fun i : Fin n => singVal A i ≠ 0)
    let SB := Finset.univ.filter (fun j : Fin n => singVal B j ≠ 0)
    let vA : Fin n → ℝ := ∑ i ∈ SA, (rightSingVec A i ⬝ᵥ v) • rightSingVec A i
    let vB : Fin n → ℝ := ∑ j ∈ SB, (rightSingVec B j ⬝ᵥ v) • rightSingVec B j
    have hvA_dot : ∀ i ∈ SA, rightSingVec A i ⬝ᵥ vA = rightSingVec A i ⬝ᵥ v := by
      intro i hi
      simp only [vA, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [rightSingVec_orthonormal, if_pos rfl, mul_one]
      · intro k _ hki; rw [rightSingVec_orthonormal, if_neg (Ne.symm hki), mul_zero]
      · intro hni; exact absurd hi hni
    have hvB_dot : ∀ j ∈ SB, rightSingVec B j ⬝ᵥ vB = rightSingVec B j ⬝ᵥ v := by
      intro j hj
      simp only [vB, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [rightSingVec_orthonormal, if_pos rfl, mul_one]
      · intro k _ hkj; rw [rightSingVec_orthonormal, if_neg (Ne.symm hkj), mul_zero]
      · intro hnj; exact absurd hj hnj
    have hvAB_orth : vA ⬝ᵥ vB = 0 := by
      simp only [vA, vB, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      apply Finset.sum_eq_zero; intro j hj
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero; intro i hi
      rw [hright_orth i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2, mul_zero]
    have hvA_sq : vA ⬝ᵥ v = (vecNorm vA) ^ 2 := by
      rw [vecNorm_sq_eq_dot]
      simp only [vA, sum_dotProduct, smul_dotProduct, smul_eq_mul]
      apply Finset.sum_congr rfl; intro i hi
      rw [hvA_dot i hi]
    have hvB_sq : vB ⬝ᵥ v = (vecNorm vB) ^ 2 := by
      rw [vecNorm_sq_eq_dot]
      simp only [vB, sum_dotProduct, smul_dotProduct, smul_eq_mul]
      apply Finset.sum_congr rfl; intro j hj
      rw [hvB_dot j hj]
    have hv_pyth : (vecNorm vA) ^ 2 + (vecNorm vB) ^ 2 ≤ (vecNorm v) ^ 2 := by
      have h0 : 0 ≤ (vecNorm (v - vA - vB)) ^ 2 := sq_nonneg _
      rw [vecNorm_sq_eq_dot] at h0
      simp only [sub_dotProduct, dotProduct_sub] at h0
      rw [dotProduct_comm v vA, dotProduct_comm v vB, dotProduct_comm vB vA, hvAB_orth,
        hvA_sq, hvB_sq, ← vecNorm_sq_eq_dot v, ← vecNorm_sq_eq_dot vA, ← vecNorm_sq_eq_dot vB] at h0
      linarith
    have hYA : polarWitness A *ᵥ v = polarWitness A *ᵥ vA := by
      unfold polarWitness; rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
      apply Finset.sum_congr rfl; intro i _
      rw [vecMulVec_mulVec, vecMulVec_mulVec]
      by_cases hi : singVal A i = 0
      · simp [leftSingVec, hi]
      · rw [hvA_dot i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)]
    have hYB : polarWitness B *ᵥ v = polarWitness B *ᵥ vB := by
      unfold polarWitness; rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
      apply Finset.sum_congr rfl; intro j _
      rw [vecMulVec_mulVec, vecMulVec_mulVec]
      by_cases hj : singVal B j = 0
      · simp [leftSingVec, hj]
      · rw [hvB_dot j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)]
    have horth_out : (polarWitness A *ᵥ v) ⬝ᵥ (polarWitness B *ᵥ v) = 0 := by
      unfold polarWitness; rw [Matrix.sum_mulVec, Matrix.sum_mulVec, sum_dotProduct]
      apply Finset.sum_eq_zero; intro i _
      rw [dotProduct_sum]
      apply Finset.sum_eq_zero; intro j _
      rw [vecMulVec_mulVec, vecMulVec_mulVec, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, hleft_orth i j, mul_zero, mul_zero]
    have hsq : (vecNorm ((polarWitness A + polarWitness B) *ᵥ v)) ^ 2 ≤ (vecNorm v) ^ 2 := by
      rw [Matrix.add_mulVec, vecNorm_sq_eq_dot, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm (polarWitness B *ᵥ v), horth_out, ← vecNorm_sq_eq_dot, ← vecNorm_sq_eq_dot,
        hYA, hYB]
      have hA := polarWitness_mulVec_norm_le A vA
      have hB := polarWitness_mulVec_norm_le B vB
      have hAsq : (vecNorm (polarWitness A *ᵥ vA)) ^ 2 ≤ (vecNorm vA) ^ 2 := by
        nlinarith [vecNorm_nonneg (polarWitness A *ᵥ vA), vecNorm_nonneg vA]
      have hBsq : (vecNorm (polarWitness B *ᵥ vB)) ^ 2 ≤ (vecNorm vB) ^ 2 := by
        nlinarith [vecNorm_nonneg (polarWitness B *ᵥ vB), vecNorm_nonneg vB]
      linarith
    have h2 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_sq (vecNorm_nonneg _)] at h2
  have hle := frobInner_le_nuclearNorm_mul_opNorm (A + B) (polarWitness A + polarWitness B)
  have hnn : 0 ≤ nuclearNorm (A + B) := Finset.sum_nonneg fun j _ => singVal_nonneg _ j
  have hval : frobInner (A + B) (polarWitness A + polarWitness B) = nuclearNorm A + nuclearNorm B := by
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right,
      frobInner_polarWitness A, frobInner_polarWitness B, hABw, hBAw]
    ring
  nlinarith

-- Corollary 2.4
def helperProp6 : Prop :=
  ∀ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ),
    (∀ (u v : Fin n → ℝ), (A *ᵥ u) ⬝ᵥ (B *ᵥ v) = 0) →
    (∀ (u v : Fin m → ℝ), (Aᵀ *ᵥ u) ⬝ᵥ (Bᵀ *ᵥ v) = 0) →
    nuclearNorm (A + B) = nuclearNorm A + nuclearNorm B

set_option maxHeartbeats 1000000 in
theorem helperProof6 : helperProp6 := by
  intro m n A B hcol hrow
  apply helperProof5 m n A B
  · ext i j
    have h := hrow (Pi.single i 1) (Pi.single j 1)
    have h1 : Aᵀ *ᵥ Pi.single i (1 : ℝ) = fun k => A i k := by
      ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h2 : Bᵀ *ᵥ Pi.single j (1 : ℝ) = fun k => B j k := by
      ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1, h2] at h
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h
  · ext i j
    have h := hcol (Pi.single i 1) (Pi.single j 1)
    have h1 : A *ᵥ Pi.single i (1 : ℝ) = fun k => A k i := by
      ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h2 : B *ᵥ Pi.single j (1 : ℝ) = fun k => B k j := by
      ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1, h2] at h
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h

-- Lemma 3.4: Rank-bounded orthogonal decomposition
def helperProp7 : Prop :=
  ∀ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ),
    ∃ B₁ B₂ : Matrix (Fin m) (Fin n) ℝ,
      B = B₁ + B₂ ∧
      B₁.rank ≤ 2 * A.rank ∧
      A * B₂ᵀ = 0 ∧
      Aᵀ * B₂ = 0 ∧
      frobInner B₁ B₂ = 0

private theorem rank_add_le_aux {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  have hle : LinearMap.range (X.mulVecLin + Y.mulVecLin) ≤
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin :=
    LinearMap.range_add_le X.mulVecLin Y.mulVecLin
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range X.mulVecLin) (LinearMap.range Y.mulVecLin)
  omega

private theorem rank_sum_le_aux {m n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℝ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (rank_add_le_aux _ _) (Nat.add_le_add_left ih _)

set_option maxHeartbeats 1000000 in
theorem helperProof7 : helperProp7 := by
  intro m n A B
  let S := Finset.univ.filter (fun j : Fin n => singVal A j ≠ 0)
  let PU : Matrix (Fin m) (Fin m) ℝ := ∑ j ∈ S, Matrix.vecMulVec (leftSingVec A j) (leftSingVec A j)
  let PV : Matrix (Fin n) (Fin n) ℝ := ∑ j ∈ S, Matrix.vecMulVec (rightSingVec A j) (rightSingVec A j)
  let B₂ : Matrix (Fin m) (Fin n) ℝ := (1 - PU) * B * (1 - PV)
  let B₁ : Matrix (Fin m) (Fin n) ℝ := B - B₂
  have hPU_sym : PUᵀ = PU := by
    simp only [PU, Matrix.transpose_sum, Matrix.transpose_vecMulVec]
  have hPV_sym : PVᵀ = PV := by
    simp only [PV, Matrix.transpose_sum, Matrix.transpose_vecMulVec]
  have hPU_idem : PU * PU = PU := by
    simp only [PU, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.sum_eq_single i]
    · rw [vecMulVec_mul_vecMulVec, leftSingVec_orthonormal, if_pos ⟨rfl, (Finset.mem_filter.mp hi).2⟩, one_smul]
    · intro j _ hji; rw [vecMulVec_mul_vecMulVec, leftSingVec_orthonormal]; simp [hji]
    · intro hni; exact absurd hi hni
  have hPV_idem : PV * PV = PV := by
    simp only [PV, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.sum_eq_single i]
    · rw [vecMulVec_mul_vecMulVec, rightSingVec_orthonormal, if_pos rfl, one_smul]
    · intro j _ hji; rw [vecMulVec_mul_vecMulVec, rightSingVec_orthonormal, if_neg hji, zero_smul]
    · intro hni; exact absurd hi hni
  have hPU_A : PU * A = A := by
    conv_lhs => arg 2; rw [svd_eq_sum A]
    conv_rhs => rw [svd_eq_sum A]
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.mul_smul]
    by_cases hj : singVal A j = 0
    · simp [hj]
    · congr 1
      dsimp only [PU]
      rw [Matrix.sum_mul, Finset.sum_eq_single j]
      · rw [vecMulVec_mul_vecMulVec, leftSingVec_orthonormal, if_pos ⟨rfl, hj⟩, one_smul]
      · intro i _ hij; rw [vecMulVec_mul_vecMulVec, leftSingVec_orthonormal]; simp [hij]
      · intro hnj; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hnj
  have hA_PV : A * PV = A := by
    conv_lhs => arg 1; rw [svd_eq_sum A]
    conv_rhs => rw [svd_eq_sum A]
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.smul_mul]
    by_cases hj : singVal A j = 0
    · simp [hj]
    · congr 1
      dsimp only [PV]
      rw [Matrix.mul_sum, Finset.sum_eq_single j]
      · rw [vecMulVec_mul_vecMulVec, rightSingVec_orthonormal, if_pos rfl, one_smul]
      · intro i _ hij; rw [vecMulVec_mul_vecMulVec, rightSingVec_orthonormal, if_neg (Ne.symm hij), zero_smul]
      · intro hnj; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hnj
  have hPU_rank : PU.rank ≤ A.rank := by
    rw [rank_eq_card_singVal_ne_zero A]
    calc PU.rank ≤ ∑ j ∈ S, (Matrix.vecMulVec (leftSingVec A j) (leftSingVec A j)).rank :=
          rank_sum_le_aux S _
      _ ≤ ∑ _j ∈ S, 1 := Finset.sum_le_sum fun j _ => Matrix.rank_vecMulVec_le _ _
      _ = S.card := by simp
  have hPV_rank : PV.rank ≤ A.rank := by
    rw [rank_eq_card_singVal_ne_zero A]
    calc PV.rank ≤ ∑ j ∈ S, (Matrix.vecMulVec (rightSingVec A j) (rightSingVec A j)).rank :=
          rank_sum_le_aux S _
      _ ≤ ∑ _j ∈ S, 1 := Finset.sum_le_sum fun j _ => Matrix.rank_vecMulVec_le _ _
      _ = S.card := by simp
  have hB1_eq : B₁ = PU * B + (1 - PU) * B * PV := by
    dsimp only [B₁, B₂]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]
    abel
  refine ⟨B₁, B₂, by dsimp only [B₁]; abel, ?_, ?_, ?_, ?_⟩
  · rw [hB1_eq]
    calc (PU * B + (1 - PU) * B * PV).rank
        ≤ (PU * B).rank + ((1 - PU) * B * PV).rank := rank_add_le_aux _ _
      _ ≤ PU.rank + PV.rank :=
          Nat.add_le_add (Matrix.rank_mul_le_left PU B) (Matrix.rank_mul_le_right ((1 - PU) * B) PV)
      _ ≤ A.rank + A.rank := Nat.add_le_add hPU_rank hPV_rank
      _ = 2 * A.rank := by omega
  · dsimp only [B₂]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      hPV_sym, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have h0 : A * (1 - PV) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hA_PV, sub_self]
    rw [h0, Matrix.zero_mul, Matrix.zero_mul]
  · dsimp only [B₂]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have h0 : Aᵀ * (1 - PU) = 0 := by
      have : (1 - PU) * A = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPU_A, sub_self]
      have ht := congr_arg Matrix.transpose this
      simpa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hPU_sym] using ht
    rw [h0, Matrix.zero_mul, Matrix.zero_mul]
  · rw [hB1_eq]
    dsimp only [B₂]
    rw [frobInner_add_left]
    have h1 : frobInner (PU * B) ((1 - PU) * B * (1 - PV)) = 0 := by
      unfold frobInner
      rw [Matrix.transpose_mul, hPU_sym, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc PU (1 - PU)]
      have h0 : PU * (1 - PU) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPU_idem, sub_self]
      rw [h0, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
    have h2 : frobInner ((1 - PU) * B * PV) ((1 - PU) * B * (1 - PV)) = 0 := by
      unfold frobInner
      rw [Matrix.trace_mul_comm]
      rw [Matrix.transpose_mul, hPV_sym, Matrix.mul_assoc, Matrix.mul_assoc]
      have h0 : (1 - PV) * PV = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPV_idem, sub_self]
      rw [← Matrix.mul_assoc (1 - PV) PV, h0, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero]
    rw [h1, h2, add_zero]

-- Theorem 3.2: Unique low-rank recovery under delta_{2r} < 1
def helperProp2 : Prop :=
  ∀ (m n p r : ℕ) (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] (Fin p → ℝ))
    (X₀ : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ),
    1 ≤ r → X₀.rank ≤ r → δ < 1 → SatisfiesRIP 𝒜 (2 * r) δ →
    ∀ X : Matrix (Fin m) (Fin n) ℝ, X.rank ≤ r → 𝒜 X = 𝒜 X₀ → X = X₀

private theorem rank_smul_le_aux {m n : ℕ} (c : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    (c • X).rank ≤ X.rank := by
  unfold Matrix.rank
  apply Submodule.finrank_mono
  rintro y ⟨v, rfl⟩
  refine ⟨c • v, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.smul_mulVec]

set_option maxHeartbeats 1000000 in
theorem helperProof2 : helperProp2 := by
  intro m n p r 𝒜 X₀ δ _ hX₀ hδ ⟨_, hRIP⟩ X hX hEq
  have hrank : (X - X₀).rank ≤ 2 * r := by
    have h1 : (X - X₀).rank ≤ X.rank + (-X₀).rank := by
      rw [sub_eq_add_neg]; exact rank_add_le_aux X (-X₀)
    have hneg : (-X₀).rank ≤ X₀.rank := by
      have : (-X₀) = (-1 : ℝ) • X₀ := by simp
      rw [this]; exact rank_smul_le_aux (-1 : ℝ) X₀
    omega
  have hlow := (hRIP (X - X₀) hrank).1
  have hzero : 𝒜 (X - X₀) = 0 := by rw [map_sub, hEq, sub_self]
  rw [hzero, vecNorm_zero] at hlow
  have hfn : frobNorm (X - X₀) = 0 := by nlinarith [frobNorm_nonneg (X - X₀)]
  exact sub_eq_zero.mp (frobNorm_eq_zero.mp hfn)

-- Helper: nuclearNorm = 0 implies matrix = 0
private theorem nuclearNorm_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    nuclearNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have h0 : ∀ j : Fin n, singVal A j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => singVal_nonneg A k)).mp h j (Finset.mem_univ j)
    have hfn : (frobNorm A) ^ 2 = 0 := by
      rw [frobNorm_sq, frobInner_svd_sum]
      simp [h0]
    exact frobNorm_eq_zero.mp (sq_eq_zero_iff.mp hfn)
  · rintro rfl
    have hfn : frobInner (0 : Matrix (Fin m) (Fin n) ℝ) 0 = 0 := by simp [frobInner]
    rw [frobInner_svd_sum] at hfn
    unfold nuclearNorm
    apply Finset.sum_eq_zero; intro j _
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (singVal (0 : Matrix (Fin m) (Fin n) ℝ) k))).mp
      hfn j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hsq

private theorem nuclearNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    nuclearNorm (-A) = nuclearNorm A := by
  have h1 : ∀ X : Matrix (Fin m) (Fin n) ℝ, (-X)ᵀ * (-X) = Xᵀ * X := by
    intro X; simp [Matrix.transpose_neg]
  unfold nuclearNorm singVal
  apply Finset.sum_congr rfl; intro j _
  have hH1 := Matrix.isHermitian_conjTranspose_mul_self (-A)
  have hH2 := Matrix.isHermitian_conjTranspose_mul_self A
  have heq : (-A)ᴴ * (-A) = Aᴴ * A := by simp [Matrix.conjTranspose_neg]
  have heig : hH1.eigenvalues = hH2.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hH1 hH2).mpr (by rw [heq])
  rw [heig]

private theorem nuclearNorm_sub_ge {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    nuclearNorm A - nuclearNorm B ≤ nuclearNorm (A - B) := by
  have h := nuclearNorm_add_le (A - B) B
  rw [sub_add_cancel] at h; linarith

private theorem svd_subsum_frob_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :
    (frobNorm (∑ j ∈ S, singVal A j • Matrix.vecMulVec (leftSingVec A j) (rightSingVec A j))) ^ 2 =
      ∑ j ∈ S, (singVal A j) ^ 2 := by
  rw [frobNorm_sq, frobInner_sum_left]
  apply Finset.sum_congr rfl; intro i hi
  rw [frobInner_smul_left, frobInner_vecMulVec, Matrix.sum_mulVec, dotProduct_sum]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.smul_mulVec, vecMulVec_mulVec, rightSingVec_orthonormal, if_pos rfl, one_smul,
      dotProduct_smul, smul_eq_mul, leftSingVec_orthonormal]
    by_cases hs : singVal A i = 0 <;> simp [hs, sq]
  · intro k _ hki
    rw [Matrix.smul_mulVec, vecMulVec_mulVec, rightSingVec_orthonormal, if_neg hki, zero_smul,
      smul_zero, dotProduct_zero]
  · intro hni; exact absurd hi hni

private theorem svd_subsum_rank_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :
    (∑ j ∈ S, singVal A j • Matrix.vecMulVec (leftSingVec A j) (rightSingVec A j)).rank ≤ S.card := by
  calc (∑ j ∈ S, singVal A j • Matrix.vecMulVec (leftSingVec A j) (rightSingVec A j)).rank
      ≤ ∑ j ∈ S, (singVal A j • Matrix.vecMulVec (leftSingVec A j) (rightSingVec A j)).rank :=
        rank_sum_le_aux S _
    _ ≤ ∑ _j ∈ S, 1 := by
        apply Finset.sum_le_sum; intro j _
        exact le_trans (rank_smul_le_aux (singVal A j) _) (Matrix.rank_vecMulVec_le _ _)
    _ = S.card := by simp

private theorem vecNorm_sum_le {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin p → ℝ) :
    vecNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vecNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (vecNorm_add_le _ _) (add_le_add le_rfl ih)

private theorem opNorm_svd_subsum_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :
    opNorm (∑ j ∈ S, Matrix.vecMulVec (leftSingVec A j) (rightSingVec A j)) ≤ 1 := by
  rw [opNorm_le_iff _ 1 zero_le_one]
  intro v; rw [one_mul]
  let Z : Matrix (Fin m) (Fin n) ℝ := ∑ j ∈ S, Matrix.vecMulVec (leftSingVec A j) (rightSingVec A j)
  have hexp : Z *ᵥ v = ∑ j : Fin n, (if j ∈ S then rightSingVec A j ⬝ᵥ v else 0) • leftSingVec A j := by
    dsimp only [Z]
    rw [Matrix.sum_mulVec]
    have h1 : ∀ j : Fin n, (if j ∈ S then rightSingVec A j ⬝ᵥ v else 0) • leftSingVec A j =
        if j ∈ S then Matrix.vecMulVec (leftSingVec A j) (rightSingVec A j) *ᵥ v else 0 := by
      intro j; split_ifs
      · rw [vecMulVec_mulVec]
      · simp
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  have hv_sq : (vecNorm v) ^ 2 = ∑ j : Fin n, (rightSingVec A j ⬝ᵥ v) ^ 2 := by
    conv_lhs => rw [rightSingVec_expansion A v]
    rw [vecNorm_sum_orth (rightSingVec A) (fun j => rightSingVec A j ⬝ᵥ v)
      (fun i j hij => by rw [rightSingVec_orthonormal, if_neg hij])]
    apply Finset.sum_congr rfl; intro j _
    rw [vecNorm_sq_eq_dot, rightSingVec_orthonormal, if_pos rfl, mul_one]
  have hsq : (vecNorm (Z *ᵥ v)) ^ 2 ≤ (vecNorm v) ^ 2 := by
    rw [hexp, vecNorm_sum_orth (leftSingVec A) (fun j => if j ∈ S then rightSingVec A j ⬝ᵥ v else 0)
      (fun i j hij => by rw [leftSingVec_orthonormal]; simp [hij]), hv_sq]
    apply Finset.sum_le_sum; intro j _
    have hul : (vecNorm (leftSingVec A j)) ^ 2 ≤ 1 := by
      rw [vecNorm_sq_eq_dot, leftSingVec_orthonormal]; split_ifs <;> linarith
    split_ifs
    · nlinarith [sq_nonneg (rightSingVec A j ⬝ᵥ v)]
    · simp; exact sq_nonneg _
  have h2 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_sq (vecNorm_nonneg _)] at h2

-- Theorem 3.3 (Main Theorem): Nuclear norm minimization recovers X_0 when delta_{5r} < 1/10
def helperProp1 : Prop :=
  ∀ (m n p r : ℕ) (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] (Fin p → ℝ))
    (X₀ Xstar : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ),
    1 ≤ r → X₀.rank ≤ r → δ < 1 / 10 → SatisfiesRIP 𝒜 (5 * r) δ →
    𝒜 Xstar = 𝒜 X₀ →
    (∀ X : Matrix (Fin m) (Fin n) ℝ, 𝒜 X = 𝒜 X₀ → nuclearNorm Xstar ≤ nuclearNorm X) →
    Xstar = X₀

set_option maxHeartbeats 1000000 in
theorem helperProof1 : helperProp1 := by
  intro m n p r 𝒜 X₀ Xstar δ hr hX₀ hδ ⟨hδ0, hRIP⟩ hfeas hmin
  let R : Matrix (Fin m) (Fin n) ℝ := Xstar - X₀
  have hAR : 𝒜 R = 0 := by dsimp only [R]; rw [map_sub, hfeas, sub_self]
  -- Construct orthogonal decomposition R = R₀ + Rc via projections of X₀
  let SX := Finset.univ.filter (fun j : Fin n => singVal X₀ j ≠ 0)
  let PU : Matrix (Fin m) (Fin m) ℝ := ∑ j ∈ SX, Matrix.vecMulVec (leftSingVec X₀ j) (leftSingVec X₀ j)
  let PV : Matrix (Fin n) (Fin n) ℝ := ∑ j ∈ SX, Matrix.vecMulVec (rightSingVec X₀ j) (rightSingVec X₀ j)
  let Rc : Matrix (Fin m) (Fin n) ℝ := (1 - PU) * R * (1 - PV)
  let R₀ : Matrix (Fin m) (Fin n) ℝ := R - Rc
  -- Reuse Lemma 3.4 properties on this exact decomposition
  have hPU_sym : PUᵀ = PU := by simp only [PU, Matrix.transpose_sum, Matrix.transpose_vecMulVec]
  have hPV_sym : PVᵀ = PV := by simp only [PV, Matrix.transpose_sum, Matrix.transpose_vecMulVec]
  have hPU_idem : PU * PU = PU := by
    simp only [PU, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.sum_eq_single i]
    · rw [vecMulVec_mul_vecMulVec, leftSingVec_orthonormal, if_pos ⟨rfl, (Finset.mem_filter.mp hi).2⟩, one_smul]
    · intro j _ hji; rw [vecMulVec_mul_vecMulVec, leftSingVec_orthonormal]; simp [hji]
    · intro hni; exact absurd hi hni
  have hPV_idem : PV * PV = PV := by
    simp only [PV, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.sum_eq_single i]
    · rw [vecMulVec_mul_vecMulVec, rightSingVec_orthonormal, if_pos rfl, one_smul]
    · intro j _ hji; rw [vecMulVec_mul_vecMulVec, rightSingVec_orthonormal, if_neg hji, zero_smul]
    · intro hni; exact absurd hi hni
  have hPU_X₀ : PU * X₀ = X₀ := by
    conv_lhs => arg 2; rw [svd_eq_sum X₀]
    conv_rhs => rw [svd_eq_sum X₀]
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.mul_smul]
    by_cases hj : singVal X₀ j = 0
    · simp [hj]
    · congr 1; dsimp only [PU]; rw [Matrix.sum_mul, Finset.sum_eq_single j]
      · rw [vecMulVec_mul_vecMulVec, leftSingVec_orthonormal, if_pos ⟨rfl, hj⟩, one_smul]
      · intro i _ hij; rw [vecMulVec_mul_vecMulVec, leftSingVec_orthonormal]; simp [hij]
      · intro hnj; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hnj
  have hX₀_PV : X₀ * PV = X₀ := by
    conv_lhs => arg 1; rw [svd_eq_sum X₀]
    conv_rhs => rw [svd_eq_sum X₀]
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.smul_mul]
    by_cases hj : singVal X₀ j = 0
    · simp [hj]
    · congr 1; dsimp only [PV]; rw [Matrix.mul_sum, Finset.sum_eq_single j]
      · rw [vecMulVec_mul_vecMulVec, rightSingVec_orthonormal, if_pos rfl, one_smul]
      · intro i _ hij; rw [vecMulVec_mul_vecMulVec, rightSingVec_orthonormal, if_neg (Ne.symm hij), zero_smul]
      · intro hnj; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hnj
  have hR₀_eq : R₀ = PU * R + (1 - PU) * R * PV := by
    dsimp only [R₀, Rc]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]; abel
  have hR₀_rank : R₀.rank ≤ 2 * r := by
    have hPU_r : PU.rank ≤ X₀.rank := by
      rw [rank_eq_card_singVal_ne_zero X₀]
      calc PU.rank ≤ ∑ j ∈ SX, (Matrix.vecMulVec (leftSingVec X₀ j) (leftSingVec X₀ j)).rank := rank_sum_le_aux SX _
        _ ≤ ∑ _j ∈ SX, 1 := Finset.sum_le_sum fun j _ => Matrix.rank_vecMulVec_le _ _
        _ = SX.card := by simp
    have hPV_r : PV.rank ≤ X₀.rank := by
      rw [rank_eq_card_singVal_ne_zero X₀]
      calc PV.rank ≤ ∑ j ∈ SX, (Matrix.vecMulVec (rightSingVec X₀ j) (rightSingVec X₀ j)).rank := rank_sum_le_aux SX _
        _ ≤ ∑ _j ∈ SX, 1 := Finset.sum_le_sum fun j _ => Matrix.rank_vecMulVec_le _ _
        _ = SX.card := by simp
    rw [hR₀_eq]
    have h1 := rank_add_le_aux (PU * R) ((1 - PU) * R * PV)
    have h2 := Matrix.rank_mul_le_left PU R
    have h3 := Matrix.rank_mul_le_right ((1 - PU) * R) PV
    omega
  have hX₀Rc : X₀ * Rcᵀ = 0 := by
    dsimp only [Rc]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      hPV_sym, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have h0 : X₀ * (1 - PV) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hX₀_PV, sub_self]
    rw [h0, Matrix.zero_mul, Matrix.zero_mul]
  have hX₀tRc : X₀ᵀ * Rc = 0 := by
    dsimp only [Rc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have h0 : X₀ᵀ * (1 - PU) = 0 := by
      have : (1 - PU) * X₀ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPU_X₀, sub_self]
      simpa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hPU_sym] using
        congr_arg Matrix.transpose this
    rw [h0, Matrix.zero_mul, Matrix.zero_mul]
  -- Cone inequality: ||Rc||_* <= ||R₀||_*
  have hcone : nuclearNorm Rc ≤ nuclearNorm R₀ := by
    have hopt : nuclearNorm Xstar ≤ nuclearNorm X₀ := hmin X₀ rfl
    have hsplit : Xstar = (X₀ + Rc) + R₀ := by dsimp only [R, R₀]; abel
    have htri : nuclearNorm (X₀ + Rc) - nuclearNorm R₀ ≤ nuclearNorm Xstar := by
      have := nuclearNorm_sub_ge (X₀ + Rc) (-R₀)
      rw [sub_neg_eq_add, nuclearNorm_neg] at this
      rwa [← hsplit] at this
    have hadd := helperProof5 m n X₀ Rc hX₀Rc hX₀tRc
    linarith
  -- Sort singular values of Rc antitone using Tuple.sort
  let e : Equiv.Perm (Fin n) := Tuple.sort (fun j : Fin n => -(singVal Rc j))
  have he_anti : ∀ i j : Fin n, i ≤ j → singVal Rc (e j) ≤ singVal Rc (e i) := by
    intro i j hij
    have h := Tuple.monotone_sort (fun k : Fin n => -(singVal Rc k)) hij
    simp only [Function.comp_apply, neg_le_neg_iff] at h
    exact h
  let M : ℕ := 3 * r
  have hMpos : 0 < M := by omega
  let blk : ℕ → Finset (Fin n) := fun k =>
    (Finset.univ.filter (fun i : Fin n => k * M ≤ i.val ∧ i.val < (k + 1) * M)).map e.toEmbedding
  let Rblk : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k =>
    ∑ j ∈ blk k, singVal Rc j • Matrix.vecMulVec (leftSingVec Rc j) (rightSingVec Rc j)
  have hblk_rank : ∀ k, (Rblk k).rank ≤ M := by
    intro k
    refine le_trans (svd_subsum_rank_le Rc (blk k)) ?_
    dsimp only [blk]
    rw [Finset.card_map]
    have hsub : (Finset.univ.filter (fun i : Fin n => k * M ≤ i.val ∧ i.val < (k + 1) * M)).image Fin.val ⊆
        Finset.Ico (k * M) ((k + 1) * M) := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨i, ⟨h1, h2⟩, rfl⟩ := hx
      exact Finset.mem_Ico.mpr ⟨h1, h2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hcard
    have hdiff : (k + 1) * M - k * M = M := by
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    rw [hdiff] at hcard
    exact hcard
  have hRc_sum : Rc = ∑ k ∈ Finset.range n, Rblk k := by
    conv_lhs => rw [svd_eq_sum Rc]
    dsimp only [Rblk]
    rw [← Finset.sum_biUnion]
    · congr 1; ext j
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, blk, Finset.mem_map,
        Finset.mem_filter, Equiv.toEmbedding_apply, true_and, true_iff]
      refine ⟨(e.symm j).val / M, ?_, e.symm j, ⟨?_, ?_⟩, e.apply_symm_apply j⟩
      · exact lt_of_le_of_lt (Nat.div_le_self _ _) (e.symm j).isLt
      · exact Nat.div_mul_le_self _ _
      · rw [Nat.add_mul, one_mul]
        have := Nat.lt_div_mul_add hMpos (a := (e.symm j).val)
        omega
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [blk, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply] at hj₁ hj₂
      obtain ⟨i₁, ⟨a₁, b₁⟩, rfl⟩ := hj₁
      obtain ⟨i₂, ⟨a₂, b₂⟩, heq⟩ := hj₂
      have hi : i₁ = i₂ := e.injective heq.symm
      subst hi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁ + 1) * M ≤ k₂ * M := Nat.mul_le_mul_right M hlt
        omega
      · have : (k₂ + 1) * M ≤ k₁ * M := Nat.mul_le_mul_right M hgt
        omega
  -- Orthogonality of R₀ and Rblk 0: PU * Rc = 0 and Rc * PV = 0 imply frobInner R₀ (Rblk 0) = 0
  have hPU_Rc : PU * Rc = 0 := by
    dsimp only [Rc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have h0 : PU * (1 - PU) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPU_idem, sub_self]
    rw [h0, Matrix.zero_mul, Matrix.zero_mul]
  have hRc_PV : Rc * PV = 0 := by
    dsimp only [Rc]
    rw [Matrix.mul_assoc]
    have h0 : (1 - PV) * PV = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPV_idem, sub_self]
    rw [h0, Matrix.mul_zero]
  have hPU_Rblk0 : PU * Rblk 0 = 0 := by
    dsimp only [Rblk]; rw [Matrix.mul_sum]
    apply Finset.sum_eq_zero; intro j _
    rw [Matrix.mul_smul]
    by_cases hs : singVal Rc j = 0
    · simp [hs]
    · have hpu : PU *ᵥ leftSingVec Rc j = 0 := by
        unfold leftSingVec; simp only [hs, ↓reduceIte, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          hPU_Rc, Matrix.zero_mulVec, smul_zero]
      have hmul : PU * Matrix.vecMulVec (leftSingVec Rc j) (rightSingVec Rc j) = 0 := by
        ext a b
        have ha : (PU *ᵥ leftSingVec Rc j) a = 0 := congr_fun hpu a
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
        calc ∑ k, PU a k * (leftSingVec Rc j k * rightSingVec Rc j b)
            = (∑ k, PU a k * leftSingVec Rc j k) * rightSingVec Rc j b := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
          _ = 0 := by simpa [Matrix.mulVec, dotProduct] using congr_arg (· * rightSingVec Rc j b) ha
      rw [hmul, smul_zero]
  have hRblk0_PV : Rblk 0 * PV = 0 := by
    dsimp only [Rblk]; rw [Matrix.sum_mul]
    apply Finset.sum_eq_zero; intro j _
    rw [Matrix.smul_mul]
    by_cases hs : singVal Rc j = 0
    · simp [hs]
    · have hpv : PV *ᵥ rightSingVec Rc j = 0 := by
        have h1 : Rcᵀ *ᵥ leftSingVec Rc j = singVal Rc j • rightSingVec Rc j :=
          transpose_mulVec_leftSingVec Rc j
        have hPV_Rct : PV * Rcᵀ = 0 := by
          simpa [Matrix.transpose_mul, hPV_sym] using congr_arg Matrix.transpose hRc_PV
        have h2 : PV *ᵥ (singVal Rc j • rightSingVec Rc j) = 0 := by
          rw [← h1, Matrix.mulVec_mulVec, hPV_Rct, Matrix.zero_mulVec]
        rw [Matrix.mulVec_smul] at h2
        exact (smul_eq_zero.mp h2).resolve_left hs
      have hmul : Matrix.vecMulVec (leftSingVec Rc j) (rightSingVec Rc j) * PV = 0 := by
        ext a b
        have hb : (PV *ᵥ rightSingVec Rc j) b = 0 := congr_fun hpv b
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
        have hsym : ∑ k, rightSingVec Rc j k * PV k b = (PV *ᵥ rightSingVec Rc j) b := by
          simp only [Matrix.mulVec, dotProduct]
          apply Finset.sum_congr rfl; intro k _
          have hk : PV b k = PV k b := congr_fun (congr_fun hPV_sym k) b
          rw [hk, mul_comm]
        calc ∑ k, leftSingVec Rc j a * rightSingVec Rc j k * PV k b
            = leftSingVec Rc j a * ∑ k, rightSingVec Rc j k * PV k b := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
          _ = 0 := by rw [hsym, hb, mul_zero]
      rw [hmul, smul_zero]
  have horth_R0_Rblk0 : frobInner R₀ (Rblk 0) = 0 := by
    rw [hR₀_eq, frobInner_add_left]
    have h1 : frobInner (PU * R) (Rblk 0) = 0 := by
      unfold frobInner
      rw [Matrix.transpose_mul, hPU_sym, Matrix.mul_assoc, hPU_Rblk0, Matrix.mul_zero, Matrix.trace_zero]
    have h2 : frobInner ((1 - PU) * R * PV) (Rblk 0) = 0 := by
      unfold frobInner
      rw [Matrix.trace_mul_comm, Matrix.transpose_mul, hPV_sym, ← Matrix.mul_assoc,
        hRblk0_PV, Matrix.zero_mul, Matrix.trace_zero]
    rw [h1, h2, add_zero]
  have hfrob_R0_le : frobNorm R₀ ≤ frobNorm (R₀ + Rblk 0) := by
    have hsq : (frobNorm R₀) ^ 2 ≤ (frobNorm (R₀ + Rblk 0)) ^ 2 := by
      rw [frobNorm_sq, frobNorm_sq, frobInner_add_left, frobInner_add_right, frobInner_add_right,
        frobInner_comm (Rblk 0) R₀, horth_R0_Rblk0]
      linarith [frobInner_nonneg (Rblk 0)]
    have h2 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (frobNorm_nonneg _)] at h2
  -- Tail block bound: for each k >= 1, ||Rblk k||_F <= (1 / sqrt M) * sum_{j in blk (k-1)} singVal Rc j
  have htail_step : ∀ k : ℕ, 1 ≤ k →
      frobNorm (Rblk k) ≤ (1 / Real.sqrt (M : ℝ)) * ∑ j ∈ blk (k - 1), singVal Rc j := by
    intro k hk
    by_cases hemp : (blk k).Nonempty
    · have hprev_card : (blk (k - 1)).card = M := by
        obtain ⟨j0, hj0⟩ := hemp
        simp only [blk, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply] at hj0
        obtain ⟨i0, ⟨hi0_lo, _⟩, _⟩ := hj0
        have hkM_le_n : k * M ≤ n := le_trans hi0_lo (le_of_lt i0.isLt)
        dsimp only [blk]
        rw [Finset.card_map]
        have hkm : (k - 1 + 1) * M = k * M := by congr 1; omega
        have himg : (Finset.univ.filter (fun i : Fin n => (k - 1) * M ≤ i.val ∧ i.val < (k - 1 + 1) * M)).image Fin.val =
            Finset.Ico ((k - 1) * M) (k * M) := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico, hkm]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · rintro ⟨h1, h2⟩; exact ⟨⟨x, lt_of_lt_of_le h2 hkM_le_n⟩, ⟨h1, h2⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
        have : (k - 1) * M + M = k * M := by
          calc (k - 1) * M + M = (k - 1 + 1) * M := by ring
            _ = k * M := hkm
        omega
      have hpt : ∀ j ∈ blk k, singVal Rc j ≤ (1 / (M : ℝ)) * ∑ j' ∈ blk (k - 1), singVal Rc j' := by
        intro j hj
        have hle_all : ∀ j' ∈ blk (k - 1), singVal Rc j ≤ singVal Rc j' := by
          intro j' hj'
          simp only [blk, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.toEmbedding_apply] at hj hj'
          obtain ⟨i, ⟨hi1, _⟩, rfl⟩ := hj
          obtain ⟨i', ⟨_, hi'2⟩, rfl⟩ := hj'
          have hkm : (k - 1 + 1) * M = k * M := by congr 1; omega
          have hlt : i' ≤ i := by
            change i'.val ≤ i.val; omega
          exact he_anti i' i hlt
        have hsum := Finset.sum_le_sum hle_all
        rw [Finset.sum_const, nsmul_eq_mul, hprev_card] at hsum
        have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
        rw [one_div, inv_mul_eq_div]
        exact (le_div_iff₀ hMp).mpr (by linarith)
      have hcard_le : ((blk k).card : ℝ) ≤ (M : ℝ) := by
        have hsub : (Finset.univ.filter (fun i : Fin n => k * M ≤ i.val ∧ i.val < (k + 1) * M)).image Fin.val ⊆
            Finset.Ico (k * M) ((k + 1) * M) := by
          intro x hx
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨i, ⟨h1, h2⟩, rfl⟩ := hx
          exact Finset.mem_Ico.mpr ⟨h1, h2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hc
        have hdiff : (k + 1) * M - k * M = M := by
          rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
        rw [hdiff] at hc
        have : (blk k).card ≤ M := by dsimp only [blk]; rw [Finset.card_map]; exact hc
        exact_mod_cast this
      set Sprev : ℝ := ∑ j' ∈ blk (k - 1), singVal Rc j'
      have hSprev_nn : 0 ≤ Sprev := Finset.sum_nonneg fun j' _ => singVal_nonneg Rc j'
      have hsq : (frobNorm (Rblk k)) ^ 2 ≤ ((1 / Real.sqrt (M : ℝ)) * Sprev) ^ 2 := by
        rw [svd_subsum_frob_sq]
        have h1 : ∑ j ∈ blk k, (singVal Rc j) ^ 2 ≤ ∑ _j ∈ blk k, ((1 / (M : ℝ)) * Sprev) ^ 2 := by
          apply Finset.sum_le_sum; intro j hj
          have hle := hpt j hj
          have hnn := singVal_nonneg Rc j
          nlinarith
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
        have hrhs : (M : ℝ) * ((1 / (M : ℝ)) * Sprev) ^ 2 = ((1 / Real.sqrt (M : ℝ)) * Sprev) ^ 2 := by
          rw [mul_pow, mul_pow, one_div, one_div, inv_pow, inv_pow, Real.sq_sqrt hMp.le]
          field_simp [ne_of_gt hMp]
        have h2 : ((blk k).card : ℝ) * ((1 / (M : ℝ)) * Sprev) ^ 2 ≤ (M : ℝ) * ((1 / (M : ℝ)) * Sprev) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
        linarith
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (frobNorm_nonneg _),
        Real.sqrt_sq (mul_nonneg (by positivity) hSprev_nn)] at h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hzero : Rblk k = 0 := by dsimp only [Rblk]; rw [hemp, Finset.sum_empty]
      rw [hzero, show frobNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 from frobNorm_eq_zero.mpr rfl]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => singVal_nonneg Rc j)
  -- Sum over k in Ico 1 n
  have htail_sum : ∑ k ∈ Finset.Ico 1 n, frobNorm (Rblk k) ≤ Real.sqrt (2 / 3 : ℝ) * frobNorm R₀ := by
    have h1 : ∑ k ∈ Finset.Ico 1 n, frobNorm (Rblk k) ≤
        (1 / Real.sqrt (M : ℝ)) * ∑ k ∈ Finset.Ico 1 n, ∑ j ∈ blk (k - 1), singVal Rc j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => htail_step k (Finset.mem_Ico.mp hk).1
    have h2 : ∑ k ∈ Finset.Ico 1 n, ∑ j ∈ blk (k - 1), singVal Rc j ≤ nuclearNorm Rc := by
      have hreidx : ∑ k ∈ Finset.Ico 1 n, ∑ j ∈ blk (k - 1), singVal Rc j =
          ∑ k ∈ Finset.range (n - 1), ∑ j ∈ blk k, singVal Rc j := by
        refine Finset.sum_nbij' (fun k => k - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; omega
        · intro k _; omega
        · intro k _; rfl
      rw [hreidx]
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n - 1)) : Set ℕ) blk := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro j hj₁ hj₂
        simp only [blk, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply] at hj₁ hj₂
        obtain ⟨i₁, ⟨a₁, b₁⟩, rfl⟩ := hj₁
        obtain ⟨i₂, ⟨a₂, b₂⟩, heq⟩ := hj₂
        have hi : i₁ = i₂ := e.injective heq.symm
        subst hi
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k₁ + 1) * M ≤ k₂ * M := Nat.mul_le_mul_right M hlt; omega
        · have : (k₂ + 1) * M ≤ k₁ * M := Nat.mul_le_mul_right M hgt; omega
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => singVal_nonneg Rc j
    have h3 : nuclearNorm Rc ≤ Real.sqrt (2 * r : ℝ) * frobNorm R₀ := by
      have hnr := nuclearNorm_le_sqrt_rank_mul_frob R₀
      have hsr : Real.sqrt (R₀.rank : ℝ) ≤ Real.sqrt (2 * r : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hR₀_rank)
      exact le_trans hcone (le_trans hnr (mul_le_mul_of_nonneg_right hsr (frobNorm_nonneg R₀)))
    have hcoeff : (1 / Real.sqrt (M : ℝ)) * Real.sqrt (2 * r : ℝ) = Real.sqrt (2 / 3 : ℝ) := by
      have hrp : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      have hM_eq : (M : ℝ) = 3 * (r : ℝ) := by dsimp only [M]; push_cast; rfl
      rw [hM_eq, one_div, inv_mul_eq_div, ← Real.sqrt_div (by positivity)]
      congr 1; field_simp [ne_of_gt hrp]
    have hMp : 0 ≤ 1 / Real.sqrt (M : ℝ) := by positivity
    calc ∑ k ∈ Finset.Ico 1 n, frobNorm (Rblk k)
        ≤ (1 / Real.sqrt (M : ℝ)) * nuclearNorm Rc := le_trans h1 (mul_le_mul_of_nonneg_left h2 hMp)
      _ ≤ (1 / Real.sqrt (M : ℝ)) * (Real.sqrt (2 * r : ℝ) * frobNorm R₀) :=
          mul_le_mul_of_nonneg_left h3 hMp
      _ = Real.sqrt (2 / 3 : ℝ) * frobNorm R₀ := by rw [← mul_assoc, hcoeff]
  -- Apply RIP to R₀ + Rblk 0 and each Rblk k (k >= 1)
  by_cases hn0 : n = 0
  · subst hn0; ext i j; exact Fin.elim0 j
  · have hsplit_R : R = (R₀ + Rblk 0) + ∑ k ∈ Finset.Ico 1 n, Rblk k := by
      have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0not : (0 : ℕ) ∉ Finset.Ico 1 n := by simp
      have hRc' : Rc = Rblk 0 + ∑ k ∈ Finset.Ico 1 n, Rblk k := by
        rw [hRc_sum, hrange, Finset.sum_insert h0not]
      have hR0Rc : R = R₀ + Rc := by dsimp only [R₀]; abel
      rw [hR0Rc, hRc', add_assoc]
    have hrank_00 : (R₀ + Rblk 0).rank ≤ 5 * r := by
      have h1 := rank_add_le_aux R₀ (Rblk 0)
      have h2 := hblk_rank 0
      dsimp only [M] at h2; omega
    have hAR_split : 𝒜 (R₀ + Rblk 0) = -(∑ k ∈ Finset.Ico 1 n, 𝒜 (Rblk k)) := by
      have h0 := hAR
      rw [hsplit_R, map_add, map_sum] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hlow : (1 - δ) * frobNorm R₀ ≤ vecNorm (𝒜 (R₀ + Rblk 0)) := by
      have h1 := (hRIP (R₀ + Rblk 0) hrank_00).1
      have h1d : 0 ≤ 1 - δ := by linarith
      exact le_trans (mul_le_mul_of_nonneg_left hfrob_R0_le h1d) h1
    have hupp : vecNorm (𝒜 (R₀ + Rblk 0)) ≤ (1 + δ) * (Real.sqrt (2 / 3 : ℝ) * frobNorm R₀) := by
      rw [hAR_split]
      have hneg : vecNorm (-(∑ k ∈ Finset.Ico 1 n, 𝒜 (Rblk k))) = vecNorm (∑ k ∈ Finset.Ico 1 n, 𝒜 (Rblk k)) := by
        simpa [neg_one_smul] using vecNorm_smul (-1 : ℝ) (∑ k ∈ Finset.Ico 1 n, 𝒜 (Rblk k))
      rw [hneg]
      calc vecNorm (∑ k ∈ Finset.Ico 1 n, 𝒜 (Rblk k))
          ≤ ∑ k ∈ Finset.Ico 1 n, vecNorm (𝒜 (Rblk k)) := vecNorm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico 1 n, (1 + δ) * frobNorm (Rblk k) := by
            apply Finset.sum_le_sum; intro k _
            exact (hRIP (Rblk k) (by have := hblk_rank k; dsimp only [M] at this; omega)).2
        _ = (1 + δ) * ∑ k ∈ Finset.Ico 1 n, frobNorm (Rblk k) := by rw [← Finset.mul_sum]
        _ ≤ (1 + δ) * (Real.sqrt (2 / 3 : ℝ) * frobNorm R₀) :=
            mul_le_mul_of_nonneg_left htail_sum (by linarith)
    have hconst_pos : (1 + δ) * Real.sqrt (2 / 3 : ℝ) < 1 - δ := by
      have hsq : ((1 + δ) * Real.sqrt (2 / 3 : ℝ)) ^ 2 < (1 - δ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
        nlinarith
      have h1 : 0 ≤ (1 + δ) * Real.sqrt (2 / 3 : ℝ) := by positivity
      have h2 : 0 ≤ 1 - δ := by linarith
      nlinarith
    have hR0_zero : frobNorm R₀ = 0 := by
      by_contra hne
      have hpos : 0 < frobNorm R₀ := lt_of_le_of_ne (frobNorm_nonneg R₀) (Ne.symm hne)
      nlinarith
    have hR0_eq0 : R₀ = 0 := frobNorm_eq_zero.mp hR0_zero
    have hRc_nn0 : nuclearNorm Rc = 0 := by
      have hnn : 0 ≤ nuclearNorm Rc := Finset.sum_nonneg fun j _ => singVal_nonneg Rc j
      rw [hR0_eq0, (nuclearNorm_eq_zero_iff 0).mpr rfl] at hcone
      linarith
    have hRc_eq0 : Rc = 0 := (nuclearNorm_eq_zero_iff Rc).mp hRc_nn0
    have hR_eq0 : R = 0 := by
      have : R = R₀ + Rc := by dsimp only [R₀]; abel
      rw [this, hR0_eq0, hRc_eq0, add_zero]
    exact sub_eq_zero.mp hR_eq0

-- Helper: singVal <= opNorm
private theorem singVal_le_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    singVal A j ≤ opNorm A := by
  have h1 := vecNorm_mulVec_le_opNorm A (rightSingVec A j)
  have hv : vecNorm (rightSingVec A j) = 1 := by
    have hsq : (vecNorm (rightSingVec A j)) ^ 2 = 1 := by
      rw [vecNorm_sq_eq_dot, rightSingVec_orthonormal, if_pos rfl]
    have h2 := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_one] at h2
  have hav : vecNorm (A *ᵥ rightSingVec A j) = singVal A j := by
    have hsq : (vecNorm (A *ᵥ rightSingVec A j)) ^ 2 = (singVal A j) ^ 2 := by
      rw [vecNorm_sq_eq_dot, mulVec_rightSingVec_dot, if_pos rfl]
    have h2 := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_sq (singVal_nonneg A j)] at h2
  rw [hv, mul_one, hav] at h1
  exact h1

private theorem opNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  rw [opNorm_le_iff _ (opNorm A + opNorm B) (add_nonneg (opNorm_nonneg A) (opNorm_nonneg B))]
  intro v
  rw [Matrix.add_mulVec, add_mul]
  exact le_trans (vecNorm_add_le _ _) (add_le_add (vecNorm_mulVec_le_opNorm A v) (vecNorm_mulVec_le_opNorm B v))

private theorem opNorm_smul {m n : ℕ} (c : ℝ) (hc : 0 ≤ c) (A : Matrix (Fin m) (Fin n) ℝ) :
    opNorm (c • A) ≤ c * opNorm A := by
  rw [opNorm_le_iff _ (c * opNorm A) (mul_nonneg hc (opNorm_nonneg A))]
  intro v
  rw [Matrix.smul_mulVec, vecNorm_smul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (vecNorm_mulVec_le_opNorm A v) hc

private theorem convex_finset_sum_le {m n : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (hg : ∀ X Y : Matrix (Fin m) (Fin n) ℝ, ∀ t : ℝ,
      opNorm X ≤ 1 → opNorm Y ≤ 1 → 0 ≤ t → t ≤ 1 →
      g ((1 - t) • X + t • Y) ≤ (1 - t) * g X + t * g Y)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (Z : ι → Matrix (Fin m) (Fin n) ℝ) :
    (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, opNorm (Z i) ≤ 1) →
    ∑ i ∈ s, w i = 1 →
    g (∑ i ∈ s, w i • Z i) ≤ ∑ i ∈ s, w i * g (Z i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => intro _ _ hsum; simp at hsum
  | insert a s ha ih =>
    intro hw hZ hsum
    rw [Finset.sum_insert ha] at hsum ⊢
    rw [Finset.sum_insert ha]
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hZa : opNorm (Z a) ≤ 1 := hZ a (Finset.mem_insert_self a s)
    set t : ℝ := ∑ i ∈ s, w i
    have ht0 : 0 ≤ t := Finset.sum_nonneg fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have ht1 : t ≤ 1 := by linarith
    by_cases htzero : t = 0
    · have hw0 : ∀ i ∈ s, w i = 0 := fun i hi =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => hw j (Finset.mem_insert_of_mem hj))).mp htzero i hi
      have hwa1 : w a = 1 := by linarith
      have hsumZ : ∑ i ∈ s, w i • Z i = 0 := Finset.sum_eq_zero fun i hi => by rw [hw0 i hi, zero_smul]
      have hsumg : ∑ i ∈ s, w i * g (Z i) = 0 := Finset.sum_eq_zero fun i hi => by rw [hw0 i hi, zero_mul]
      rw [hsumZ, hsumg, hwa1, one_smul, one_mul, add_zero, add_zero]
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htzero)
      let w' : ι → ℝ := fun i => w i / t
      have hw'0 : ∀ i ∈ s, 0 ≤ w' i := fun i hi => div_nonneg (hw i (Finset.mem_insert_of_mem hi)) htpos.le
      have hw'1 : ∑ i ∈ s, w' i = 1 := by
        dsimp only [w']; rw [← Finset.sum_div]; exact div_self htzero
      let Y : Matrix (Fin m) (Fin n) ℝ := ∑ i ∈ s, w' i • Z i
      have hY_op : opNorm Y ≤ 1 := by
        rw [opNorm_le_iff _ 1 zero_le_one]
        intro v; rw [one_mul]
        have h1 : vecNorm (Y *ᵥ v) ≤ ∑ i ∈ s, w' i * vecNorm v := by
          dsimp only [Y]; rw [Matrix.sum_mulVec]
          refine le_trans (vecNorm_sum_le s _) (Finset.sum_le_sum fun i hi => ?_)
          rw [Matrix.smul_mulVec, vecNorm_smul, abs_of_nonneg (hw'0 i hi)]
          exact mul_le_mul_of_nonneg_left
            (le_trans (vecNorm_mulVec_le_opNorm (Z i) v)
              (mul_le_of_le_one_left (vecNorm_nonneg v) (hZ i (Finset.mem_insert_of_mem hi))))
            (hw'0 i hi)
        rw [← Finset.sum_mul, hw'1, one_mul] at h1
        exact h1
      have hsplit : w a • Z a + ∑ i ∈ s, w i • Z i = (1 - t) • Z a + t • Y := by
        have hwa' : w a = 1 - t := by linarith
        rw [hwa']; congr 1
        dsimp only [Y]; rw [Finset.smul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [smul_smul]; dsimp only [w']; rw [mul_div_cancel₀ _ htzero]
      rw [hsplit]
      have hstep := hg (Z a) Y t hZa hY_op ht0 ht1
      have hih := ih w' hw'0 (fun i hi => hZ i (Finset.mem_insert_of_mem hi)) hw'1
      have hscale : t * (∑ i ∈ s, w' i * g (Z i)) = ∑ i ∈ s, w i * g (Z i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        dsimp only [w']; field_simp [htzero]
      have hwa' : 1 - t = w a := by linarith
      rw [hwa'] at hstep ⊢
      have hmul := mul_le_mul_of_nonneg_left hih ht0
      rw [hscale] at hmul
      linarith [hstep, hmul]

-- Theorem 2.2 (Fazel): Convex envelope of rank on {X | opNorm X <= 1} is nuclearNorm
def helperProp4 : Prop :=
  ∀ (m n : ℕ),
    (∀ X Y : Matrix (Fin m) (Fin n) ℝ, ∀ t : ℝ,
      opNorm X ≤ 1 → opNorm Y ≤ 1 → 0 ≤ t → t ≤ 1 →
      nuclearNorm ((1 - t) • X + t • Y) ≤ (1 - t) * nuclearNorm X + t * nuclearNorm Y) ∧
    (∀ X : Matrix (Fin m) (Fin n) ℝ, opNorm X ≤ 1 → nuclearNorm X ≤ (X.rank : ℝ)) ∧
    (∀ g : Matrix (Fin m) (Fin n) ℝ → ℝ,
      (∀ X Y : Matrix (Fin m) (Fin n) ℝ, ∀ t : ℝ,
        opNorm X ≤ 1 → opNorm Y ≤ 1 → 0 ≤ t → t ≤ 1 →
        g ((1 - t) • X + t • Y) ≤ (1 - t) * g X + t * g Y) →
      (∀ X : Matrix (Fin m) (Fin n) ℝ, opNorm X ≤ 1 → g X ≤ (X.rank : ℝ)) →
      ∀ X : Matrix (Fin m) (Fin n) ℝ, opNorm X ≤ 1 → g X ≤ nuclearNorm X)

set_option maxHeartbeats 1000000 in
theorem helperProof4 : helperProp4 := by
  intro m n
  refine ⟨?_, ?_, ?_⟩
  · intro X Y t _ _ ht0 ht1
    refine le_trans (nuclearNorm_add_le _ _) ?_
    rw [nuclearNorm_smul (1 - t) (by linarith) X, nuclearNorm_smul t ht0 Y]
  · intro X hX
    rw [rank_eq_card_singVal_ne_zero X]
    let S := Finset.univ.filter (fun j : Fin n => singVal X j ≠ 0)
    have hsum : nuclearNorm X = ∑ j ∈ S, singVal X j := by
      unfold nuclearNorm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => singVal X j ≠ 0)]
      have hz : ∑ j ∈ Finset.univ.filter (fun j => ¬ singVal X j ≠ 0), singVal X j = 0 :=
        Finset.sum_eq_zero fun j hj => by simp at hj; exact hj
      rw [hz, add_zero]
    rw [hsum]
    calc ∑ j ∈ S, singVal X j ≤ ∑ _j ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => le_trans (singVal_le_opNorm X j) hX
      _ = (S.card : ℝ) := by simp
  · intro g hconv hle X hX
    let e : Equiv.Perm (Fin n) := Tuple.sort (fun j : Fin n => -(singVal X j))
    have he_anti : ∀ i j : Fin n, i ≤ j → singVal X (e j) ≤ singVal X (e i) := by
      intro i j hij
      have h := Tuple.monotone_sort (fun k : Fin n => -(singVal X k)) hij
      simp only [Function.comp_apply, neg_le_neg_iff] at h
      exact h
    let s : ℕ → ℝ := fun k => if h : k < n then singVal X (e ⟨k, h⟩) else 0
    have hs_anti : ∀ k : ℕ, s (k + 1) ≤ s k := by
      intro k
      dsimp only [s]
      split_ifs with h1 h2
      · exact he_anti ⟨k, h2⟩ ⟨k + 1, h1⟩ (Nat.le_succ k)
      · omega
      · exact singVal_nonneg X _
      · exact le_rfl
    have hs0_le : s 0 ≤ 1 := by
      dsimp only [s]; split_ifs with h0
      · exact le_trans (singVal_le_opNorm X _) hX
      · norm_num
    let w : ℕ → ℝ := fun k => if k = 0 then 1 - s 0 else s (k - 1) - s k
    let Z : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k =>
      ∑ j ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)).map e.toEmbedding,
        Matrix.vecMulVec (leftSingVec X j) (rightSingVec X j)
    have hw_nn : ∀ k ∈ Finset.range (n + 1), 0 ≤ w k := by
      intro k _
      by_cases h0 : k = 0
      · simp only [w, h0, ↓reduceIte]; linarith
      · simp only [w, h0, ↓reduceIte]
        have h1 := hs_anti (k - 1)
        have hk : k - 1 + 1 = k := by omega
        rw [hk] at h1; linarith
    have hw_sum : ∑ k ∈ Finset.range (n + 1), w k = 1 := by
      have htele : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), w k = 1 - s N := by
        intro N
        induction N with
        | zero => simp [w]
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          simp [w]
      rw [htele n]
      have hsn : s n = 0 := by simp [s]
      rw [hsn, sub_zero]
    have hZ_op : ∀ k ∈ Finset.range (n + 1), opNorm (Z k) ≤ 1 := fun k _ =>
      opNorm_svd_subsum_le_one X _
    have hZ_rank : ∀ k ∈ Finset.range (n + 1), ((Z k).rank : ℝ) ≤ (k : ℝ) := by
      intro k _
      have hr : (Z k).rank ≤ k := by
        dsimp only [Z]
        calc (∑ j ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)).map e.toEmbedding,
                Matrix.vecMulVec (leftSingVec X j) (rightSingVec X j)).rank
            ≤ ∑ j ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)).map e.toEmbedding,
                (Matrix.vecMulVec (leftSingVec X j) (rightSingVec X j)).rank := rank_sum_le_aux _ _
          _ ≤ ∑ _j ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)).map e.toEmbedding, 1 :=
              Finset.sum_le_sum fun j _ => Matrix.rank_vecMulVec_le _ _
          _ = (Finset.univ.filter (fun i : Fin n => i.val < k)).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_map]
          _ ≤ k := by
              have hsub : (Finset.univ.filter (fun i : Fin n => i.val < k)).image Fin.val ⊆ Finset.range k := by
                intro x hx; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                obtain ⟨i, hi, rfl⟩ := hx; exact Finset.mem_range.mpr hi
              have hc := Finset.card_le_card hsub
              rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hc
      exact_mod_cast hr
    have hX_eq : X = ∑ k ∈ Finset.range (n + 1), w k • Z k := by
      conv_lhs => rw [svd_eq_sum X]
      rw [← Equiv.sum_comp e]
      have hsum_Z : ∑ k ∈ Finset.range (n + 1), w k • Z k =
          ∑ i : Fin n, (∑ k ∈ Finset.Ico (i.val + 1) (n + 1), w k) •
            Matrix.vecMulVec (leftSingVec X (e i)) (rightSingVec X (e i)) := by
        dsimp only [Z]
        simp_rw [Finset.sum_map, Equiv.toEmbedding_apply, Finset.smul_sum]
        have hite : ∀ k, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
            w k • Matrix.vecMulVec (leftSingVec X (e i)) (rightSingVec X (e i)) =
            ∑ i : Fin n, if i.val < k then w k • Matrix.vecMulVec (leftSingVec X (e i)) (rightSingVec X (e i)) else 0 :=
          fun k => Finset.sum_filter (fun i : Fin n => i.val < k)
            (fun i => w k • Matrix.vecMulVec (leftSingVec X (e i)) (rightSingVec X (e i)))
        simp_rw [hite]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_smul]
        rw [← Finset.sum_filter]
        congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hsum_Z]
      apply Finset.sum_congr rfl; intro i _
      congr 1
      have htail : ∑ k ∈ Finset.Ico (i.val + 1) (n + 1), w k = s i.val := by
        have hadd := Finset.sum_range_add_sum_Ico w (show i.val + 1 ≤ n + 1 by omega)
        have htele : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), w k = 1 - s N := by
          intro N; induction N with
          | zero => simp [w]
          | succ N ih => rw [Finset.sum_range_succ, ih]; simp [w]
        rw [htele i.val, htele n] at hadd
        have hsn : s n = 0 := by simp [s]
        rw [hsn, sub_zero] at hadd
        linarith
      rw [htail]; simp [s, i.isLt]
    have hnn_eq : ∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) = nuclearNorm X := by
      unfold nuclearNorm
      rw [← Equiv.sum_comp e]
      have habel : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), w k * (k : ℝ) =
          (∑ i ∈ Finset.range N, s i) - (N : ℝ) * s N := by
        intro N
        induction N with
        | zero => simp [w]
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          simp only [w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          push_cast; ring
      rw [habel n]
      have hsn : s n = 0 := by simp [s]
      rw [hsn, mul_zero, sub_zero]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro i _
      simp [s, i.isLt]
    conv_lhs => rw [hX_eq]
    calc g (∑ k ∈ Finset.range (n + 1), w k • Z k)
        ≤ ∑ k ∈ Finset.range (n + 1), w k * g (Z k) :=
          convex_finset_sum_le g hconv (Finset.range (n + 1)) w Z hw_nn hZ_op hw_sum
      _ ≤ ∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
            (le_trans (hle (Z k) (hZ_op k hk)) (hZ_rank k hk)) (hw_nn k hk)
      _ = nuclearNorm X := hnn_eq

-- Lemma 4.4: Subspace perturbation of RIP constant
def helperProp8 : Prop :=
  ∀ (D p : ℕ) (𝒜 : Matrix (Fin p) (Fin D) ℝ)
    (U₁ U₂ : Submodule ℝ (Fin D → ℝ))
    (P₁ P₂ : Matrix (Fin D) (Fin D) ℝ) (δ : ℝ),
    0 < δ → δ < 1 →
    (∀ v : Fin D → ℝ, P₁ *ᵥ v ∈ U₁) →
    (∀ y ∈ U₂, P₂ *ᵥ y = y) →
    opNorm P₁ ≤ 1 →
    (∀ x ∈ U₁, (1 - δ) * vecNorm x ≤ vecNorm (𝒜 *ᵥ x) ∧ vecNorm (𝒜 *ᵥ x) ≤ (1 + δ) * vecNorm x) →
    let δ' : ℝ := δ + (1 + opNorm 𝒜) * opNorm (P₁ - P₂)
    ∀ y ∈ U₂, (1 - δ') * vecNorm y ≤ vecNorm (𝒜 *ᵥ y) ∧ vecNorm (𝒜 *ᵥ y) ≤ (1 + δ') * vecNorm y

set_option maxHeartbeats 1000000 in
theorem helperProof8 : helperProp8 := by
  intro D p 𝒜 U₁ U₂ P₁ P₂ δ hδ0 hδ1 hP₁_mem hP₂_id hP₁_op hRIP
  dsimp only
  intro y hy
  have hdecomp : y = P₁ *ᵥ y - (P₁ - P₂) *ᵥ y := by
    rw [Matrix.sub_mulVec, hP₂_id y hy]; abel
  have hP₁y_le : vecNorm (P₁ *ᵥ y) ≤ vecNorm y :=
    le_trans (vecNorm_mulVec_le_opNorm P₁ y) (mul_le_of_le_one_left (vecNorm_nonneg y) hP₁_op)
  have hdiff_le : vecNorm ((P₁ - P₂) *ᵥ y) ≤ opNorm (P₁ - P₂) * vecNorm y :=
    vecNorm_mulVec_le_opNorm (P₁ - P₂) y
  have hAdiff_le : vecNorm (𝒜 *ᵥ ((P₁ - P₂) *ᵥ y)) ≤ opNorm 𝒜 * (opNorm (P₁ - P₂) * vecNorm y) :=
    le_trans (vecNorm_mulVec_le_opNorm 𝒜 _) (mul_le_mul_of_nonneg_left hdiff_le (opNorm_nonneg 𝒜))
  have hrip1 := hRIP (P₁ *ᵥ y) (hP₁_mem y)
  have hA_decomp : 𝒜 *ᵥ y = 𝒜 *ᵥ (P₁ *ᵥ y) - 𝒜 *ᵥ ((P₁ - P₂) *ᵥ y) := by
    conv_lhs => rw [hdecomp]
    rw [Matrix.mulVec_sub]
  constructor
  · have htri : vecNorm (𝒜 *ᵥ (P₁ *ᵥ y)) - vecNorm (𝒜 *ᵥ ((P₁ - P₂) *ᵥ y)) ≤ vecNorm (𝒜 *ᵥ y) := by
      rw [hA_decomp]; exact vecNorm_sub_ge _ _
    have hP₁_low : vecNorm y - opNorm (P₁ - P₂) * vecNorm y ≤ vecNorm (P₁ *ᵥ y) := by
      have h1 : vecNorm y ≤ vecNorm (P₁ *ᵥ y) + vecNorm ((P₁ - P₂) *ᵥ y) := by
        have h2 : y = P₁ *ᵥ y + -((P₁ - P₂) *ᵥ y) := by rw [← sub_eq_add_neg]; exact hdecomp
        conv_lhs => rw [h2]
        have hneg : vecNorm (-((P₁ - P₂) *ᵥ y)) = vecNorm ((P₁ - P₂) *ᵥ y) := by
          simpa [neg_one_smul] using vecNorm_smul (-1 : ℝ) ((P₁ - P₂) *ᵥ y)
        rw [← hneg]; exact vecNorm_add_le _ _
      linarith
    have h1d : 0 ≤ 1 - δ := by linarith
    have h1 : (1 - δ) * (vecNorm y - opNorm (P₁ - P₂) * vecNorm y) ≤ (1 - δ) * vecNorm (P₁ *ᵥ y) :=
      mul_le_mul_of_nonneg_left hP₁_low h1d
    have h2 : 0 ≤ δ * (opNorm (P₁ - P₂) * vecNorm y) :=
      mul_nonneg hδ0.le (mul_nonneg (opNorm_nonneg _) (vecNorm_nonneg _))
    linarith
  · have htri : vecNorm (𝒜 *ᵥ y) ≤ vecNorm (𝒜 *ᵥ (P₁ *ᵥ y)) + vecNorm (𝒜 *ᵥ ((P₁ - P₂) *ᵥ y)) := by
      rw [hA_decomp, sub_eq_add_neg]
      have hneg : vecNorm (-(𝒜 *ᵥ ((P₁ - P₂) *ᵥ y))) = vecNorm (𝒜 *ᵥ ((P₁ - P₂) *ᵥ y)) := by
        simpa [neg_one_smul] using vecNorm_smul (-1 : ℝ) (𝒜 *ᵥ ((P₁ - P₂) *ᵥ y))
      rw [← hneg]; exact vecNorm_add_le _ _
    have h1 : (1 + δ) * vecNorm (P₁ *ᵥ y) ≤ (1 + δ) * vecNorm y :=
      mul_le_mul_of_nonneg_left hP₁y_le (by linarith)
    have h2 : 0 ≤ opNorm (P₁ - P₂) * vecNorm y := mul_nonneg (opNorm_nonneg _) (vecNorm_nonneg _)
    linarith

-- Helper: frobNorm (Y * R) <= opNorm Y * frobNorm R and Cauchy-Schwarz for frobInner
private theorem frobInner_le_frobNorm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B ≤ frobNorm A * frobNorm B := by
  have hsq : (frobInner A B) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [mul_pow, frobNorm_sq, frobNorm_sq, frobInner_eq_sum, frobInner_eq_sum, frobInner_eq_sum]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin n))
      (fun p => A p.1 p.2) (fun p => B p.1 p.2)
    simpa only [Fintype.sum_prod_type, sq] using h1
  have h2 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))] at h2
  exact le_trans (le_abs_self _) h2

private theorem frobNorm_mul_le_opNorm_mul_frobNorm {m n r : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin r) ℝ) :
    frobNorm (Y * R) ≤ opNorm Y * frobNorm R := by
  have hsq : (frobNorm (Y * R)) ^ 2 ≤ (opNorm Y * frobNorm R) ^ 2 := by
    rw [mul_pow, frobNorm_sq, frobNorm_sq, frobInner_eq_sum, frobInner_eq_sum]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => R i j * R i j), Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have hcol : ∑ i : Fin m, (Y * R) i k * (Y * R) i k = (vecNorm (Y *ᵥ fun j => R j k)) ^ 2 := by
      rw [vecNorm_sq]; apply Finset.sum_congr rfl; intro i _
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, sq]
    have hrcol : ∑ j : Fin n, R j k * R j k = (vecNorm (fun j => R j k)) ^ 2 := by
      rw [vecNorm_sq]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hcol, hrcol, ← mul_pow]
    have hle := vecNorm_mulVec_le_opNorm Y (fun j => R j k)
    nlinarith [vecNorm_nonneg (Y *ᵥ fun j => R j k),
      mul_nonneg (opNorm_nonneg Y) (vecNorm_nonneg (fun j => R j k))]
  have h2 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (mul_nonneg (opNorm_nonneg Y) (frobNorm_nonneg R))] at h2

-- Lemma 5.1: Equivalence of nonconvex quadratic factorization and nuclear norm minimization
-- [REPAIR] NOTATION_CORRECTION: X₀ below denotes an optimal feasible matrix of
-- the nuclear-norm problem, not merely a feasible low-rank matrix. The paragraph
-- immediately before Lemma 5.1 requires r to dominate the rank of that optimum,
-- and the converse proof explicitly uses its SVD and denotes it X*. This makes
-- the printed X₀/X* mismatch explicit rather than silently adding optimality.
-- [REPAIR] CONSERVATIVE_GENERALIZATION: All natural matrix dimensions are
-- allowed, including tall matrices and empty dimensions; the same variational
-- identity holds and includes the paper's nonempty m ≤ n convention.
def claim_1 : Prop :=
  ∀ (m n p r : ℕ) (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] (Fin p → ℝ))
    (b : Fin p → ℝ) (X₀ : Matrix (Fin m) (Fin n) ℝ),
    𝒜 X₀ = b →
    (∀ X : Matrix (Fin m) (Fin n) ℝ, 𝒜 X = b → nuclearNorm X₀ ≤ nuclearNorm X) →
    X₀.rank ≤ r →
    (∀ (L : Matrix (Fin m) (Fin r) ℝ) (R : Matrix (Fin n) (Fin r) ℝ),
      𝒜 (L * Rᵀ) = b → nuclearNorm X₀ ≤ (1 / 2 : ℝ) * ((frobNorm L) ^ 2 + (frobNorm R) ^ 2)) ∧
    (∃ (L : Matrix (Fin m) (Fin r) ℝ) (R : Matrix (Fin n) (Fin r) ℝ),
      𝒜 (L * Rᵀ) = b ∧ (1 / 2 : ℝ) * ((frobNorm L) ^ 2 + (frobNorm R) ^ 2) = nuclearNorm X₀)

set_option maxHeartbeats 1000000 in
theorem prove_claim_1 : claim_1 := by
  intro m n p r 𝒜 b X₀ hX₀_feas hX₀_min hrank
  constructor
  · intro L R hLR
    have hopt := hX₀_min (L * Rᵀ) hLR
    have hbound : nuclearNorm (L * Rᵀ) ≤ (1 / 2 : ℝ) * ((frobNorm L) ^ 2 + (frobNorm R) ^ 2) := by
      rw [← frobInner_polarWitness (L * Rᵀ)]
      set Y := polarWitness (L * Rᵀ)
      have hY : opNorm Y ≤ 1 := polarWitness_opNorm_le_one (L * Rᵀ)
      have hrew : frobInner (L * Rᵀ) Y = frobInner L (Y * R) := by
        unfold frobInner
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_cycle, Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      rw [hrew]
      have h1 := frobInner_le_frobNorm L (Y * R)
      have h2 := frobNorm_mul_le_opNorm_mul_frobNorm Y R
      have h3 : frobNorm (Y * R) ≤ frobNorm R :=
        le_trans h2 (mul_le_of_le_one_left (frobNorm_nonneg R) hY)
      have h4 : frobNorm L * frobNorm (Y * R) ≤ frobNorm L * frobNorm R :=
        mul_le_mul_of_nonneg_left h3 (frobNorm_nonneg L)
      have h5 : frobNorm L * frobNorm R ≤ (1 / 2 : ℝ) * ((frobNorm L) ^ 2 + (frobNorm R) ^ 2) := by
        nlinarith [sq_nonneg (frobNorm L - frobNorm R)]
      linarith
    linarith
  · -- Construct explicit L, R of width r from the nonzero singular values of X₀
    let S := Finset.univ.filter (fun j : Fin n => singVal X₀ j ≠ 0)
    have hScard : S.card ≤ r := by rwa [← rank_eq_card_singVal_ne_zero X₀]
    by_cases hS0 : S.card = 0
    · have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
      have hX₀_zero : X₀ = 0 := by
        apply (nuclearNorm_eq_zero_iff X₀).mp
        unfold nuclearNorm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => singVal X₀ j ≠ 0)]
        have h1 : ∑ j ∈ S, singVal X₀ j = 0 := by rw [hSempty, Finset.sum_empty]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ singVal X₀ j ≠ 0), singVal X₀ j = 0 :=
          Finset.sum_eq_zero fun j hj => by simp at hj; exact hj
        change (∑ j ∈ S, singVal X₀ j) + _ = 0
        rw [h1, h2, add_zero]
      refine ⟨0, 0, by simp [hX₀_zero, ← hX₀_feas], ?_⟩
      rw [hX₀_zero, (nuclearNorm_eq_zero_iff 0).mpr rfl]
      simp [frobNorm, frobInner]
    · have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS0
      let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let L : Matrix (Fin m) (Fin r) ℝ := fun i k =>
        if h : k.val < S.card then Real.sqrt (singVal X₀ (eS ⟨k.val, h⟩).1) * leftSingVec X₀ (eS ⟨k.val, h⟩).1 i else 0
      let R : Matrix (Fin n) (Fin r) ℝ := fun j k =>
        if h : k.val < S.card then Real.sqrt (singVal X₀ (eS ⟨k.val, h⟩).1) * rightSingVec X₀ (eS ⟨k.val, h⟩).1 j else 0
      have hsum_fin : ∀ (f : Fin S.card → ℝ),
          ∑ k : Fin r, (if h : k.val < S.card then f ⟨k.val, h⟩ else 0) = ∑ t : Fin S.card, f t := by
        intro f
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r => k.val < S.card)]
        have hz : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ¬ k.val < S.card),
            (if h : k.val < S.card then f ⟨k.val, h⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp only [Finset.mem_filter] at hk; simp [hk.2]
        rw [hz, add_zero]
        refine Finset.sum_nbij' (fun k => if h : k.val < S.card then ⟨k.val, h⟩ else ⟨0, hSpos⟩)
          (fun t => ⟨t.val, lt_of_lt_of_le t.isLt hScard⟩) ?_ ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_univ _
        · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩
        · intro k hk; simp only [Finset.mem_filter] at hk; ext; simp [hk.2]
        · intro t _; ext; simp [t.isLt]
        · intro k hk; simp only [Finset.mem_filter] at hk; simp [hk.2]
      have hsum_eS : ∀ (g : Fin n → ℝ), ∑ t : Fin S.card, g (eS t).1 = ∑ j ∈ S, g j := by
        intro g
        have h1 : ∑ t : Fin S.card, g (eS t).1 = ∑ x : S, g x.1 :=
          Equiv.sum_comp eS (fun x : S => g x.1)
        rw [h1, Finset.sum_coe_sort S]
      have hLR : L * Rᵀ = X₀ := by
        conv_rhs => rw [svd_eq_sum X₀]
        have hsumS : ∑ j : Fin n, singVal X₀ j • Matrix.vecMulVec (leftSingVec X₀ j) (rightSingVec X₀ j) =
            ∑ j ∈ S, singVal X₀ j • Matrix.vecMulVec (leftSingVec X₀ j) (rightSingVec X₀ j) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => singVal X₀ j ≠ 0)]
          have hz : ∑ j ∈ Finset.univ.filter (fun j => ¬ singVal X₀ j ≠ 0),
              singVal X₀ j • Matrix.vecMulVec (leftSingVec X₀ j) (rightSingVec X₀ j) = 0 :=
            Finset.sum_eq_zero fun j hj => by simp at hj; simp [hj]
          rw [hz, add_zero]
        rw [hsumS]
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul]
        dsimp only [L, R]
        have hpt : ∀ k : Fin r,
            (if h : k.val < S.card then Real.sqrt (singVal X₀ (eS ⟨k.val, h⟩).1) * leftSingVec X₀ (eS ⟨k.val, h⟩).1 a else 0) *
            (if h : k.val < S.card then Real.sqrt (singVal X₀ (eS ⟨k.val, h⟩).1) * rightSingVec X₀ (eS ⟨k.val, h⟩).1 b else 0) =
            if h : k.val < S.card then singVal X₀ (eS ⟨k.val, h⟩).1 * (leftSingVec X₀ (eS ⟨k.val, h⟩).1 a * rightSingVec X₀ (eS ⟨k.val, h⟩).1 b) else 0 := by
          intro k; split_ifs with hlt
          · have hsq : Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1) * Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1) =
                singVal X₀ (eS ⟨k.val, hlt⟩).1 := Real.mul_self_sqrt (singVal_nonneg X₀ _)
            calc Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1) * leftSingVec X₀ (eS ⟨k.val, hlt⟩).1 a *
                  (Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1) * rightSingVec X₀ (eS ⟨k.val, hlt⟩).1 b)
                = (Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1) * Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1)) *
                  (leftSingVec X₀ (eS ⟨k.val, hlt⟩).1 a * rightSingVec X₀ (eS ⟨k.val, hlt⟩).1 b) := by ring
              _ = _ := by rw [hsq]
          · simp
        simp_rw [hpt]
        rw [hsum_fin (fun t => singVal X₀ (eS t).1 * (leftSingVec X₀ (eS t).1 a * rightSingVec X₀ (eS t).1 b)),
          hsum_eS (fun j => singVal X₀ j * (leftSingVec X₀ j a * rightSingVec X₀ j b))]
      have hL_sq : (frobNorm L) ^ 2 = nuclearNorm X₀ := by
        rw [frobNorm_sq, frobInner_eq_sum, Finset.sum_comm]
        have hterm : ∀ k : Fin r, ∑ a : Fin m, L a k * L a k =
            if h : k.val < S.card then singVal X₀ (eS ⟨k.val, h⟩).1 else 0 := by
          intro k; dsimp only [L]; split_ifs with hlt
          · have h1 : ∑ a : Fin m,
                Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1) * leftSingVec X₀ (eS ⟨k.val, hlt⟩).1 a *
                (Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1) * leftSingVec X₀ (eS ⟨k.val, hlt⟩).1 a) =
                (Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1) * Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1)) *
                (leftSingVec X₀ (eS ⟨k.val, hlt⟩).1 ⬝ᵥ leftSingVec X₀ (eS ⟨k.val, hlt⟩).1) := by
              simp only [dotProduct]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
            rw [h1, Real.mul_self_sqrt (singVal_nonneg X₀ _), leftSingVec_orthonormal,
              if_pos ⟨rfl, (Finset.mem_filter.mp (eS ⟨k.val, hlt⟩).2).2⟩, mul_one]
          · simp
        simp_rw [hterm]
        rw [hsum_fin (fun t => singVal X₀ (eS t).1), hsum_eS (fun j => singVal X₀ j)]
        unfold nuclearNorm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => singVal X₀ j ≠ 0)]
        have hz2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ singVal X₀ j ≠ 0), singVal X₀ j = 0 :=
          Finset.sum_eq_zero fun j hj => by simp at hj; exact hj
        rw [hz2, add_zero]
      have hR_sq : (frobNorm R) ^ 2 = nuclearNorm X₀ := by
        rw [frobNorm_sq, frobInner_eq_sum, Finset.sum_comm]
        have hterm : ∀ k : Fin r, ∑ a : Fin n, R a k * R a k =
            if h : k.val < S.card then singVal X₀ (eS ⟨k.val, h⟩).1 else 0 := by
          intro k; dsimp only [R]; split_ifs with hlt
          · have h1 : ∑ a : Fin n,
                Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1) * rightSingVec X₀ (eS ⟨k.val, hlt⟩).1 a *
                (Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1) * rightSingVec X₀ (eS ⟨k.val, hlt⟩).1 a) =
                (Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1) * Real.sqrt (singVal X₀ (eS ⟨k.val, hlt⟩).1)) *
                (rightSingVec X₀ (eS ⟨k.val, hlt⟩).1 ⬝ᵥ rightSingVec X₀ (eS ⟨k.val, hlt⟩).1) := by
              simp only [dotProduct]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
            rw [h1, Real.mul_self_sqrt (singVal_nonneg X₀ _), rightSingVec_orthonormal, if_pos rfl, mul_one]
          · simp
        simp_rw [hterm]
        rw [hsum_fin (fun t => singVal X₀ (eS t).1), hsum_eS (fun j => singVal X₀ j)]
        unfold nuclearNorm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => singVal X₀ j ≠ 0)]
        have hz2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ singVal X₀ j ≠ 0), singVal X₀ j = 0 :=
          Finset.sum_eq_zero fun j hj => by simp at hj; exact hj
        rw [hz2, add_zero]
      refine ⟨L, R, by rw [hLR, hX₀_feas], by rw [hL_sq, hR_sq]; ring⟩

-- Block PSD predicate for SDP (2.11): [[W₁, X], [Xᵀ, W₂]] ⪰ 0
def BlockPSD {m n : ℕ} (W₁ : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin m) (Fin n) ℝ)
    (W₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  W₁ᵀ = W₁ ∧ W₂ᵀ = W₂ ∧
  ∀ (u : Fin m → ℝ) (v : Fin n → ℝ),
    0 ≤ u ⬝ᵥ (W₁ *ᵥ u) + 2 * (u ⬝ᵥ (X *ᵥ v)) + v ⬝ᵥ (W₂ *ᵥ v)

-- Theorem 5.3: Primal-dual SDP optimality from stationarity + dual feasibility
def helperProp10 : Prop :=
  ∀ (m n p r : ℕ) (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] (Fin p → ℝ))
    (𝒜star : (Fin p → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (b : Fin p → ℝ)
    (Lstar : Matrix (Fin m) (Fin r) ℝ) (Rstar : Matrix (Fin n) (Fin r) ℝ) (ystar : Fin p → ℝ),
    (∀ X z, frobInner X (𝒜star z) = (𝒜 X) ⬝ᵥ z) →
    Lstar = 𝒜star ystar * Rstar →
    Rstar = (𝒜star ystar)ᵀ * Lstar →
    𝒜 (Lstar * Rstarᵀ) = b →
    opNorm (𝒜star ystar) ≤ 1 →
    BlockPSD (Lstar * Lstarᵀ) (Lstar * Rstarᵀ) (Rstar * Rstarᵀ) ∧
    (∀ (X : Matrix (Fin m) (Fin n) ℝ) (W₁ : Matrix (Fin m) (Fin m) ℝ) (W₂ : Matrix (Fin n) (Fin n) ℝ),
      BlockPSD W₁ X W₂ → 𝒜 X = b →
      (1 / 2 : ℝ) * ((Lstar * Lstarᵀ).trace + (Rstar * Rstarᵀ).trace) ≤
        (1 / 2 : ℝ) * (W₁.trace + W₂.trace)) ∧
    (∀ z : Fin p → ℝ, opNorm (𝒜star z) ≤ 1 → b ⬝ᵥ z ≤ b ⬝ᵥ ystar)

set_option maxHeartbeats 1000000 in
theorem helperProof10 : helperProp10 := by
  intro m n p r 𝒜 𝒜star b Lstar Rstar ystar hadj hstatL hstatR hfeas hdual
  have hweak : ∀ (X : Matrix (Fin m) (Fin n) ℝ) (W₁ : Matrix (Fin m) (Fin m) ℝ)
      (W₂ : Matrix (Fin n) (Fin n) ℝ) (z : Fin p → ℝ),
      BlockPSD W₁ X W₂ → 𝒜 X = b → opNorm (𝒜star z) ≤ 1 →
      b ⬝ᵥ z ≤ (1 / 2 : ℝ) * (W₁.trace + W₂.trace) := by
    intro X W₁ W₂ z ⟨hW₁s, hW₂s, hpsd⟩ hX hz
    -- First show 2 * nuclearNorm X <= W₁.trace + W₂.trace
    have htr_ge : 2 * nuclearNorm X ≤ W₁.trace + W₂.trace := by
      -- Extend {u_j} to trace bound via spectral theorem on W₁ and W₂:
      -- Use psd on (leftSingVec X j, -rightSingVec X j) summed over j
      have hterm : ∀ j : Fin n, 2 * singVal X j ≤
          leftSingVec X j ⬝ᵥ (W₁ *ᵥ leftSingVec X j) + rightSingVec X j ⬝ᵥ (W₂ *ᵥ rightSingVec X j) := by
        intro j
        have h0 := hpsd (leftSingVec X j) (-rightSingVec X j)
        rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
          mulVec_rightSingVec_eq, dotProduct_smul, smul_eq_mul, leftSingVec_orthonormal] at h0
        by_cases hs : singVal X j = 0
        · simp only [hs, ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_zero, neg_zero] at h0 ⊢
          linarith
        · simp only [hs, ne_eq, not_false_eq_true, and_self, ↓reduceIte, mul_one] at h0
          linarith
      have hsum_ge := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_ge
      -- Bound ∑ j, u_jᵀ W₁ u_j ≤ tr(W₁) and ∑ j, v_jᵀ W₂ v_j = tr(W₂)
      have hW₂_eq : ∑ j : Fin n, rightSingVec X j ⬝ᵥ (W₂ *ᵥ rightSingVec X j) = W₂.trace := by
        let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun a j => rightSingVec X j a)
        have hVtV : Vᵀ * V = 1 := by
          ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, V]
          exact rightSingVec_orthonormal X i j
        have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hVtV
        have htr : (Vᵀ * W₂ * V).trace = W₂.trace := by
          rw [Matrix.trace_mul_cycle, hVVt, Matrix.one_mul]
        rw [← htr]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, dotProduct, Matrix.mulVec, V]
        apply Finset.sum_congr rfl; intro j _
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro c _; ring
      have hW₁_le : ∑ j : Fin n, leftSingVec X j ⬝ᵥ (W₁ *ᵥ leftSingVec X j) ≤ W₁.trace := by
        -- Let P = ∑ j, u_j u_jᵀ; P is symmetric idempotent, so (1 - P) = (1 - P)ᵀ (1 - P),
        -- and W₁ is PSD (from hpsd u 0), so tr((1 - P)ᵀ W₁ (1 - P)) ≥ 0!
        have hW₁_psd : ∀ u : Fin m → ℝ, 0 ≤ u ⬝ᵥ (W₁ *ᵥ u) := by
          intro u; have h0 := hpsd u 0; simp at h0; exact h0
        let P : Matrix (Fin m) (Fin m) ℝ :=
          ∑ j : Fin n, Matrix.vecMulVec (leftSingVec X j) (leftSingVec X j)
        have hPsym : Pᵀ = P := by simp only [P, Matrix.transpose_sum, Matrix.transpose_vecMulVec]
        have hPidem : P * P = P := by
          simp only [P, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          by_cases hi : singVal X i = 0
          · simp [leftSingVec, hi]
          · rw [Finset.sum_eq_single i]
            · rw [vecMulVec_mul_vecMulVec, leftSingVec_orthonormal, if_pos ⟨rfl, hi⟩, one_smul]
            · intro j _ hji; rw [vecMulVec_mul_vecMulVec, leftSingVec_orthonormal]; simp [hji]
            · intro hni; exact absurd (Finset.mem_univ i) hni
        have htrP : (P * W₁).trace = ∑ j : Fin n, leftSingVec X j ⬝ᵥ (W₁ *ᵥ leftSingVec X j) := by
          dsimp only [P]; rw [Matrix.sum_mul, Matrix.trace_sum]
          apply Finset.sum_congr rfl; intro j _
          have h1 : (Matrix.vecMulVec (leftSingVec X j) (leftSingVec X j) * W₁).trace =
              frobInner (Matrix.vecMulVec (leftSingVec X j) (leftSingVec X j)) W₁ := by
            unfold frobInner; rw [Matrix.transpose_vecMulVec]
          rw [h1, frobInner_vecMulVec]
        have hrem_nn : 0 ≤ (((1 : Matrix (Fin m) (Fin m) ℝ) - P)ᵀ * W₁ * ((1 : Matrix (Fin m) (Fin m) ℝ) - P)).trace := by
          simp only [Matrix.trace, Matrix.diag]
          apply Finset.sum_nonneg; intro i _
          let Q : Matrix (Fin m) (Fin m) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ) - P
          let u : Fin m → ℝ := fun a => Q a i
          have hqi : (Qᵀ * W₁ * Q) i i = u ⬝ᵥ (W₁ *ᵥ u) := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, u]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro c _; ring
          change 0 ≤ (Qᵀ * W₁ * Q) i i
          rw [hqi]; exact hW₁_psd u
        have hrem_eq : (((1 : Matrix (Fin m) (Fin m) ℝ) - P)ᵀ * W₁ * ((1 : Matrix (Fin m) (Fin m) ℝ) - P)).trace =
            W₁.trace - (P * W₁).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.transpose_sub, Matrix.transpose_one, hPsym]
          have h1 : ((1 : Matrix (Fin m) (Fin m) ℝ) - P) * ((1 : Matrix (Fin m) (Fin m) ℝ) - P) = 1 - P := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hPidem]; abel
          rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
        have h0 : 0 ≤ W₁.trace - (P * W₁).trace := by rw [← hrem_eq]; exact hrem_nn
        linarith [h0, htrP]
      unfold nuclearNorm
      linarith
    have hdual_le : b ⬝ᵥ z ≤ nuclearNorm X := by
      rw [← hX, ← hadj X z]
      exact le_trans (frobInner_le_nuclearNorm_mul_opNorm X (𝒜star z))
        (mul_le_of_le_one_right (Finset.sum_nonneg fun j _ => singVal_nonneg X j) hz)
    linarith
  have hgap : b ⬝ᵥ ystar = (1 / 2 : ℝ) * ((Lstar * Lstarᵀ).trace + (Rstar * Rstarᵀ).trace) := by
    have hL_eq : b ⬝ᵥ ystar = (Lstar * Lstarᵀ).trace := by
      rw [← hfeas, ← hadj (Lstar * Rstarᵀ) ystar]
      unfold frobInner
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_cycle, ← hstatL]
    have hR_eq : b ⬝ᵥ ystar = (Rstar * Rstarᵀ).trace := by
      rw [← hfeas, ← hadj (Lstar * Rstarᵀ) ystar]
      unfold frobInner
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have ht : Lstarᵀ * 𝒜star ystar = Rstarᵀ := by
        have := congr_arg Matrix.transpose hstatR
        simpa [Matrix.transpose_mul] using this.symm
      rw [ht]
    linarith
  have hpsd_star : BlockPSD (Lstar * Lstarᵀ) (Lstar * Rstarᵀ) (Rstar * Rstarᵀ) := by
    refine ⟨by simp [Matrix.transpose_mul], by simp [Matrix.transpose_mul], fun u v => ?_⟩
    have h1 : u ⬝ᵥ ((Lstar * Lstarᵀ) *ᵥ u) + 2 * (u ⬝ᵥ ((Lstar * Rstarᵀ) *ᵥ v)) + v ⬝ᵥ ((Rstar * Rstarᵀ) *ᵥ v) =
        (vecNorm (Lstarᵀ *ᵥ u + Rstarᵀ *ᵥ v)) ^ 2 := by
      rw [vecNorm_sq_eq_dot, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm (Rstarᵀ *ᵥ v) (Lstarᵀ *ᵥ u)]
      have ha : (Lstarᵀ *ᵥ u) ⬝ᵥ (Lstarᵀ *ᵥ u) = u ⬝ᵥ ((Lstar * Lstarᵀ) *ᵥ u) := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using dotProduct_mulVec_self_eq Lstarᵀ u u
      have hb : (Rstarᵀ *ᵥ v) ⬝ᵥ (Rstarᵀ *ᵥ v) = v ⬝ᵥ ((Rstar * Rstarᵀ) *ᵥ v) := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using dotProduct_mulVec_self_eq Rstarᵀ v v
      have hc : (Lstarᵀ *ᵥ u) ⬝ᵥ (Rstarᵀ *ᵥ v) = u ⬝ᵥ ((Lstar * Rstarᵀ) *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro k _; ring
      rw [ha, hb, hc]; ring
    rw [h1]; exact sq_nonneg _
  refine ⟨hpsd_star, ?_, ?_⟩
  · intro X W₁ W₂ hP hX
    rw [← hgap]; exact hweak X W₁ W₂ ystar hP hX hdual
  · intro z hz
    rw [hgap]; exact hweak (Lstar * Rstarᵀ) (Lstar * Lstarᵀ) (Rstar * Rstarᵀ) z hpsd_star hfeas hz

end Audit.A9432

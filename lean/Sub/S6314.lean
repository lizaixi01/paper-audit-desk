import Mathlib
import Audit.A3808

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6314

open Audit.A3808
open Matrix InnerProductSpace
open scoped BigOperators RealInnerProductSpace

-- ============================================================
-- Part 1: Hermitian Spectral Helpers and Matrix Exponential
-- ============================================================

private lemma isHermitian_iff_transpose_eq {m : Type*} [Fintype m] (A : Matrix m m ℝ) :
    A.IsHermitian ↔ Aᵀ = A := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma unitary_mul_transpose {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix m m ℝ) * (hA.eigenvectorUnitary : Matrix m m ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma unitary_transpose_mul {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix m m ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix m m ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma spectral_eq_mul_diagonal_mul_transpose {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix m m ℝ) *
      Matrix.diagonal hA.eigenvalues * (hA.eigenvectorUnitary : Matrix m m ℝ)ᵀ := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h

private lemma mul_diagonal_mul_transpose_apply {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m ℝ) (v : m → ℝ) (i j : m) :
    (U * Matrix.diagonal v * Uᵀ) i j = ∑ k : m, U i k * v k * U j k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk; simp [hlk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private lemma isHermitian_pow_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (k : ℕ) :
    A ^ k = (hA.eigenvectorUnitary : Matrix m m ℝ) *
      Matrix.diagonal (fun i => hA.eigenvalues i ^ k) * (hA.eigenvectorUnitary : Matrix m m ℝ)ᵀ := by
  set U : Matrix m m ℝ := (hA.eigenvectorUnitary : Matrix m m ℝ)
  have hUU : U * Uᵀ = 1 := unitary_mul_transpose hA
  have hUtU : Uᵀ * U = 1 := unitary_transpose_mul hA
  induction k with
  | zero =>
    simp [Matrix.diagonal_one, hUU]
  | succ k ih =>
    calc A ^ (k + 1) = A ^ k * A := pow_succ A k
      _ = (U * Matrix.diagonal (fun i => hA.eigenvalues i ^ k) * Uᵀ) *
            (U * Matrix.diagonal hA.eigenvalues * Uᵀ) := by
          rw [ih]
          conv_lhs => arg 2; rw [spectral_eq_mul_diagonal_mul_transpose hA]
      _ = U * Matrix.diagonal (fun i => hA.eigenvalues i ^ k) * (Uᵀ * U) *
          Matrix.diagonal hA.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => hA.eigenvalues i ^ k) * Matrix.diagonal hA.eigenvalues) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => hA.eigenvalues i ^ (k + 1)) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          rw [show (fun i => hA.eigenvalues i ^ k * hA.eigenvalues i) =
            (fun i => hA.eigenvalues i ^ (k + 1)) from funext (fun i => (pow_succ _ _).symm)]

private lemma exp_smul_isHermitian_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    NormedSpace.exp (θ • A) = (hA.eigenvectorUnitary : Matrix m m ℝ) *
      Matrix.diagonal (fun i => Real.exp (θ * hA.eigenvalues i)) *
      (hA.eigenvectorUnitary : Matrix m m ℝ)ᵀ := by
  set U : Matrix m m ℝ := (hA.eigenvectorUnitary : Matrix m m ℝ)
  let Uu : (Matrix m m ℝ)ˣ := ⟨U, Uᵀ, unitary_mul_transpose hA, unitary_transpose_mul hA⟩
  have hdiag : θ • Matrix.diagonal hA.eigenvalues = Matrix.diagonal (fun i => θ * hA.eigenvalues i) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hθA : θ • A = (Uu : Matrix m m ℝ) * Matrix.diagonal (fun i => θ * hA.eigenvalues i) *
      (↑(Uu⁻¹) : Matrix m m ℝ) := by
    calc θ • A = θ • (U * Matrix.diagonal hA.eigenvalues * Uᵀ) := by
          conv_lhs => rw [spectral_eq_mul_diagonal_mul_transpose hA]
      _ = U * (θ • Matrix.diagonal hA.eigenvalues) * Uᵀ := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = (Uu : Matrix m m ℝ) * Matrix.diagonal (fun i => θ * hA.eigenvalues i) *
          (↑(Uu⁻¹) : Matrix m m ℝ) := by rw [hdiag]; rfl
  calc NormedSpace.exp (θ • A)
      = NormedSpace.exp ((Uu : Matrix m m ℝ) * Matrix.diagonal (fun i => θ * hA.eigenvalues i) *
          (↑(Uu⁻¹) : Matrix m m ℝ)) := by rw [hθA]
    _ = (Uu : Matrix m m ℝ) * NormedSpace.exp (Matrix.diagonal (fun i => θ * hA.eigenvalues i)) *
          (↑(Uu⁻¹) : Matrix m m ℝ) := Matrix.exp_units_conj Uu _
    _ = U * Matrix.diagonal (fun i => Real.exp (θ * hA.eigenvalues i)) * Uᵀ := by
        rw [Matrix.exp_diagonal]
        change U * Matrix.diagonal (NormedSpace.exp (fun i => θ * hA.eigenvalues i)) * Uᵀ = _
        apply congrArg (fun f => U * Matrix.diagonal f * Uᵀ)
        ext i
        have h1 := (Pi.hasSum.mp
          (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (fun j => θ * hA.eigenvalues j))) i
        have h2 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (θ * hA.eigenvalues i)
        simp only [NormedSpace.expSeries_apply_eq, Pi.smul_apply, Pi.pow_apply] at h1
        simp only [NormedSpace.expSeries_apply_eq] at h2
        rw [Real.exp_eq_exp_ℝ]
        exact h1.unique h2

private lemma isHermitian_exp_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    NormedSpace.exp A = (hA.eigenvectorUnitary : Matrix m m ℝ) *
      Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) *
      (hA.eigenvectorUnitary : Matrix m m ℝ)ᵀ := by
  simpa only [one_smul, one_mul] using exp_smul_isHermitian_eq hA 1

private lemma trace_exp_smul_isHermitian {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    Matrix.trace (NormedSpace.exp (θ • A)) = ∑ i : m, Real.exp (θ * hA.eigenvalues i) := by
  set U : Matrix m m ℝ := (hA.eigenvectorUnitary : Matrix m m ℝ)
  rw [exp_smul_isHermitian_eq hA θ, Matrix.trace_mul_comm (U * _), ← Matrix.mul_assoc,
    unitary_transpose_mul hA, Matrix.one_mul, Matrix.trace_diagonal]

private lemma dotProduct_mulVec_spectral {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (x : m → ℝ) :
    dotProduct x (A *ᵥ x) =
      ∑ i : m, hA.eigenvalues i * ((hA.eigenvectorUnitary : Matrix m m ℝ)ᵀ *ᵥ x) i ^ 2 := by
  set U : Matrix m m ℝ := (hA.eigenvectorUnitary : Matrix m m ℝ)
  conv_lhs => rw [spectral_eq_mul_diagonal_mul_transpose hA]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma dotProduct_mulVec_exp_spectral {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (x : m → ℝ) :
    dotProduct x ((NormedSpace.exp A) *ᵥ x) =
      ∑ i : m, Real.exp (hA.eigenvalues i) * ((hA.eigenvectorUnitary : Matrix m m ℝ)ᵀ *ᵥ x) i ^ 2 := by
  set U : Matrix m m ℝ := (hA.eigenvectorUnitary : Matrix m m ℝ)
  rw [isHermitian_exp_eq hA, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma trace_isHermitian_eq_sum_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    Matrix.trace A = ∑ i : m, hA.eigenvalues i := by
  set U : Matrix m m ℝ := (hA.eigenvectorUnitary : Matrix m m ℝ)
  have hUtU : Uᵀ * U = 1 := unitary_transpose_mul hA
  calc Matrix.trace A
      = Matrix.trace (U * Matrix.diagonal hA.eigenvalues * Uᵀ) := by
        rw [← spectral_eq_mul_diagonal_mul_transpose hA]
    _ = Matrix.trace (Uᵀ * (U * Matrix.diagonal hA.eigenvalues)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Uᵀ * U) * Matrix.diagonal hA.eigenvalues) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (Matrix.diagonal hA.eigenvalues) := by rw [hUtU, Matrix.one_mul]
    _ = ∑ i : m, hA.eigenvalues i := Matrix.trace_diagonal hA.eigenvalues

private lemma trace_exp_eq_sum_exp_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    Matrix.trace (NormedSpace.exp A) = ∑ i : m, Real.exp (hA.eigenvalues i) := by
  set U : Matrix m m ℝ := (hA.eigenvectorUnitary : Matrix m m ℝ)
  have hUtU : Uᵀ * U = 1 := unitary_transpose_mul hA
  calc Matrix.trace (NormedSpace.exp A)
      = Matrix.trace (U * Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * Uᵀ) := by
        rw [← isHermitian_exp_eq hA]
    _ = Matrix.trace (Uᵀ * (U * Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)))) :=
        Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Uᵀ * U) * Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i))) := by
        rw [Matrix.mul_assoc]
    _ = Matrix.trace (Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i))) := by
        rw [hUtU, Matrix.one_mul]
    _ = ∑ i : m, Real.exp (hA.eigenvalues i) := Matrix.trace_diagonal _

private lemma eigenvalues_nonneg_of_psd {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian)
    (hpsd : ∀ x : m → ℝ, 0 ≤ dotProduct x (A *ᵥ x)) (i : m) :
    0 ≤ hA.eigenvalues i := by
  have hev := hA.eigenvalues_eq i
  simpa [RCLike.re_to_real] using hev ▸ hpsd (hA.eigenvectorBasis i)

private lemma eigenvalues_le_of_bound {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hle : ∀ x : m → ℝ, dotProduct x (A *ᵥ x) ≤ c * dotProduct x x) (i : m) :
    hA.eigenvalues i ≤ c := by
  set v : m → ℝ := ⇑(hA.eigenvectorBasis i)
  have hev : hA.eigenvalues i = dotProduct v (A *ᵥ v) := by
    simpa [RCLike.re_to_real] using hA.eigenvalues_eq i
  have hnorm : dotProduct v v = 1 := by
    have h1 := hA.eigenvectorBasis.orthonormal.1 i
    have h2 : ‖hA.eigenvectorBasis i‖ ^ 2 = dotProduct v v := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [v, dotProduct, pow_two]
    rw [h1, one_pow] at h2
    exact h2.symm
  rw [hev]
  simpa [hnorm] using hle v

private lemma eigenvalues_ge_of_bound {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hge : ∀ x : m → ℝ, c * dotProduct x x ≤ dotProduct x (A *ᵥ x)) (i : m) :
    c ≤ hA.eigenvalues i := by
  set v : m → ℝ := ⇑(hA.eigenvectorBasis i)
  have hev : hA.eigenvalues i = dotProduct v (A *ᵥ v) := by
    simpa [RCLike.re_to_real] using hA.eigenvalues_eq i
  have hnorm : dotProduct v v = 1 := by
    have h1 := hA.eigenvectorBasis.orthonormal.1 i
    have h2 : ‖hA.eigenvectorBasis i‖ ^ 2 = dotProduct v v := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [v, dotProduct, pow_two]
    rw [h1, one_pow] at h2
    exact h2.symm
  rw [hev]
  simpa [hnorm] using hge v

private lemma trace_mul_le_of_psd_loewner {m : Type*} [Fintype m] [DecidableEq m]
    {M B C : Matrix m m ℝ} (hM : M.IsHermitian)
    (hMpsd : ∀ x : m → ℝ, 0 ≤ dotProduct x (M *ᵥ x))
    (hBC : ∀ x : m → ℝ, dotProduct x (B *ᵥ x) ≤ dotProduct x (C *ᵥ x)) :
    Matrix.trace (M * B) ≤ Matrix.trace (M * C) := by
  have hexp : ∀ D : Matrix m m ℝ,
      Matrix.trace (M * D) =
        ∑ i : m, hM.eigenvalues i * dotProduct (hM.eigenvectorBasis i) (D *ᵥ (hM.eigenvectorBasis i)) := by
    intro D
    set U : Matrix m m ℝ := (hM.eigenvectorUnitary : Matrix m m ℝ)
    calc Matrix.trace (M * D)
        = Matrix.trace ((U * Matrix.diagonal hM.eigenvalues * Uᵀ) * D) := by
          rw [← spectral_eq_mul_diagonal_mul_transpose hM]
      _ = Matrix.trace (Matrix.diagonal hM.eigenvalues * (Uᵀ * D * U)) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
          simp only [Matrix.mul_assoc]
      _ = ∑ i : m, hM.eigenvalues i * (Uᵀ * D * U) i i := by
          simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
      _ = ∑ i : m, hM.eigenvalues i * dotProduct (hM.eigenvectorBasis i) (D *ᵥ (hM.eigenvectorBasis i)) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          have hcol : ∀ j, U j i = (hM.eigenvectorBasis i : m → ℝ) j := fun j => rfl
          simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, hcol,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro j _
          ring
  rw [hexp B, hexp C]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hBC _) (eigenvalues_nonneg_of_psd hM hMpsd i)

-- ============================================================
-- Part 2: Golden-Thompson via Real Schur + Jensen + Lie-Trotter
-- ============================================================

private def IsSymmPD {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  X.IsHermitian ∧ ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dotProduct v (X *ᵥ v)

private lemma isSymmPD_exp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    IsSymmPD (NormedSpace.exp A) := by
  refine ⟨hA.exp, ?_⟩
  intro v hv
  rw [dotProduct_mulVec_exp_spectral hA v]
  set U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set w : Fin d → ℝ := Uᵀ *ᵥ v
  have hwne : w ≠ 0 := by
    intro hw0
    apply hv
    calc v = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (U * Uᵀ) *ᵥ v := by rw [unitary_mul_transpose hA]
      _ = U *ᵥ w := (Matrix.mulVec_mulVec v U Uᵀ).symm
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hwne
  have hterm : 0 < Real.exp (hA.eigenvalues i) * (w i) ^ 2 :=
    mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hi)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun j _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Finset.mem_univ i))

private lemma isSymmPD_sq {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsSymmPD X) :
    IsSymmPD (X ^ 2) := by
  have hXt : Xᵀ = X := (isHermitian_iff_transpose_eq X).mp hX.1
  refine ⟨(isHermitian_iff_transpose_eq _).mpr (by rw [sq, Matrix.transpose_mul, hXt]), ?_⟩
  intro v hv
  have hXv : X *ᵥ v ≠ 0 := by
    intro h0
    have hpos := hX.2 v hv
    rw [h0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hXt]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hXv
  have hterm : 0 < (X *ᵥ v) i * (X *ᵥ v) i := mul_self_pos.mpr hi
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))

private lemma exists_sqrt_of_isSymmPD {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsSymmPD X) :
    ∃ S Sinv : Matrix (Fin d) (Fin d) ℝ,
      S.IsHermitian ∧ S * S = X ∧ S * Sinv = 1 ∧ Sinv * S = 1 := by
  set U : Matrix (Fin d) (Fin d) ℝ := (hX.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hUU : U * Uᵀ = 1 := unitary_mul_transpose hX.1
  have hUtU : Uᵀ * U = 1 := unitary_transpose_mul hX.1
  have heig_pos : ∀ i : Fin d, 0 < hX.1.eigenvalues i := by
    intro i
    have hvne : (hX.1.eigenvectorBasis i : Fin d → ℝ) ≠ 0 := by
      intro h0
      exact hX.1.eigenvectorBasis.toBasis.ne_zero i (WithLp.ofLp_injective 2 h0)
    have hev : hX.1.eigenvalues i = dotProduct (hX.1.eigenvectorBasis i) (X *ᵥ (hX.1.eigenvectorBasis i)) := by
      simpa [RCLike.re_to_real] using hX.1.eigenvalues_eq i
    rw [hev]
    exact hX.2 _ hvne
  let S : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal (fun i => Real.sqrt (hX.1.eigenvalues i)) * Uᵀ
  let Sinv : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal (fun i => (Real.sqrt (hX.1.eigenvalues i))⁻¹) * Uᵀ
  refine ⟨S, Sinv, ?_, ?_, ?_, ?_⟩
  · rw [isHermitian_iff_transpose_eq]
    simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
  · calc S * S
        = U * Matrix.diagonal (fun i => Real.sqrt (hX.1.eigenvalues i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i => Real.sqrt (hX.1.eigenvalues i)) * Uᵀ := by
          simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (hX.1.eigenvalues i)) *
            Matrix.diagonal (fun i => Real.sqrt (hX.1.eigenvalues i))) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hX.1.eigenvalues * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          rw [show (fun i => Real.sqrt (hX.1.eigenvalues i) * Real.sqrt (hX.1.eigenvalues i)) =
            hX.1.eigenvalues from funext (fun i => Real.mul_self_sqrt (heig_pos i).le)]
      _ = X := (spectral_eq_mul_diagonal_mul_transpose hX.1).symm
  · calc S * Sinv
        = U * Matrix.diagonal (fun i => Real.sqrt (hX.1.eigenvalues i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (hX.1.eigenvalues i))⁻¹) * Uᵀ := by
          simp only [S, Sinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (hX.1.eigenvalues i)) *
            Matrix.diagonal (fun i => (Real.sqrt (hX.1.eigenvalues i))⁻¹)) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix (Fin d) (Fin d) ℝ) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          rw [← Matrix.diagonal_one]
          congr 1
          ext i
          exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (heig_pos i)).ne'
      _ = 1 := by rw [Matrix.mul_one, hUU]
  · calc Sinv * S
        = U * Matrix.diagonal (fun i => (Real.sqrt (hX.1.eigenvalues i))⁻¹) * (Uᵀ * U) *
            Matrix.diagonal (fun i => Real.sqrt (hX.1.eigenvalues i)) * Uᵀ := by
          simp only [S, Sinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (hX.1.eigenvalues i))⁻¹) *
            Matrix.diagonal (fun i => Real.sqrt (hX.1.eigenvalues i))) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix (Fin d) (Fin d) ℝ) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          rw [← Matrix.diagonal_one]
          congr 1
          ext i
          exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (heig_pos i)).ne'
      _ = 1 := by rw [Matrix.mul_one, hUU]

private lemma upperTri_pow_props {d : ℕ} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : ∀ i j : Fin d, j < i → T i j = 0) (k : ℕ) :
    (∀ i j : Fin d, j < i → (T ^ k) i j = 0) ∧ (∀ i : Fin d, (T ^ k) i i = (T i i) ^ k) := by
  induction k with
  | zero =>
    constructor
    · intro i j hji
      simp [ne_of_gt hji]
    · intro i
      simp
  | succ k ih =>
    constructor
    · intro i j hji
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hli : l < i
      · rw [ih.1 i l hli, zero_mul]
      · have hjl : j < l := lt_of_lt_of_le hji (not_lt.mp hli)
        rw [hT l j hjl, mul_zero]
    · intro i
      rw [pow_succ, pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [ih.2 i]
      · intro l _ hli
        rcases lt_or_gt_of_ne hli with hlt | hgt
        · rw [ih.1 i l hlt, zero_mul]
        · rw [hT l i hgt, mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))

private lemma diag_pow_ge_pow_diag {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W.IsHermitian) (hWpsd : ∀ x : Fin d → ℝ, 0 ≤ dotProduct x (W *ᵥ x))
    (m : ℕ) (i : Fin d) :
    (W i i) ^ m ≤ (W ^ m) i i := by
  set U : Matrix (Fin d) (Fin d) ℝ := (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hsum_w : ∑ k : Fin d, (U i k) ^ 2 = 1 := by
    have h1 := congrFun (congrFun (unitary_mul_transpose hW) i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
    simpa only [sq] using h1
  have hWii : W i i = ∑ k : Fin d, (U i k) ^ 2 * hW.eigenvalues k := by
    have h1 := congrFun (congrFun (spectral_eq_mul_diagonal_mul_transpose hW) i) i
    rw [mul_diagonal_mul_transpose_apply] at h1
    rw [h1]
    apply Finset.sum_congr rfl
    intro k _
    change U i k * hW.eigenvalues k * U i k = U i k ^ 2 * hW.eigenvalues k
    ring
  have hWmii : (W ^ m) i i = ∑ k : Fin d, (U i k) ^ 2 * (hW.eigenvalues k) ^ m := by
    have h1 := congrFun (congrFun (isHermitian_pow_eq hW m) i) i
    rw [mul_diagonal_mul_transpose_apply] at h1
    rw [h1]
    apply Finset.sum_congr rfl
    intro k _
    change U i k * hW.eigenvalues k ^ m * U i k = U i k ^ 2 * hW.eigenvalues k ^ m
    ring
  rw [hWii, hWmii]
  have hconv := (convexOn_pow m).map_sum_le (t := Finset.univ)
    (w := fun k : Fin d => (U i k) ^ 2) (p := hW.eigenvalues)
    (fun k _ => sq_nonneg _) hsum_w (fun k _ => eigenvalues_nonneg_of_psd hW hWpsd k)
  simpa only [smul_eq_mul] using hconv

private lemma trace_mul_pow_two_mul_le {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSymmPD X) (hY : IsSymmPD Y) (m : ℕ) :
    Matrix.trace ((X * Y) ^ (2 * m)) ≤ Matrix.trace ((X ^ 2 * Y ^ 2) ^ m) := by
  obtain ⟨S, Sinv, hSherm, hSS, hSSinv, hSinvS⟩ := exists_sqrt_of_isSymmPD hX
  have hSt : Sᵀ = S := (isHermitian_iff_transpose_eq S).mp hSherm
  have hYt : Yᵀ = Y := (isHermitian_iff_transpose_eq Y).mp hY.1
  have hXt : Xᵀ = X := (isHermitian_iff_transpose_eq X).mp hX.1
  set M : Matrix (Fin d) (Fin d) ℝ := S * Y * S
  have hMherm : M.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    simp [M, Matrix.transpose_mul, Matrix.mul_assoc, hSt, hYt]
  let f : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun j => WithLp.toLp 2 (S *ᵥ (hMherm.eigenvectorBasis j : Fin d → ℝ))
  have hf_eig : ∀ j : Fin d, (X * Y) *ᵥ (f j : Fin d → ℝ) = hMherm.eigenvalues j • (f j : Fin d → ℝ) := by
    intro j
    change (X * Y) *ᵥ (S *ᵥ (hMherm.eigenvectorBasis j : Fin d → ℝ)) =
      hMherm.eigenvalues j • (S *ᵥ (hMherm.eigenvectorBasis j : Fin d → ℝ))
    calc (X * Y) *ᵥ (S *ᵥ (hMherm.eigenvectorBasis j : Fin d → ℝ))
        = (S * S * Y * S) *ᵥ (hMherm.eigenvectorBasis j : Fin d → ℝ) := by
          rw [hSS, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = S *ᵥ (M *ᵥ (hMherm.eigenvectorBasis j : Fin d → ℝ)) := by
          simp only [M, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = S *ᵥ (hMherm.eigenvalues j • (hMherm.eigenvectorBasis j : Fin d → ℝ)) := by
          rw [hMherm.mulVec_eigenvectorBasis j]
      _ = hMherm.eigenvalues j • (S *ᵥ (hMherm.eigenvectorBasis j : Fin d → ℝ)) := Matrix.mulVec_smul _ _ _
  have hf_li : LinearIndependent ℝ f := by
    let LS : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin S
    have hLS_inj : Function.Injective LS := by
      intro a b hab
      have h1 : S *ᵥ (a : Fin d → ℝ) = S *ᵥ (b : Fin d → ℝ) := congrArg WithLp.ofLp hab
      have h2 := congrArg (Sinv *ᵥ ·) h1
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec, Matrix.one_mulVec] at h2
      exact WithLp.ofLp_injective 2 h2
    exact hMherm.eigenvectorBasis.toBasis.linearIndependent.map' LS (LinearMap.ker_eq_bot.mpr hLS_inj)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let q : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    gramSchmidtOrthonormalBasis hdim f
  let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j => (q j : Fin d → ℝ) i)
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪q i, q j⟫ = ∑ k : Fin d, Q k i * Q k j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Q, Matrix.of_apply, star_trivial]
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _
    have horth := q.orthonormal
    rw [orthonormal_iff_ite] at horth
    rw [← horth i j, hinner]
    apply Finset.sum_congr rfl
    intro k _
    simp [Matrix.transpose_apply]
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  set T : Matrix (Fin d) (Fin d) ℝ := Qᵀ * (X * Y) * Q
  have hT_upper : ∀ i j : Fin d, j < i → T i j = 0 := by
    intro i j hji
    have hq_span : q j ∈ Submodule.span ℝ (f '' Set.Iic j) := by
      have hne : gramSchmidtNormed ℝ f j ≠ 0 := by
        intro h0
        have hgs : gramSchmidt ℝ f j = 0 := by
          rw [gramSchmidtNormed, smul_eq_zero] at h0
          rcases h0 with hinv | hgs
          · exact norm_eq_zero.mp (inv_eq_zero.mp hinv)
          · exact hgs
        exact gramSchmidt_ne_zero j hf_li hgs
      rw [gramSchmidtOrthonormalBasis_apply hdim hne]
      have hmem : gramSchmidtNormed ℝ f j ∈ Submodule.span ℝ (gramSchmidtNormed ℝ f '' Set.Iic j) :=
        Submodule.subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
      rwa [span_gramSchmidtNormed, span_gramSchmidt_Iic] at hmem
    let LC : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin (X * Y)
    have hLC_mem : LC (q j) ∈ Submodule.span ℝ (f '' Set.Iic j) := by
      have hsub : Submodule.map LC (Submodule.span ℝ (f '' Set.Iic j)) ≤
          Submodule.span ℝ (f '' Set.Iic j) := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        have hfk : LC (f k) = hMherm.eigenvalues k • f k := by
          apply WithLp.ofLp_injective 2
          exact hf_eig k
        rw [hfk]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
      exact hsub ⟨q j, hq_span, rfl⟩
    have hortho : ∀ w ∈ Submodule.span ℝ (f '' Set.Iic j), ⟪q i, w⟫ = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ (inner_zero_right _) ?_ ?_ hw
      · rintro _ ⟨k, hk, rfl⟩
        exact gramSchmidtOrthonormalBasis_inv_triangular hdim f (lt_of_le_of_lt hk hji)
      · intro x y _ _ hx hy
        rw [inner_add_right, hx, hy, add_zero]
      · intro a x _ hx
        rw [inner_smul_right, hx, mul_zero]
    have hTij_eq : T i j = ⟪q i, LC (q j)⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (Qᵀ * (X * Y) * Q) i j = dotProduct ((X * Y) *ᵥ (q j : Fin d → ℝ)) (q i : Fin d → ℝ)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Q, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hTij_eq]
    exact hortho _ hLC_mem
  have hconj_pow : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (r : ℕ),
      (Qᵀ * A * Q) ^ r = Qᵀ * (A ^ r) * Q := by
    intro A r
    induction r with
    | zero => simp [hQtQ]
    | succ r ih =>
      rw [pow_succ, pow_succ, ih]
      calc (Qᵀ * A ^ r * Q) * (Qᵀ * A * Q)
          = Qᵀ * A ^ r * (Q * Qᵀ) * A * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * (A ^ r * A) * Q := by rw [hQQt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htrace_conj : ∀ A : Matrix (Fin d) (Fin d) ℝ, Matrix.trace (Qᵀ * A * Q) = Matrix.trace A := by
    intro A
    calc Matrix.trace (Qᵀ * A * Q)
        = Matrix.trace (Q * (Qᵀ * A)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Q * Qᵀ) * A) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace A := by rw [hQQt, Matrix.one_mul]
  have hT_trace : Matrix.trace ((X * Y) ^ (2 * m)) = ∑ i : Fin d, (T i i) ^ (2 * m) := by
    rw [← htrace_conj ((X * Y) ^ (2 * m)), ← hconj_pow (X * Y) (2 * m)]
    simp only [Matrix.trace, Matrix.diag]
    apply Finset.sum_congr rfl
    intro i _
    exact (upperTri_pow_props hT_upper (2 * m)).2 i
  set W : Matrix (Fin d) (Fin d) ℝ := Tᵀ * T
  have hWherm : W.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    simp [W, Matrix.transpose_mul]
  have hWpsd : ∀ x : Fin d → ℝ, 0 ≤ dotProduct x (W *ᵥ x) := by
    intro x
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hW_eq : W = Qᵀ * (Y * X ^ 2 * Y) * Q := by
    have hTt : Tᵀ = Qᵀ * (Y * X) * Q := by
      simp [T, Matrix.transpose_mul, Matrix.mul_assoc, hXt, hYt]
    calc W = Tᵀ * T := rfl
      _ = (Qᵀ * (Y * X) * Q) * (Qᵀ * (X * Y) * Q) := by rw [hTt]
      _ = Qᵀ * (Y * X) * (Q * Qᵀ) * (X * Y) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * (Y * X ^ 2 * Y) * Q := by rw [hQQt, Matrix.mul_one, sq]; simp only [Matrix.mul_assoc]
  have hW_trace : Matrix.trace (W ^ m) = Matrix.trace ((X ^ 2 * Y ^ 2) ^ m) := by
    rw [hW_eq, hconj_pow, htrace_conj]
    cases m with
    | zero => simp
    | succ m' =>
      have hshift : ∀ r : ℕ, (Y * X ^ 2 * Y) ^ (r + 1) = Y * (X ^ 2 * Y ^ 2) ^ r * (X ^ 2 * Y) := by
        intro r
        induction r with
        | zero => simp [Matrix.mul_assoc]
        | succ r ih =>
          calc (Y * X ^ 2 * Y) ^ (r + 1 + 1)
              = (Y * X ^ 2 * Y) ^ (r + 1) * (Y * X ^ 2 * Y) := pow_succ _ _
            _ = Y * (X ^ 2 * Y ^ 2) ^ r * (X ^ 2 * Y) * (Y * X ^ 2 * Y) := by rw [ih]
            _ = Y * ((X ^ 2 * Y ^ 2) ^ r * (X ^ 2 * (Y * Y))) * (X ^ 2 * Y) := by simp only [Matrix.mul_assoc]
            _ = Y * (X ^ 2 * Y ^ 2) ^ (r + 1) * (X ^ 2 * Y) := by rw [← sq, ← pow_succ, Matrix.mul_assoc]
      rw [hshift m', Matrix.mul_assoc Y, Matrix.trace_mul_comm Y]
      have heq : (X ^ 2 * Y ^ 2) ^ m' * (X ^ 2 * Y) * Y = (X ^ 2 * Y ^ 2) ^ (m' + 1) := by
        calc (X ^ 2 * Y ^ 2) ^ m' * (X ^ 2 * Y) * Y
            = (X ^ 2 * Y ^ 2) ^ m' * (X ^ 2 * (Y * Y)) := by simp only [Matrix.mul_assoc]
          _ = (X ^ 2 * Y ^ 2) ^ (m' + 1) := by rw [← sq, ← pow_succ]
      rw [heq]
  rw [hT_trace, ← hW_trace]
  simp only [Matrix.trace, Matrix.diag]
  apply Finset.sum_le_sum
  intro i _
  have hWii_ge : (T i i) ^ 2 ≤ W i i := by
    simp only [W, Matrix.mul_apply, Matrix.transpose_apply]
    have h1 := Finset.single_le_sum (f := fun j : Fin d => T j i * T j i)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    simpa [sq] using h1
  calc (T i i) ^ (2 * m) = ((T i i) ^ 2) ^ m := pow_mul _ 2 m
    _ ≤ (W i i) ^ m := pow_le_pow_left₀ (sq_nonneg _) hWii_ge m
    _ ≤ (W ^ m) i i := diag_pow_ge_pow_diag hWherm hWpsd m i

private lemma trace_mul_pow_two_pow_le {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSymmPD X) (hY : IsSymmPD Y) (k : ℕ) :
    Matrix.trace ((X * Y) ^ (2 ^ k)) ≤ Matrix.trace (X ^ (2 ^ k) * Y ^ (2 ^ k)) := by
  induction k generalizing X Y with
  | zero => simp
  | succ k ih =>
    calc Matrix.trace ((X * Y) ^ (2 ^ (k + 1)))
        = Matrix.trace ((X * Y) ^ (2 * 2 ^ k)) := by rw [pow_succ']
      _ ≤ Matrix.trace ((X ^ 2 * Y ^ 2) ^ (2 ^ k)) := trace_mul_pow_two_mul_le hX hY (2 ^ k)
      _ ≤ Matrix.trace ((X ^ 2) ^ (2 ^ k) * (Y ^ 2) ^ (2 ^ k)) := ih (isSymmPD_sq hX) (isSymmPD_sq hY)
      _ = Matrix.trace (X ^ (2 ^ (k + 1)) * Y ^ (2 ^ (k + 1))) := by
          rw [← pow_mul, ← pow_mul, ← pow_succ']

private lemma norm_pow_sub_pow_le {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    {U V : 𝔸} {M : ℝ} (hM : 1 ≤ M) (hU : ‖U‖ ≤ M) (hV : ‖V‖ ≤ M) (m : ℕ) :
    ‖U ^ m - V ^ m‖ ≤ (m : ℝ) * M ^ (m - 1) * ‖U - V‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hM0 : 0 ≤ M := by linarith
    have hUm : ‖U ^ m‖ ≤ M ^ m := le_trans (norm_pow_le U m) (pow_le_pow_left₀ (norm_nonneg _) hU m)
    have hsplit : U ^ (m + 1) - V ^ (m + 1) = U ^ m * (U - V) + (U ^ m - V ^ m) * V := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    have hstep : ‖U ^ (m + 1) - V ^ (m + 1)‖ ≤ M ^ m * ‖U - V‖ + ‖U ^ m - V ^ m‖ * M := by
      rw [hsplit]
      calc ‖U ^ m * (U - V) + (U ^ m - V ^ m) * V‖
          ≤ ‖U ^ m * (U - V)‖ + ‖(U ^ m - V ^ m) * V‖ := norm_add_le _ _
        _ ≤ ‖U ^ m‖ * ‖U - V‖ + ‖U ^ m - V ^ m‖ * ‖V‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ M ^ m * ‖U - V‖ + ‖U ^ m - V ^ m‖ * M :=
            add_le_add (mul_le_mul_of_nonneg_right hUm (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hV (norm_nonneg _))
    cases m with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, pow_zero, Nat.cast_one, one_mul] at *
      simp only [sub_self, norm_zero, zero_mul, add_zero] at hstep
      exact hstep
    | succ m' =>
      have hpow : M ^ (m' + 1 - 1) * M = M ^ (m' + 1) := by
        rw [Nat.add_sub_cancel, pow_succ]
      calc ‖U ^ (m' + 1 + 1) - V ^ (m' + 1 + 1)‖
          ≤ M ^ (m' + 1) * ‖U - V‖ + ((m' + 1 : ℕ) : ℝ) * M ^ (m' + 1 - 1) * ‖U - V‖ * M := by
            linarith [mul_le_mul_of_nonneg_right ih hM0]
        _ = M ^ (m' + 1) * ‖U - V‖ + ((m' + 1 : ℕ) : ℝ) * (M ^ (m' + 1 - 1) * M) * ‖U - V‖ := by ring
        _ = M ^ (m' + 1) * ‖U - V‖ + ((m' + 1 : ℕ) : ℝ) * M ^ (m' + 1) * ‖U - V‖ := by rw [hpow]
        _ = ((m' + 1 + 1 : ℕ) : ℝ) * M ^ (m' + 1 + 1 - 1) * ‖U - V‖ := by
            rw [Nat.add_sub_cancel]; push_cast; ring

private lemma norm_exp_le_real_exp {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A : 𝔸) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  have hsumA : Summable (fun k : ℕ => ‖((Nat.factorial k : ℝ)⁻¹) • A ^ k‖) :=
    NormedSpace.norm_expSeries_summable' A
  have hsumR : Summable (fun k : ℕ => ((Nat.factorial k : ℝ)⁻¹) * ‖A‖ ^ k) := by
    simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖A‖
  calc ‖∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • A ^ k‖
      ≤ ∑' k : ℕ, ‖((Nat.factorial k : ℝ)⁻¹) • A ^ k‖ := norm_tsum_le_tsum_norm hsumA
    _ ≤ ∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) * ‖A‖ ^ k := by
        apply hsumA.tsum_le_tsum _ hsumR
        intro k
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_pow_le A k) (by positivity)
    _ = ∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • ‖A‖ ^ k := by simp only [smul_eq_mul]

private lemma norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A : 𝔸) :
    ‖NormedSpace.exp A - (1 + A)‖ ≤ ‖A‖ ^ 2 * Real.exp ‖A‖ := by
  have hsum0 : Summable (fun k : ℕ => ((Nat.factorial k : ℝ)⁻¹) • A ^ k) :=
    NormedSpace.expSeries_summable' A
  have hsum1 : Summable (fun k : ℕ => ((Nat.factorial (k + 1) : ℝ)⁻¹) • A ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hsum0
  have hsum2 : Summable (fun k : ℕ => ((Nat.factorial (k + 2) : ℝ)⁻¹) • A ^ (k + 2)) :=
    (summable_nat_add_iff 2).mpr hsum0
  have hsplit : NormedSpace.exp A = 1 + A + ∑' k : ℕ, ((Nat.factorial (k + 2) : ℝ)⁻¹) • A ^ (k + 2) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    rw [hsum0.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    simp [add_assoc]
  have hdiff : NormedSpace.exp A - (1 + A) = ∑' k : ℕ, ((Nat.factorial (k + 2) : ℝ)⁻¹) • A ^ (k + 2) := by
    rw [hsplit, add_sub_cancel_left]
  rw [hdiff]
  have hsum2n : Summable (fun k : ℕ => ‖((Nat.factorial (k + 2) : ℝ)⁻¹) • A ^ (k + 2)‖) :=
    (summable_nat_add_iff 2).mpr (NormedSpace.norm_expSeries_summable' A)
  have hsumR : Summable (fun k : ℕ => ‖A‖ ^ 2 * (((Nat.factorial k : ℝ)⁻¹) * ‖A‖ ^ k)) := by
    have h0 : Summable (fun k : ℕ => ((Nat.factorial k : ℝ)⁻¹) * ‖A‖ ^ k) := by
      simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖A‖
    exact h0.mul_left (‖A‖ ^ 2)
  calc ‖∑' k : ℕ, ((Nat.factorial (k + 2) : ℝ)⁻¹) • A ^ (k + 2)‖
      ≤ ∑' k : ℕ, ‖((Nat.factorial (k + 2) : ℝ)⁻¹) • A ^ (k + 2)‖ := norm_tsum_le_tsum_norm hsum2n
    _ ≤ ∑' k : ℕ, ‖A‖ ^ 2 * (((Nat.factorial k : ℝ)⁻¹) * ‖A‖ ^ k) := by
        apply hsum2n.tsum_le_tsum _ hsumR
        intro k
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
        have hinv : ((Nat.factorial (k + 2) : ℝ)⁻¹) ≤ ((Nat.factorial k : ℝ)⁻¹) :=
          inv_anti₀ (by positivity) hfac
        calc ((Nat.factorial (k + 2) : ℝ)⁻¹) * ‖A ^ (k + 2)‖
            ≤ ((Nat.factorial (k + 2) : ℝ)⁻¹) * ‖A‖ ^ (k + 2) :=
              mul_le_mul_of_nonneg_left (norm_pow_le A (k + 2)) (by positivity)
          _ ≤ ((Nat.factorial k : ℝ)⁻¹) * ‖A‖ ^ (k + 2) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
          _ = ‖A‖ ^ 2 * (((Nat.factorial k : ℝ)⁻¹) * ‖A‖ ^ k) := by rw [pow_add]; ring
    _ = ‖A‖ ^ 2 * ∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) * ‖A‖ ^ k := tsum_mul_left
    _ = ‖A‖ ^ 2 * Real.exp ‖A‖ := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
        simp only [smul_eq_mul]

private lemma lie_trotter_step_diff {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) {m : ℝ} (hm : 1 ≤ m) :
    let s := ‖A‖ + ‖B‖
    ‖NormedSpace.exp (m⁻¹ • A) * NormedSpace.exp (m⁻¹ • B) - NormedSpace.exp (m⁻¹ • (A + B))‖ ≤
      (s ^ 2 * Real.exp s + 2 * s ^ 2 * Real.exp s * Real.exp s + s ^ 2) / m ^ 2 := by
  intro s
  have hm_pos : 0 < m := by linarith
  have hs0 : 0 ≤ s := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set U : 𝔸 := NormedSpace.exp (m⁻¹ • (A + B))
  set V1 : 𝔸 := NormedSpace.exp (m⁻¹ • A)
  set V2 : 𝔸 := NormedSpace.exp (m⁻¹ • B)
  set E0 := U - (1 + m⁻¹ • (A + B))
  set E1 := V1 - (1 + m⁻¹ • A)
  set E2 := V2 - (1 + m⁻¹ • B)
  have hE0 : ‖E0‖ ≤ s ^ 2 * Real.exp s / m ^ 2 := by
    have h1 := norm_exp_sub_one_sub_le (m⁻¹ • (A + B))
    have hna : ‖m⁻¹ • (A + B)‖ ≤ s / m := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (norm_add_le A B) hm_pos.le
    have hna_s : ‖m⁻¹ • (A + B)‖ ≤ s := le_trans hna (div_le_self hs0 hm)
    calc ‖E0‖ ≤ ‖m⁻¹ • (A + B)‖ ^ 2 * Real.exp ‖m⁻¹ • (A + B)‖ := h1
      _ ≤ (s / m) ^ 2 * Real.exp s :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hna 2)
            (Real.exp_le_exp.mpr hna_s) (Real.exp_pos _).le (by positivity)
      _ = s ^ 2 * Real.exp s / m ^ 2 := by rw [div_pow]; ring
  have hE1 : ‖E1‖ ≤ s ^ 2 * Real.exp s / m ^ 2 := by
    have h1 := norm_exp_sub_one_sub_le (m⁻¹ • A)
    have hna : ‖m⁻¹ • A‖ ≤ s / m := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith [norm_nonneg B]) hm_pos.le
    have hna_s : ‖m⁻¹ • A‖ ≤ s := le_trans hna (div_le_self hs0 hm)
    calc ‖E1‖ ≤ ‖m⁻¹ • A‖ ^ 2 * Real.exp ‖m⁻¹ • A‖ := h1
      _ ≤ (s / m) ^ 2 * Real.exp s :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hna 2)
            (Real.exp_le_exp.mpr hna_s) (Real.exp_pos _).le (by positivity)
      _ = s ^ 2 * Real.exp s / m ^ 2 := by rw [div_pow]; ring
  have hE2 : ‖E2‖ ≤ s ^ 2 * Real.exp s / m ^ 2 := by
    have h1 := norm_exp_sub_one_sub_le (m⁻¹ • B)
    have hna : ‖m⁻¹ • B‖ ≤ s / m := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith [norm_nonneg A]) hm_pos.le
    have hna_s : ‖m⁻¹ • B‖ ≤ s := le_trans hna (div_le_self hs0 hm)
    calc ‖E2‖ ≤ ‖m⁻¹ • B‖ ^ 2 * Real.exp ‖m⁻¹ • B‖ := h1
      _ ≤ (s / m) ^ 2 * Real.exp s :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hna 2)
            (Real.exp_le_exp.mpr hna_s) (Real.exp_pos _).le (by positivity)
      _ = s ^ 2 * Real.exp s / m ^ 2 := by rw [div_pow]; ring
  have hV1_norm : ‖V1‖ ≤ Real.exp s := by
    calc ‖V1‖ ≤ Real.exp ‖m⁻¹ • A‖ := norm_exp_le_real_exp _
      _ ≤ Real.exp s := by
          apply Real.exp_le_exp.mpr
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_mul_eq_div]
          exact le_trans (div_le_self (norm_nonneg A) hm) (by linarith [norm_nonneg B])
  have h1B_norm : ‖1 + m⁻¹ • B‖ ≤ Real.exp s := by
    calc ‖1 + m⁻¹ • B‖
        ≤ ‖(1 : 𝔸)‖ + ‖m⁻¹ • B‖ := norm_add_le _ _
      _ ≤ 1 + s := by
          rw [norm_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_mul_eq_div]
          have := div_le_self (norm_nonneg B) hm
          linarith [norm_nonneg A]
      _ ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hAB_norm : ‖(m⁻¹ • A) * (m⁻¹ • B)‖ ≤ s ^ 2 / m ^ 2 := by
    calc ‖(m⁻¹ • A) * (m⁻¹ • B)‖
        ≤ ‖m⁻¹ • A‖ * ‖m⁻¹ • B‖ := norm_mul_le _ _
      _ ≤ (s / m) * (s / m) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le),
            inv_mul_eq_div, inv_mul_eq_div]
          exact mul_le_mul (div_le_div_of_nonneg_right (by linarith [norm_nonneg B]) hm_pos.le)
            (div_le_div_of_nonneg_right (by linarith [norm_nonneg A]) hm_pos.le)
            (by positivity) (by positivity)
      _ = s ^ 2 / m ^ 2 := by ring
  have halg : V1 * V2 - U = V1 * E2 + E1 * (1 + m⁻¹ • B) + (m⁻¹ • A) * (m⁻¹ • B) - E0 := by
    have hV1eq : V1 = E1 + (1 + m⁻¹ • A) := by simp [E1]
    have hV2eq : V2 = E2 + (1 + m⁻¹ • B) := by simp [E2]
    have hUeq : U = E0 + (1 + m⁻¹ • (A + B)) := by simp [E0]
    calc V1 * V2 - U
        = V1 * (E2 + (1 + m⁻¹ • B)) - (E0 + (1 + m⁻¹ • (A + B))) := by
          rw [← hV2eq, ← hUeq]
      _ = V1 * E2 + (E1 + (1 + m⁻¹ • A)) * (1 + m⁻¹ • B) - (E0 + (1 + m⁻¹ • (A + B))) := by
          rw [mul_add, ← hV1eq]
      _ = V1 * E2 + E1 * (1 + m⁻¹ • B) + (m⁻¹ • A) * (m⁻¹ • B) - E0 := by
          simp only [smul_add, add_mul, mul_add, one_mul, mul_one]
          abel
  rw [halg]
  have h1 : ‖V1 * E2‖ ≤ Real.exp s * (s ^ 2 * Real.exp s / m ^ 2) :=
    le_trans (norm_mul_le _ _) (mul_le_mul hV1_norm hE2 (norm_nonneg _) (Real.exp_pos _).le)
  have h2 : ‖E1 * (1 + m⁻¹ • B)‖ ≤ (s ^ 2 * Real.exp s / m ^ 2) * Real.exp s :=
    le_trans (norm_mul_le _ _) (mul_le_mul hE1 h1B_norm (norm_nonneg _) (by positivity))
  have h3 : ‖V1 * E2 + E1 * (1 + m⁻¹ • B) + (m⁻¹ • A) * (m⁻¹ • B) - E0‖ ≤
      ‖V1 * E2‖ + ‖E1 * (1 + m⁻¹ • B)‖ + ‖(m⁻¹ • A) * (m⁻¹ • B)‖ + ‖E0‖ := by
    have a1 := norm_sub_le (V1 * E2 + E1 * (1 + m⁻¹ • B) + (m⁻¹ • A) * (m⁻¹ • B)) E0
    have a2 := norm_add_le (V1 * E2 + E1 * (1 + m⁻¹ • B)) ((m⁻¹ • A) * (m⁻¹ • B))
    have a3 := norm_add_le (V1 * E2) (E1 * (1 + m⁻¹ • B))
    linarith
  have hrhs : Real.exp s * (s ^ 2 * Real.exp s / m ^ 2) +
      (s ^ 2 * Real.exp s / m ^ 2) * Real.exp s +
      s ^ 2 / m ^ 2 + s ^ 2 * Real.exp s / m ^ 2 =
      (s ^ 2 * Real.exp s + 2 * s ^ 2 * Real.exp s * Real.exp s + s ^ 2) / m ^ 2 := by ring
  linarith

private lemma lie_trotter_trace_tendsto {d : ℕ} (hd : 0 < d) (A B : Matrix (Fin d) (Fin d) ℝ) :
    Filter.Tendsto
      (fun k : ℕ => Matrix.trace ((NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
        NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k)))
      Filter.atTop (nhds (Matrix.trace (NormedSpace.exp (A + B)))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  open scoped Matrix.Norms.Operator in
  have htr_le : ∀ M : Matrix (Fin d) (Fin d) ℝ, |Matrix.trace M| ≤ (d : ℝ) * ‖M‖ := by
    intro M
    have hdiag : ∀ i : Fin d, |M i i| ≤ ‖M‖ := by
      intro i
      have h1 : ‖(M *ᵥ Pi.single i (1 : ℝ)) i‖ ≤ ‖M *ᵥ Pi.single i (1 : ℝ)‖ :=
        norm_le_pi_norm (M *ᵥ Pi.single i (1 : ℝ)) i
      have h2 : ‖M *ᵥ Pi.single i (1 : ℝ)‖ ≤ ‖M‖ * ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ :=
        Matrix.linfty_opNorm_mulVec M (Pi.single i (1 : ℝ))
      have h3 : ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ = 1 := by
        simp [Pi.norm_single]
      have h4 : (M *ᵥ Pi.single i (1 : ℝ)) i = M i i := by simp
      rw [h4, Real.norm_eq_abs] at h1
      rw [h3, mul_one] at h2
      exact le_trans h1 h2
    calc |Matrix.trace M| = |∑ i : Fin d, M i i| := rfl
      _ ≤ ∑ i : Fin d, |M i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ‖M‖ := Finset.sum_le_sum (fun i _ => hdiag i)
      _ = (d : ℝ) * ‖M‖ := by simp
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set s : ℝ := ‖A‖ + ‖B‖
  have hs0 : 0 ≤ s := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set C0 : ℝ := s ^ 2 * Real.exp s + 2 * s ^ 2 * Real.exp s * Real.exp s + s ^ 2
  set K : ℝ := (d : ℝ) * (C0 * Real.exp s)
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (K / δ)
  refine ⟨N, fun k hk => ?_⟩
  set m : ℕ := 2 ^ k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hm_inv_eq : ((2 : ℝ) ^ k)⁻¹ = ((m : ℝ))⁻¹ := by simp [m]
  rw [hm_inv_eq]
  set U : Matrix (Fin d) (Fin d) ℝ := NormedSpace.exp ((m : ℝ)⁻¹ • (A + B))
  set V : Matrix (Fin d) (Fin d) ℝ :=
    NormedSpace.exp ((m : ℝ)⁻¹ • A) * NormedSpace.exp ((m : ℝ)⁻¹ • B)
  have hUm : U ^ m = NormedSpace.exp (A + B) := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
  set M : ℝ := Real.exp (s / (m : ℝ))
  have hM1 : 1 ≤ M := Real.one_le_exp (div_nonneg hs0 hm_pos.le)
  have hU_norm : ‖U‖ ≤ M := by
    calc ‖U‖ ≤ Real.exp ‖(m : ℝ)⁻¹ • (A + B)‖ := norm_exp_le_real_exp _
      _ ≤ Real.exp (s / (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (norm_add_le A B) hm_pos.le
  have hV_norm : ‖V‖ ≤ M := by
    calc ‖V‖ ≤ ‖NormedSpace.exp ((m : ℝ)⁻¹ • A)‖ * ‖NormedSpace.exp ((m : ℝ)⁻¹ • B)‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖(m : ℝ)⁻¹ • A‖ * Real.exp ‖(m : ℝ)⁻¹ • B‖ :=
          mul_le_mul (norm_exp_le_real_exp _) (norm_exp_le_real_exp _) (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (‖(m : ℝ)⁻¹ • A‖ + ‖(m : ℝ)⁻¹ • B‖) := (Real.exp_add _ _).symm
      _ = M := by
          congr 1
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
          simp only [s, inv_mul_eq_div]
          ring
  have hMm_le : M ^ (m - 1) ≤ Real.exp s := by
    have h1 : M ^ (m - 1) ≤ M ^ m := pow_le_pow_right₀ hM1 (Nat.sub_le m 1)
    have h2 : M ^ m = Real.exp s := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hm_pos.ne']
    linarith
  have hdiff_UV : ‖V - U‖ ≤ C0 / (m : ℝ) ^ 2 := lie_trotter_step_diff A B hm_ge1
  rw [Real.dist_eq, ← hUm, ← Matrix.trace_sub]
  calc |Matrix.trace (V ^ m - U ^ m)|
      ≤ (d : ℝ) * ‖V ^ m - U ^ m‖ := htr_le _
    _ ≤ (d : ℝ) * ((m : ℝ) * M ^ (m - 1) * ‖V - U‖) :=
        mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le hM1 hV_norm hU_norm m) (Nat.cast_nonneg d)
    _ ≤ (d : ℝ) * ((m : ℝ) * Real.exp s * (C0 / (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hMm_le hm_pos.le) hdiff_UV (norm_nonneg _) (by positivity))
          (Nat.cast_nonneg d)
    _ = K / (m : ℝ) := by simp only [K]; field_simp [hm_pos.ne']
    _ < δ := by
        rw [div_lt_iff₀ hm_pos]
        have hk_lt : (N : ℝ) < (m : ℝ) := by
          have hlt : k < 2 ^ k := Nat.lt_two_pow_self
          have : N < m := lt_of_le_of_lt hk hlt
          exact_mod_cast this
        have hKd : K < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
        nlinarith

private lemma golden_thompson {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Matrix.trace (NormedSpace.exp (A + B)) ≤ Matrix.trace (NormedSpace.exp A * NormedSpace.exp B) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hseq : ∀ k : ℕ,
        Matrix.trace ((NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
          NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k)) ≤
        Matrix.trace (NormedSpace.exp A * NormedSpace.exp B) := by
      intro k
      have hAk : (((2 : ℝ) ^ k)⁻¹ • A).IsHermitian := by
        rw [isHermitian_iff_transpose_eq] at hA ⊢
        rw [Matrix.transpose_smul, hA]
      have hBk : (((2 : ℝ) ^ k)⁻¹ • B).IsHermitian := by
        rw [isHermitian_iff_transpose_eq] at hB ⊢
        rw [Matrix.transpose_smul, hB]
      have h1 := trace_mul_pow_two_pow_le (isSymmPD_exp hAk) (isSymmPD_exp hBk) k
      have hpowA : NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) ^ (2 ^ k) = NormedSpace.exp A := by
        rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        have hcancel : ((2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ k)⁻¹ = 1 := by
          push_cast
          exact mul_inv_cancel₀ (by positivity)
        rw [hcancel, one_smul]
      have hpowB : NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B) ^ (2 ^ k) = NormedSpace.exp B := by
        rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        have hcancel : ((2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ k)⁻¹ = 1 := by
          push_cast
          exact mul_inv_cancel₀ (by positivity)
        rw [hcancel, one_smul]
      rwa [hpowA, hpowB] at h1
    exact le_of_tendsto (lie_trotter_trace_tendsto hd A B) (Filter.Eventually.of_forall hseq)

-- ============================================================
-- Part 3: Ahlswede-Winter Matrix Chernoff for Finite I.I.D. Sums
-- ============================================================

private lemma real_exp_convex_on_interval {θ R t : ℝ} (hR : 0 < R) (ht0 : 0 ≤ t) (htR : t ≤ R) :
    Real.exp (θ * t) ≤ 1 + ((Real.exp (θ * R) - 1) / R) * t := by
  have ha : 0 ≤ 1 - t / R := by rw [sub_nonneg, div_le_one hR]; exact htR
  have hb : 0 ≤ t / R := div_nonneg ht0 hR.le
  have hab : (1 - t / R) + t / R = 1 := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (θ * R)) ha hb hab
  have harg : (1 - t / R) • (0 : ℝ) + (t / R) • (θ * R) = θ * t := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp [hR.ne']
  rw [harg, Real.exp_zero] at hconv
  simp only [smul_eq_mul, mul_one] at hconv
  have hrhs : (1 - t / R) + t / R * Real.exp (θ * R) = 1 + ((Real.exp (θ * R) - 1) / R) * t := by
    field_simp [hR.ne']
    ring
  linarith

private lemma exp_upper_tail_scalar {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.exp (ε / 4) - 1 - (ε / 4) * (1 + ε) ≤ -(ε ^ 2 / 8) := by
  set x := ε / 4 with hx
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 / 4 := by linarith
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [Real.exp_neg] at h1
    exact (le_inv_comm₀ hpos (Real.exp_pos x)).mp h1
  have h3 : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [sq_nonneg x]
  have h4 : Real.exp x ≤ 1 + x + 2 * x ^ 2 := le_trans h2 h3
  nlinarith

private lemma exp_lower_tail_scalar {ε : ℝ} (hε0 : 0 ≤ ε) :
    Real.exp (-(ε / 2)) - 1 + (ε / 2) * (1 - ε) ≤ -(ε ^ 2 / 16) := by
  set x := ε / 2 with hx
  have hx0 : 0 ≤ x := by linarith
  have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have h2 : (1 + x / 2) ^ 2 ≤ Real.exp x := by
    have hsq : Real.exp (x / 2) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [← hsq]
    exact pow_le_pow_left₀ (by linarith) h1 2
  have hpos : 0 < 1 + x + x ^ 2 / 4 := by nlinarith
  have h3 : Real.exp (-x) ≤ (1 + x + x ^ 2 / 4)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos (by nlinarith)
  have h4 : (1 + x + x ^ 2 / 4)⁻¹ ≤ 1 - x + 7 / 4 * x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [sq_nonneg x]
  have h5 : Real.exp (-x) ≤ 1 - x + 7 / 4 * x ^ 2 := le_trans h3 h4
  nlinarith

private lemma ahlswede_winter_mgf {d q : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (X : E → Matrix (Fin d) (Fin d) ℝ) (R θ : ℝ)
    (hp0 : ∀ e, 0 ≤ p e) (hpsum : ∑ e : E, p e = 1)
    (hq : 0 < q) (hR : 0 < R)
    (hXherm : ∀ e, (X e).IsHermitian)
    (hXbound : ∀ e (y : Fin d → ℝ),
      0 ≤ dotProduct y ((X e) *ᵥ y) ∧ dotProduct y ((X e) *ᵥ y) ≤ R * dotProduct y y)
    (hXmean : ∑ e : E, p e • X e = ((1 : ℝ) / q) • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ∀ m : ℕ,
      (∑ draws : Fin m → E, (∏ i : Fin m, p (draws i)) *
        Matrix.trace (NormedSpace.exp (θ • ∑ i : Fin m, X (draws i)))) ≤
      (d : ℝ) * Real.exp ((m : ℝ) * (Real.exp (θ * R) - 1) / ((q : ℝ) * R)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hstep_matrix : ∀ y : Fin d → ℝ,
      dotProduct y ((∑ e : E, p e • NormedSpace.exp (θ • X e)) *ᵥ y) ≤
      (1 + (Real.exp (θ * R) - 1) / ((q : ℝ) * R)) * dotProduct y y := by
    intro y
    have hsingle : ∀ e : E,
        dotProduct y ((NormedSpace.exp (θ • X e)) *ᵥ y) ≤
        dotProduct y y + ((Real.exp (θ * R) - 1) / R) * dotProduct y ((X e) *ᵥ y) := by
      intro e
      have hXe := hXherm e
      set U : Matrix (Fin d) (Fin d) ℝ := (hXe.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
      have hUU : U * Uᵀ = 1 := unitary_mul_transpose hXe
      have hexp_eq : NormedSpace.exp (θ • X e) = U *
          Matrix.diagonal (fun i => Real.exp (θ * hXe.eigenvalues i)) * Uᵀ :=
        exp_smul_isHermitian_eq hXe θ
      set w : Fin d → ℝ := Uᵀ *ᵥ y
      have hdot_y : dotProduct y y = ∑ i : Fin d, (w i) ^ 2 := by
        have h1 : dotProduct w w = dotProduct y y := by
          simp only [w, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
        rw [← h1]
        simp only [dotProduct, sq]
      have hdot_exp : dotProduct y ((NormedSpace.exp (θ • X e)) *ᵥ y) =
          ∑ i : Fin d, Real.exp (θ * hXe.eigenvalues i) * (w i) ^ 2 := by
        rw [hexp_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal, w]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hdot_X : dotProduct y ((X e) *ᵥ y) = ∑ i : Fin d, hXe.eigenvalues i * (w i) ^ 2 :=
        dotProduct_mulVec_spectral hXe y
      rw [hdot_exp, hdot_y, hdot_X, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have he0 : 0 ≤ hXe.eigenvalues i := eigenvalues_nonneg_of_psd hXe (fun z => (hXbound e z).1) i
      have heR : hXe.eigenvalues i ≤ R := eigenvalues_le_of_bound hXe (fun z => (hXbound e z).2) i
      have hconv := real_exp_convex_on_interval (θ := θ) hR he0 heR
      have hmul := mul_le_mul_of_nonneg_right hconv (sq_nonneg (w i))
      linarith
    have hsum_mulVec : (∑ e : E, p e • NormedSpace.exp (θ • X e)) *ᵥ y =
        ∑ e : E, p e • ((NormedSpace.exp (θ • X e)) *ᵥ y) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum_mulVec, dotProduct_sum]
    have hsum_le : ∑ e : E, dotProduct y (p e • ((NormedSpace.exp (θ • X e)) *ᵥ y)) ≤
        ∑ e : E, p e * (dotProduct y y + ((Real.exp (θ * R) - 1) / R) * dotProduct y ((X e) *ᵥ y)) := by
      apply Finset.sum_le_sum
      intro e _
      rw [dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hsingle e) (hp0 e)
    have hmean_y : ∑ e : E, p e * dotProduct y ((X e) *ᵥ y) = ((1 : ℝ) / q) * dotProduct y y := by
      have h1 : (∑ e : E, p e • X e) *ᵥ y = ((1 : ℝ) / q) • y := by
        rw [hXmean, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h2 := congrArg (dotProduct y) h1
      rw [dotProduct_smul, smul_eq_mul] at h2
      rw [← h2]
      have h3 : (∑ e : E, p e • X e) *ᵥ y = ∑ e : E, p e • ((X e) *ᵥ y) := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [h3, dotProduct_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [dotProduct_smul, smul_eq_mul]
    calc ∑ e : E, dotProduct y (p e • ((NormedSpace.exp (θ • X e)) *ᵥ y))
        ≤ ∑ e : E, p e * (dotProduct y y + ((Real.exp (θ * R) - 1) / R) * dotProduct y ((X e) *ᵥ y)) := hsum_le
      _ = (∑ e : E, p e) * dotProduct y y +
          ((Real.exp (θ * R) - 1) / R) * (∑ e : E, p e * dotProduct y ((X e) *ᵥ y)) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro e _
          ring
      _ = 1 * dotProduct y y + ((Real.exp (θ * R) - 1) / R) * (((1 : ℝ) / q) * dotProduct y y) := by
          rw [hpsum, hmean_y]
      _ = (1 + (Real.exp (θ * R) - 1) / ((q : ℝ) * R)) * dotProduct y y := by
          field_simp [hqpos.ne', hR.ne']
  intro m
  induction m with
  | zero =>
    simp [Finset.univ_unique]
  | succ m ih =>
    set c : ℝ := 1 + (Real.exp (θ * R) - 1) / ((q : ℝ) * R)
    have hc_le_exp : c ≤ Real.exp ((Real.exp (θ * R) - 1) / ((q : ℝ) * R)) := by
      simpa [c, add_comm] using Real.add_one_le_exp ((Real.exp (θ * R) - 1) / ((q : ℝ) * R))
    let equiv : (Fin (m + 1) → E) ≃ (Fin m → E) × E :=
      { toFun := fun f => (fun i => f i.castSucc, f (Fin.last m))
        invFun := fun pe => Fin.snoc pe.1 pe.2
        left_inv := fun f => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc]
          · intro j; simp [Fin.snoc]
        right_inv := fun ⟨f, e⟩ => by
          ext i
          · simp [Fin.snoc]
          · simp [Fin.snoc] }
    have hsplit_sum :
        (∑ draws : Fin (m + 1) → E, (∏ i : Fin (m + 1), p (draws i)) *
          Matrix.trace (NormedSpace.exp (θ • ∑ i : Fin (m + 1), X (draws i)))) =
        ∑ f : Fin m → E, (∏ i : Fin m, p (f i)) *
          ∑ e : E, p e * Matrix.trace (NormedSpace.exp (θ • (∑ i : Fin m, X (f i)) + θ • X e)) := by
      rw [Fintype.sum_equiv equiv _ (fun pe => (∏ i : Fin m, p (pe.1 i)) * p pe.2 *
        Matrix.trace (NormedSpace.exp (θ • (∑ i : Fin m, X (pe.1 i)) + θ • X pe.2)))
        (fun draws => by simp only [equiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, smul_add])]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [hsplit_sum]
    have hinner : ∀ f : Fin m → E,
        ∑ e : E, p e * Matrix.trace (NormedSpace.exp (θ • (∑ i : Fin m, X (f i)) + θ • X e)) ≤
        c * Matrix.trace (NormedSpace.exp (θ • ∑ i : Fin m, X (f i))) := by
      intro f
      set A : Matrix (Fin d) (Fin d) ℝ := θ • ∑ i : Fin m, X (f i)
      have hAherm : A.IsHermitian := by
        rw [isHermitian_iff_transpose_eq]
        simp only [A, Matrix.transpose_smul, Matrix.transpose_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact (isHermitian_iff_transpose_eq _).mp (hXherm (f i))
      have hGT : ∀ e : E,
          Matrix.trace (NormedSpace.exp (A + θ • X e)) ≤
          Matrix.trace (NormedSpace.exp A * NormedSpace.exp (θ • X e)) := by
        intro e
        have hBe : (θ • X e).IsHermitian := by
          rw [isHermitian_iff_transpose_eq]
          rw [Matrix.transpose_smul, (isHermitian_iff_transpose_eq _).mp (hXherm e)]
        exact golden_thompson hAherm hBe
      have h1 : ∑ e : E, p e * Matrix.trace (NormedSpace.exp (A + θ • X e)) ≤
          Matrix.trace (NormedSpace.exp A * ∑ e : E, p e • NormedSpace.exp (θ • X e)) := by
        calc ∑ e : E, p e * Matrix.trace (NormedSpace.exp (A + θ • X e))
            ≤ ∑ e : E, p e * Matrix.trace (NormedSpace.exp A * NormedSpace.exp (θ • X e)) :=
              Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hGT e) (hp0 e))
          _ = Matrix.trace (NormedSpace.exp A * ∑ e : E, p e • NormedSpace.exp (θ • X e)) := by
              rw [Matrix.mul_sum, Matrix.trace_sum]
              apply Finset.sum_congr rfl
              intro e _
              rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hMpsd : ∀ x : Fin d → ℝ, 0 ≤ dotProduct x ((NormedSpace.exp A) *ᵥ x) := by
        intro x
        rw [dotProduct_mulVec_exp_spectral hAherm x]
        exact Finset.sum_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      have h2 := trace_mul_le_of_psd_loewner hAherm.exp hMpsd (C := c • (1 : Matrix (Fin d) (Fin d) ℝ))
        (by
          intro y
          simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using hstep_matrix y)
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at h2
      exact le_trans h1 h2
    have htr_nn : ∀ f : Fin m → E, 0 ≤ Matrix.trace (NormedSpace.exp (θ • ∑ i : Fin m, X (f i))) := by
      intro f
      have hAh : (θ • ∑ i : Fin m, X (f i)).IsHermitian := by
        rw [isHermitian_iff_transpose_eq]
        simp only [Matrix.transpose_smul, Matrix.transpose_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact (isHermitian_iff_transpose_eq _).mp (hXherm (f i))
      rw [trace_exp_eq_sum_exp_eigenvalues hAh]
      exact Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
    have hsum_nn : 0 ≤ ∑ f : Fin m → E, (∏ i : Fin m, p (f i)) *
        Matrix.trace (NormedSpace.exp (θ • ∑ i : Fin m, X (f i))) :=
      Finset.sum_nonneg (fun f _ => mul_nonneg (Finset.prod_nonneg (fun i _ => hp0 _)) (htr_nn f))
    calc ∑ f : Fin m → E, (∏ i : Fin m, p (f i)) *
            ∑ e : E, p e * Matrix.trace (NormedSpace.exp (θ • (∑ i : Fin m, X (f i)) + θ • X e))
        ≤ ∑ f : Fin m → E, (∏ i : Fin m, p (f i)) *
            (c * Matrix.trace (NormedSpace.exp (θ • ∑ i : Fin m, X (f i)))) := by
          apply Finset.sum_le_sum
          intro f _
          exact mul_le_mul_of_nonneg_left (hinner f) (Finset.prod_nonneg (fun i _ => hp0 _))
      _ = c * ∑ f : Fin m → E, (∏ i : Fin m, p (f i)) *
            Matrix.trace (NormedSpace.exp (θ • ∑ i : Fin m, X (f i))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro f _
          ring
      _ ≤ Real.exp ((Real.exp (θ * R) - 1) / ((q : ℝ) * R)) *
            ((d : ℝ) * Real.exp ((m : ℝ) * (Real.exp (θ * R) - 1) / ((q : ℝ) * R))) := by
          exact mul_le_mul hc_le_exp ih hsum_nn (Real.exp_pos _).le
      _ = (d : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * (Real.exp (θ * R) - 1) / ((q : ℝ) * R)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          rw [Nat.cast_add, Nat.cast_one]
          ring

private lemma ahlswede_winter_upper {d q : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (X : E → Matrix (Fin d) (Fin d) ℝ) (R ε : ℝ)
    (hp0 : ∀ e, 0 ≤ p e) (hpsum : ∑ e : E, p e = 1)
    (hq : 0 < q) (hR : 0 < R) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hXherm : ∀ e, (X e).IsHermitian)
    (hXbound : ∀ e (y : Fin d → ℝ),
      0 ≤ dotProduct y ((X e) *ᵥ y) ∧ dotProduct y ((X e) *ᵥ y) ≤ R * dotProduct y y)
    (hXmean : ∑ e : E, p e • X e = ((1 : ℝ) / q) • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    open Classical in
    (∑ draws : Fin q → E,
      if (∃ y : Fin d → ℝ, (1 + ε) * dotProduct y y < dotProduct y ((∑ i : Fin q, X (draws i)) *ᵥ y))
      then ∏ i : Fin q, p (draws i) else 0) ≤
    (d : ℝ) * Real.exp (-(ε ^ 2) / (8 * R)) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let badUpper : (Fin q → E) → Prop := fun draws =>
    ∃ y : Fin d → ℝ, (1 + ε) * dotProduct y y < dotProduct y ((∑ i : Fin q, X (draws i)) *ᵥ y)
  have hY_herm : ∀ draws : Fin q → E, (∑ i : Fin q, X (draws i)).IsHermitian := by
    intro draws
    rw [isHermitian_iff_transpose_eq, Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (isHermitian_iff_transpose_eq _).mp (hXherm _)
  set θ : ℝ := ε / (4 * R)
  have hθ_pos : 0 < θ := by positivity
  have hmgf := ahlswede_winter_mgf p X R θ hp0 hpsum hq hR hXherm hXbound hXmean q
  have hqcancel : (q : ℝ) * (Real.exp (θ * R) - 1) / ((q : ℝ) * R) = (Real.exp (ε / 4) - 1) / R := by
    have hθR : θ * R = ε / 4 := by simp [θ]; field_simp [hR.ne']
    rw [hθR]
    field_simp [hqpos.ne', hR.ne']
  rw [hqcancel] at hmgf
  have hmarkov : ∀ draws : Fin q → E,
      (if badUpper draws then Real.exp (θ * (1 + ε)) else 0) ≤
      Matrix.trace (NormedSpace.exp (θ • ∑ i : Fin q, X (draws i))) := by
    intro draws
    set Y := ∑ i : Fin q, X (draws i)
    have hYh := hY_herm draws
    have hθYh : (θ • Y).IsHermitian := by
      rw [isHermitian_iff_transpose_eq, Matrix.transpose_smul, (isHermitian_iff_transpose_eq _).mp hYh]
    have htr_pos : 0 ≤ Matrix.trace (NormedSpace.exp (θ • Y)) := by
      rw [trace_exp_eq_sum_exp_eigenvalues hθYh]
      exact Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
    split_ifs with hbad
    · obtain ⟨y, hy⟩ := hbad
      have hnotall : ¬ ∀ i : Fin d, hYh.eigenvalues i ≤ 1 + ε := by
        intro hall
        set U : Matrix (Fin d) (Fin d) ℝ := (hYh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
        set w : Fin d → ℝ := Uᵀ *ᵥ y
        have hdot_y : dotProduct y y = ∑ i : Fin d, (w i) ^ 2 := by
          have h1 : dotProduct w w = dotProduct y y := by
            simp only [w, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
            rw [Matrix.mulVec_mulVec, unitary_mul_transpose hYh, Matrix.one_mulVec]
          rw [← h1]; simp only [dotProduct, sq]
        have hle : dotProduct y (Y *ᵥ y) ≤ (1 + ε) * dotProduct y y := by
          rw [dotProduct_mulVec_spectral hYh y, hdot_y, Finset.mul_sum]
          exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hall i) (sq_nonneg _))
        linarith
      push Not at hnotall
      obtain ⟨i0, hi0⟩ := hnotall
      rw [trace_exp_smul_isHermitian hYh θ]
      calc Real.exp (θ * (1 + ε))
          ≤ Real.exp (θ * hYh.eigenvalues i0) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi0.le hθ_pos.le)
        _ ≤ ∑ i : Fin d, Real.exp (θ * hYh.eigenvalues i) :=
            Finset.single_le_sum (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i0)
    · exact htr_pos
  have hmul : Real.exp (θ * (1 + ε)) *
      (∑ draws : Fin q → E, if badUpper draws then ∏ i : Fin q, p (draws i) else 0) ≤
      (d : ℝ) * Real.exp ((Real.exp (ε / 4) - 1) / R) := by
    calc Real.exp (θ * (1 + ε)) *
            (∑ draws : Fin q → E, if badUpper draws then ∏ i : Fin q, p (draws i) else 0)
        = ∑ draws : Fin q → E, (∏ i : Fin q, p (draws i)) *
            (if badUpper draws then Real.exp (θ * (1 + ε)) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro draws _
          split_ifs <;> ring
      _ ≤ ∑ draws : Fin q → E, (∏ i : Fin q, p (draws i)) *
            Matrix.trace (NormedSpace.exp (θ • ∑ i : Fin q, X (draws i))) :=
          Finset.sum_le_sum (fun draws _ =>
            mul_le_mul_of_nonneg_left (hmarkov draws) (Finset.prod_nonneg (fun i _ => hp0 _)))
      _ ≤ (d : ℝ) * Real.exp ((Real.exp (ε / 4) - 1) / R) := hmgf
  have hdiv : (∑ draws : Fin q → E, if badUpper draws then ∏ i : Fin q, p (draws i) else 0) ≤
      (d : ℝ) * Real.exp ((Real.exp (ε / 4) - 1) / R - θ * (1 + ε)) := by
    rw [Real.exp_sub, ← mul_div_assoc]
    exact (le_div_iff₀' (Real.exp_pos _)).mpr hmul
  have hexp_le : (Real.exp (ε / 4) - 1) / R - θ * (1 + ε) ≤ -(ε ^ 2) / (8 * R) := by
    have hsc := exp_upper_tail_scalar hε0.le hε1
    have h1 : (Real.exp (ε / 4) - 1) / R - θ * (1 + ε) =
        (Real.exp (ε / 4) - 1 - (ε / 4) * (1 + ε)) / R := by
      simp [θ]; field_simp [hR.ne']
    rw [h1]
    have h2 := div_le_div_of_nonneg_right hsc hR.le
    calc (Real.exp (ε / 4) - 1 - ε / 4 * (1 + ε)) / R
        ≤ -(ε ^ 2 / 8) / R := h2
      _ = -(ε ^ 2) / (8 * R) := by ring
  exact le_trans hdiv (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Nat.cast_nonneg d))

private lemma ahlswede_winter_lower {d q : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (X : E → Matrix (Fin d) (Fin d) ℝ) (R ε : ℝ)
    (hp0 : ∀ e, 0 ≤ p e) (hpsum : ∑ e : E, p e = 1)
    (hq : 0 < q) (hR : 0 < R) (hε0 : 0 < ε)
    (hXherm : ∀ e, (X e).IsHermitian)
    (hXbound : ∀ e (y : Fin d → ℝ),
      0 ≤ dotProduct y ((X e) *ᵥ y) ∧ dotProduct y ((X e) *ᵥ y) ≤ R * dotProduct y y)
    (hXmean : ∑ e : E, p e • X e = ((1 : ℝ) / q) • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    open Classical in
    (∑ draws : Fin q → E,
      if (∃ y : Fin d → ℝ, dotProduct y ((∑ i : Fin q, X (draws i)) *ᵥ y) < (1 - ε) * dotProduct y y)
      then ∏ i : Fin q, p (draws i) else 0) ≤
    (d : ℝ) * Real.exp (-(ε ^ 2) / (16 * R)) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let badLower : (Fin q → E) → Prop := fun draws =>
    ∃ y : Fin d → ℝ, dotProduct y ((∑ i : Fin q, X (draws i)) *ᵥ y) < (1 - ε) * dotProduct y y
  have hY_herm : ∀ draws : Fin q → E, (∑ i : Fin q, X (draws i)).IsHermitian := by
    intro draws
    rw [isHermitian_iff_transpose_eq, Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (isHermitian_iff_transpose_eq _).mp (hXherm _)
  set θ : ℝ := -(ε / (2 * R))
  have hθ_neg : θ < 0 := by
    have : 0 < ε / (2 * R) := by positivity
    linarith
  have hmgf := ahlswede_winter_mgf p X R θ hp0 hpsum hq hR hXherm hXbound hXmean q
  have hqcancel : (q : ℝ) * (Real.exp (θ * R) - 1) / ((q : ℝ) * R) = (Real.exp (-(ε / 2)) - 1) / R := by
    have hθR : θ * R = -(ε / 2) := by simp [θ]; field_simp [hR.ne']
    rw [hθR]
    field_simp [hqpos.ne', hR.ne']
  rw [hqcancel] at hmgf
  have hmarkov : ∀ draws : Fin q → E,
      (if badLower draws then Real.exp (θ * (1 - ε)) else 0) ≤
      Matrix.trace (NormedSpace.exp (θ • ∑ i : Fin q, X (draws i))) := by
    intro draws
    set Y := ∑ i : Fin q, X (draws i)
    have hYh := hY_herm draws
    have hθYh : (θ • Y).IsHermitian := by
      rw [isHermitian_iff_transpose_eq, Matrix.transpose_smul, (isHermitian_iff_transpose_eq _).mp hYh]
    have htr_pos : 0 ≤ Matrix.trace (NormedSpace.exp (θ • Y)) := by
      rw [trace_exp_eq_sum_exp_eigenvalues hθYh]
      exact Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
    split_ifs with hbad
    · obtain ⟨y, hy⟩ := hbad
      have hnotall : ¬ ∀ i : Fin d, 1 - ε ≤ hYh.eigenvalues i := by
        intro hall
        set U : Matrix (Fin d) (Fin d) ℝ := (hYh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
        set w : Fin d → ℝ := Uᵀ *ᵥ y
        have hdot_y : dotProduct y y = ∑ i : Fin d, (w i) ^ 2 := by
          have h1 : dotProduct w w = dotProduct y y := by
            simp only [w, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
            rw [Matrix.mulVec_mulVec, unitary_mul_transpose hYh, Matrix.one_mulVec]
          rw [← h1]; simp only [dotProduct, sq]
        have hge : (1 - ε) * dotProduct y y ≤ dotProduct y (Y *ᵥ y) := by
          rw [dotProduct_mulVec_spectral hYh y, hdot_y, Finset.mul_sum]
          exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hall i) (sq_nonneg _))
        linarith
      push Not at hnotall
      obtain ⟨i0, hi0⟩ := hnotall
      rw [trace_exp_smul_isHermitian hYh θ]
      calc Real.exp (θ * (1 - ε))
          ≤ Real.exp (θ * hYh.eigenvalues i0) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hi0.le hθ_neg.le)
        _ ≤ ∑ i : Fin d, Real.exp (θ * hYh.eigenvalues i) :=
            Finset.single_le_sum (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i0)
    · exact htr_pos
  have hmul : Real.exp (θ * (1 - ε)) *
      (∑ draws : Fin q → E, if badLower draws then ∏ i : Fin q, p (draws i) else 0) ≤
      (d : ℝ) * Real.exp ((Real.exp (-(ε / 2)) - 1) / R) := by
    calc Real.exp (θ * (1 - ε)) *
            (∑ draws : Fin q → E, if badLower draws then ∏ i : Fin q, p (draws i) else 0)
        = ∑ draws : Fin q → E, (∏ i : Fin q, p (draws i)) *
            (if badLower draws then Real.exp (θ * (1 - ε)) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro draws _
          split_ifs <;> ring
      _ ≤ ∑ draws : Fin q → E, (∏ i : Fin q, p (draws i)) *
            Matrix.trace (NormedSpace.exp (θ • ∑ i : Fin q, X (draws i))) :=
          Finset.sum_le_sum (fun draws _ =>
            mul_le_mul_of_nonneg_left (hmarkov draws) (Finset.prod_nonneg (fun i _ => hp0 _)))
      _ ≤ (d : ℝ) * Real.exp ((Real.exp (-(ε / 2)) - 1) / R) := hmgf
  have hdiv : (∑ draws : Fin q → E, if badLower draws then ∏ i : Fin q, p (draws i) else 0) ≤
      (d : ℝ) * Real.exp ((Real.exp (-(ε / 2)) - 1) / R - θ * (1 - ε)) := by
    rw [Real.exp_sub, ← mul_div_assoc]
    exact (le_div_iff₀' (Real.exp_pos _)).mpr hmul
  have hexp_le : (Real.exp (-(ε / 2)) - 1) / R - θ * (1 - ε) ≤ -(ε ^ 2) / (16 * R) := by
    have hsc := exp_lower_tail_scalar hε0.le
    have h1 : (Real.exp (-(ε / 2)) - 1) / R - θ * (1 - ε) =
        (Real.exp (-(ε / 2)) - 1 + (ε / 2) * (1 - ε)) / R := by
      simp [θ]; field_simp [hR.ne']
    rw [h1]
    have h2 := div_le_div_of_nonneg_right hsc hR.le
    calc (Real.exp (-(ε / 2)) - 1 + ε / 2 * (1 - ε)) / R
        ≤ -(ε ^ 2 / 16) / R := h2
      _ = -(ε ^ 2) / (16 * R) := by ring
  exact le_trans hdiv (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Nat.cast_nonneg d))

private lemma ahlswede_winter_chernoff {d q : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (X : E → Matrix (Fin d) (Fin d) ℝ) (R ε : ℝ)
    (hp0 : ∀ e, 0 ≤ p e) (hpsum : ∑ e : E, p e = 1)
    (hq : 0 < q) (hR : 0 < R) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hXherm : ∀ e, (X e).IsHermitian)
    (hXbound : ∀ e (y : Fin d → ℝ),
      0 ≤ dotProduct y ((X e) *ᵥ y) ∧ dotProduct y ((X e) *ᵥ y) ≤ R * dotProduct y y)
    (hXmean : ∑ e : E, p e • X e = ((1 : ℝ) / q) • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    let good : (Fin q → E) → Prop := fun draws =>
      ∀ y : Fin d → ℝ,
        (1 - ε) * dotProduct y y ≤ dotProduct y ((∑ i : Fin q, X (draws i)) *ᵥ y) ∧
        dotProduct y ((∑ i : Fin q, X (draws i)) *ᵥ y) ≤ (1 + ε) * dotProduct y y
    1 - 2 * (d : ℝ) * Real.exp (-(ε ^ 2) / (16 * R)) ≤
      open Classical in ∑ draws : Fin q → E, if good draws then ∏ i : Fin q, p (draws i) else 0 := by
  classical
  intro good
  have htotal : ∑ draws : Fin q → E, ∏ i : Fin q, p (draws i) = 1 := by
    have h1 := grProductMass q p
    rw [hpsum, one_pow] at h1
    exact h1
  let badUpper : (Fin q → E) → Prop := fun draws =>
    ∃ y : Fin d → ℝ, (1 + ε) * dotProduct y y < dotProduct y ((∑ i : Fin q, X (draws i)) *ᵥ y)
  let badLower : (Fin q → E) → Prop := fun draws =>
    ∃ y : Fin d → ℝ, dotProduct y ((∑ i : Fin q, X (draws i)) *ᵥ y) < (1 - ε) * dotProduct y y
  have hUpper : (∑ draws : Fin q → E, if badUpper draws then ∏ i : Fin q, p (draws i) else 0) ≤
      (d : ℝ) * Real.exp (-(ε ^ 2) / (8 * R)) :=
    ahlswede_winter_upper p X R ε hp0 hpsum hq hR hε0 hε1 hXherm hXbound hXmean
  have hLower : (∑ draws : Fin q → E, if badLower draws then ∏ i : Fin q, p (draws i) else 0) ≤
      (d : ℝ) * Real.exp (-(ε ^ 2) / (16 * R)) :=
    ahlswede_winter_lower p X R ε hp0 hpsum hq hR hε0 hXherm hXbound hXmean
  have hunion : 1 - (∑ draws : Fin q → E, if good draws then ∏ i : Fin q, p (draws i) else 0) ≤
      (∑ draws : Fin q → E, if badUpper draws then ∏ i : Fin q, p (draws i) else 0) +
      (∑ draws : Fin q → E, if badLower draws then ∏ i : Fin q, p (draws i) else 0) := by
    rw [← htotal, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro draws _
    have hprod_nn : 0 ≤ ∏ i : Fin q, p (draws i) := Finset.prod_nonneg (fun i _ => hp0 _)
    by_cases hg : good draws
    · simp only [hg, ↓reduceIte, sub_self]
      have h1 : 0 ≤ if badUpper draws then ∏ i : Fin q, p (draws i) else 0 := by split_ifs <;> linarith
      have h2 : 0 ≤ if badLower draws then ∏ i : Fin q, p (draws i) else 0 := by split_ifs <;> linarith
      linarith
    · simp only [hg, ↓reduceIte, sub_zero]
      have hbad : badLower draws ∨ badUpper draws := by
        simp only [good, not_forall, not_and_or, not_le] at hg
        obtain ⟨y, hy | hy⟩ := hg
        · exact Or.inl ⟨y, hy⟩
        · exact Or.inr ⟨y, hy⟩
      rcases hbad with hl | hu
      · simp only [hl, ↓reduceIte]
        have h1 : 0 ≤ if badUpper draws then ∏ i : Fin q, p (draws i) else 0 := by split_ifs <;> linarith
        linarith
      · simp only [hu, ↓reduceIte]
        have h2 : 0 ≤ if badLower draws then ∏ i : Fin q, p (draws i) else 0 := by split_ifs <;> linarith
        linarith
  have h8_le_16 : Real.exp (-(ε ^ 2) / (8 * R)) ≤ Real.exp (-(ε ^ 2) / (16 * R)) := by
    apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ ε ^ 2 / (16 * R) := by positivity
    have h2 : -(ε ^ 2) / (8 * R) = -(ε ^ 2) / (16 * R) - ε ^ 2 / (16 * R) := by ring
    linarith
  have hU16 : (∑ draws : Fin q → E, if badUpper draws then ∏ i : Fin q, p (draws i) else 0) ≤
      (d : ℝ) * Real.exp (-(ε ^ 2) / (16 * R)) :=
    le_trans hUpper (mul_le_mul_of_nonneg_left h8_le_16 (Nat.cast_nonneg d))
  linarith

-- ============================================================
-- Part 4: Graph Laplacian / Effective Resistance Reduction
-- ============================================================

private lemma grMoorePenrose_symm_of_symm {n : ℕ} {L P : GrMatrix n}
    (hL : Lᵀ = L) (hMP : grMoorePenrose L P) : Pᵀ = P := by
  obtain ⟨h1, h2, h3, h4⟩ := hMP
  have hLP_eq : L * Pᵀ = P * L := by
    calc L * Pᵀ = (P * Lᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (P * L)ᵀ := by rw [hL]
      _ = P * L := h4
  have hPtL_eq : Pᵀ * L = L * P := by
    calc Pᵀ * L = (Lᵀ * P)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (L * P)ᵀ := by rw [hL]
      _ = L * P := h3
  have hLPtL : L * Pᵀ * L = L := by
    calc L * Pᵀ * L = (Lᵀ * P * Lᵀ)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (L * P * L)ᵀ := by rw [hL]
      _ = Lᵀ := by rw [h1]
      _ = L := hL
  have hPtLPt : Pᵀ * L * Pᵀ = Pᵀ := by
    calc Pᵀ * L * Pᵀ = (P * Lᵀ * P)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (P * L * P)ᵀ := by rw [hL]
      _ = Pᵀ := by rw [h2]
  have hLP_eq2 : L * P = L * Pᵀ := by
    calc L * P = (L * P)ᵀ := h3.symm
      _ = (L * Pᵀ * L * P)ᵀ := by rw [hLPtL]
      _ = (L * P)ᵀ * (L * Pᵀ)ᵀ := by
          rw [show L * Pᵀ * L * P = (L * Pᵀ) * (L * P) by simp only [Matrix.mul_assoc], Matrix.transpose_mul]
      _ = (L * P) * (P * L)ᵀ := by rw [h3, hLP_eq]
      _ = (L * P) * (P * L) := by rw [h4]
      _ = (L * P) * (L * Pᵀ) := by rw [← hLP_eq]
      _ = (L * P * L) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = L * Pᵀ := by rw [h1]
  have hPL_eq2 : P * L = Pᵀ * L := by
    rw [← hLP_eq, ← hLP_eq2, hPtL_eq]
  calc Pᵀ = Pᵀ * L * Pᵀ := hPtLPt.symm
    _ = (P * L) * Pᵀ := by rw [← hPL_eq2]
    _ = P * (L * Pᵀ) := Matrix.mul_assoc _ _ _
    _ = P * (L * P) := by rw [← hLP_eq2]
    _ = P * L * P := (Matrix.mul_assoc _ _ _).symm
    _ = P := h2

private lemma grEdgeEnergy_eq_quadratic {n : ℕ} (G : GrGraph n) (x : Fin n → ℝ) :
    grEdgeEnergy G (grTrueWeight G) x = grQuadratic (grLaplacian G) x := by
  classical
  rw [grQuadraticDoubled]
  unfold grEdgeEnergy grTrueWeight grDoubledEnergy
  have hpart : (∑ i : Fin n, ∑ j : Fin n, G.weight i j * (x i - x j) ^ 2) =
      2 * ∑ e ∈ grEdges G, G.weight e.1 e.2 * (x e.1 - x e.2) ^ 2 := by
    have hpair : ∑ i : Fin n, ∑ j : Fin n, G.weight i j * (x i - x j) ^ 2 =
        ∑ p : Fin n × Fin n, G.weight p.1 p.2 * (x p.1 - x p.2) ^ 2 :=
      (Fintype.sum_prod_type (fun p : Fin n × Fin n => G.weight p.1 p.2 * (x p.1 - x p.2) ^ 2)).symm
    rw [hpair]
    let S1 := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ 0 < G.weight p.1 p.2)
    let S2 := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1 ∧ 0 < G.weight p.1 p.2)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have a1 := (Finset.mem_filter.mp h1).2.1
      have a2 := (Finset.mem_filter.mp h2).2.1
      exact lt_asymm a1 a2
    have hS1_eq : S1 = grEdges G := rfl
    have hS2_eq : ∑ p ∈ S2, G.weight p.1 p.2 * (x p.1 - x p.2) ^ 2 =
        ∑ p ∈ S1, G.weight p.1 p.2 * (x p.1 - x p.2) ^ 2 := by
      apply Finset.sum_nbij (fun p => (p.2, p.1))
      · intro p hp
        obtain ⟨_, hlt, hw⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
        rw [G.symmetric]; exact hw
      · intro p1 _ p2 _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        obtain ⟨_, hlt, hw⟩ := Finset.mem_filter.mp hq
        refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, rfl⟩
        rw [G.symmetric]; exact hw
      · intro p _
        rw [G.symmetric p.1 p.2]
        ring
    have hrest : ∑ p : Fin n × Fin n, G.weight p.1 p.2 * (x p.1 - x p.2) ^ 2 =
        ∑ p ∈ S1 ∪ S2, G.weight p.1 p.2 * (x p.1 - x p.2) ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hnot
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hnot
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · have hw0 : ¬ 0 < G.weight p.1 p.2 := fun h => hnot (Or.inl ⟨Finset.mem_univ _, hlt, h⟩)
        have : G.weight p.1 p.2 = 0 := le_antisymm (not_lt.mp hw0) (G.nonnegative _ _)
        simp [this]
      · rw [heq, G.zeroLoop, zero_mul]
      · have hw0 : ¬ 0 < G.weight p.1 p.2 := fun h => hnot (Or.inr ⟨Finset.mem_univ _, hgt, h⟩)
        have : G.weight p.1 p.2 = 0 := le_antisymm (not_lt.mp hw0) (G.nonnegative _ _)
        simp [this]
    rw [hrest, Finset.sum_union hdisj, hS2_eq, hS1_eq]
    ring
  linarith

private lemma weightedIncidence_transpose_mul {n : ℕ} (G : GrGraph n) :
    (ggWeightedIncidence G (fun _ => true))ᵀ * ggWeightedIncidence G (fun _ => true) =
      grLaplacian G := by
  classical
  set F := ggWeightedIncidence G (fun _ => true)
  have hFsymm : (Fᵀ * F)ᵀ = Fᵀ * F := by simp [Matrix.transpose_mul]
  have hLsymm : (grLaplacian G)ᵀ = grLaplacian G := by
    have h := grRevisedLaplacianHermitian G
    exact (isHermitian_iff_transpose_eq _).mp h
  have hquad_eq : ∀ x : Fin n → ℝ, grQuadratic (Fᵀ * F) x = grQuadratic (grLaplacian G) x := by
    intro x
    rw [ggGramIdentityForm, ← grEdgeEnergy_eq_quadratic]
    unfold dotProduct grEdgeEnergy
    change ∑ e ∈ (grEdges G).attach, (F *ᵥ x) e * (F *ᵥ x) e =
      ∑ e ∈ grEdges G, grTrueWeight G e * (x e.1 - x e.2) ^ 2
    have hterm : ∀ e : GrActualEdge G,
        (F *ᵥ x) e * (F *ᵥ x) e = grTrueWeight G e.val * (x e.val.1 - x e.val.2) ^ 2 := by
      intro e
      rw [ggWeightedIncidenceAction]
      simp only [↓reduceIte]
      have hw : 0 ≤ grTrueWeight G e.val := G.nonnegative _ _
      calc (Real.sqrt (grTrueWeight G e.val) * (x e.val.2 - x e.val.1)) *
            (Real.sqrt (grTrueWeight G e.val) * (x e.val.2 - x e.val.1))
          = (Real.sqrt (grTrueWeight G e.val) * Real.sqrt (grTrueWeight G e.val)) *
            (x e.val.1 - x e.val.2) ^ 2 := by ring
        _ = grTrueWeight G e.val * (x e.val.1 - x e.val.2) ^ 2 := by rw [Real.mul_self_sqrt hw]
    rw [Finset.sum_congr rfl (fun e _ => hterm e)]
    exact Finset.sum_attach (grEdges G) (fun e => grTrueWeight G e * (x e.1 - x e.2) ^ 2)
  have hpol : ∀ (A : GrMatrix n), Aᵀ = A → ∀ i j : Fin n,
      A i j = (grQuadratic A (Pi.single i 1 + Pi.single j 1) -
        grQuadratic A (Pi.single i 1) - grQuadratic A (Pi.single j 1)) / 2 := by
    intro A hA i j
    have hji : A j i = A i j := congrFun (congrFun hA i) j
    have hsq : ∀ k : Fin n, grQuadratic A (Pi.single k 1) = A k k := by
      intro k
      rw [ggQuadraticDot, Matrix.mulVec_single_one]
      simp [dotProduct, Pi.single_apply]
    have hadd : grQuadratic A (Pi.single i 1 + Pi.single j 1) =
        A i i + A i j + A j i + A j j := by
      rw [ggQuadraticDot, Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
        add_dotProduct, dotProduct_add, dotProduct_add]
      simp [dotProduct, Pi.single_apply]
      ring
    rw [hadd, hsq i, hsq j, hji]
    ring
  ext i j
  rw [hpol (Fᵀ * F) hFsymm i j, hpol (grLaplacian G) hLsymm i j,
    hquad_eq _, hquad_eq _, hquad_eq _]

private lemma projection_diag_eq_weight_mul_resistance {n : ℕ} (G : GrGraph n) (P : GrMatrix n)
    (e : GrActualEdge G) :
    ggWeightedProjection G (fun _ => true) P e e =
      grTrueWeight G e.val * grResistance P e.val.1 e.val.2 := by
  classical
  set F := ggWeightedIncidence G (fun _ => true)
  have hrow : ∀ v : Fin n, F e v =
      -(Real.sqrt (grTrueWeight G e.val)) * grVertexDifference e.val.1 e.val.2 v := by
    intro v
    simp only [F, ggWeightedIncidence, ↓reduceIte, grVertexDifference]
    ring
  have hw : 0 ≤ grTrueWeight G e.val := G.nonnegative _ _
  calc ggWeightedProjection G (fun _ => true) P e e
      = (F * P * Fᵀ) e e := rfl
    _ = ∑ v : Fin n, ∑ u : Fin n, F e u * P u v * F e v := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    _ = ∑ u : Fin n, ∑ v : Fin n, F e u * P u v * F e v := Finset.sum_comm
    _ = ∑ u : Fin n, ∑ v : Fin n,
          (Real.sqrt (grTrueWeight G e.val) * Real.sqrt (grTrueWeight G e.val)) *
          (grVertexDifference e.val.1 e.val.2 u * P u v * grVertexDifference e.val.1 e.val.2 v) := by
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        rw [hrow u, hrow v]
        ring
    _ = grTrueWeight G e.val * grResistance P e.val.1 e.val.2 := by
        rw [Real.mul_self_sqrt hw]
        unfold grResistance grQuadratic
        simp only [Finset.mul_sum]

private lemma projection_diag_pos {n : ℕ} (G : GrGraph n) (P : GrMatrix n)
    (hpinv : ggSymmSpectralPinv
      ((ggWeightedIncidence G (fun _ => true))ᵀ * ggWeightedIncidence G (fun _ => true)) P)
    (e : GrActualEdge G) :
    0 < ggWeightedProjection G (fun _ => true) P e e := by
  classical
  set F := ggWeightedIncidence G (fun _ => true)
  set Q := ggWeightedProjection G (fun _ => true) P
  have hQsym : Qᵀ = Q := ggProjectionSymm F P hpinv.1
  have hQsq : Q * Q = Q := ggProjectionSquare F P hpinv
  have hnn : 0 ≤ Q e e := by
    rw [ggProjectionDiagonal Q hQsym hQsq e]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · exact hpos
  · exfalso
    have hsum0 : ∑ f : GrActualEdge G, (Q f e) ^ 2 = 0 := by
      rw [← ggProjectionDiagonal Q hQsym hQsq e, ← hzero]
    have hcol0 : ∀ f : GrActualEdge G, Q f e = 0 := by
      intro f
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 f (Finset.mem_univ f)
      exact sq_eq_zero_iff.mp h1
    have hrow0 : ∀ f : GrActualEdge G, Q e f = 0 := by
      intro f
      have h1 := congrFun (congrFun hQsym e) f
      simpa [Matrix.transpose_apply, hcol0 f] using h1.symm
    let x : Fin n → ℝ := Pi.single e.val.2 1
    have he_prop : e.val.1 < e.val.2 ∧ 0 < G.weight e.val.1 e.val.2 := by
      simpa [grEdges] using e.property
    have hFx_ne : (F *ᵥ x) e ≠ 0 := by
      rw [ggWeightedIncidenceAction]
      simp only [↓reduceIte, x, Pi.single_eq_same, Pi.single_eq_of_ne (ne_of_lt he_prop.1), sub_zero, mul_one]
      exact (Real.sqrt_pos.mpr he_prop.2).ne'
    have hfix := congrFun (ggProjectionFix F P hpinv x) e
    have hQFx : (Q *ᵥ (F *ᵥ x)) e = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero (fun f _ => by rw [hrow0 f, zero_mul])
    exact hFx_ne (hfix.symm.trans hQFx)

-- ============================================================
-- Part 5: Main Theorem (Spielman-Srivastava Theorem 1)
-- ============================================================

theorem solution : Audit.A3808.claim_1 := by
  classical
  refine ⟨3, by norm_num, 4, ?_⟩
  intro n G P ε q hn hconn hMP hq hε_lo hε_hi hq_eq
  dsimp only
  set F := ggWeightedIncidence G (fun _ => true)
  have hFtF : Fᵀ * F = grLaplacian G := weightedIncidence_transpose_mul G
  have hLsym : (grLaplacian G)ᵀ = grLaplacian G :=
    (isHermitian_iff_transpose_eq _).mp (grRevisedLaplacianHermitian G)
  have hPsym : Pᵀ = P := grMoorePenrose_symm_of_symm hLsym hMP
  have hpinv : ggSymmSpectralPinv (Fᵀ * F) P := by
    rw [hFtF]
    exact ⟨hPsym, hMP.1, hMP.2.1⟩
  have hMP' : grMoorePenrose (Fᵀ * F) P := by rwa [hFtF]
  have hproj := ggProvePrintedProjectionMatrix n G (fun _ => true) P hconn ⟨hpinv, hMP'⟩
  set Q := ggWeightedProjection G (fun _ => true) P
  obtain ⟨hQsq, _, ⟨hQherm, hQeigs, hQones, _⟩, _⟩ := hproj
  set d : ℕ := n - 1
  have hd_pos : 0 < d := by omega
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hTrQ : Matrix.trace Q = (d : ℝ) := by
    rw [trace_isHermitian_eq_sum_eigenvalues hQherm]
    have hsum1 : (∑ e : GrActualEdge G, hQherm.eigenvalues e) =
        ∑ e ∈ Finset.univ.filter (fun e : GrActualEdge G => hQherm.eigenvalues e = 1), (1 : ℝ) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun e : GrActualEdge G => hQherm.eigenvalues e = 1) Finset.univ)]
      · apply Finset.sum_congr rfl
        intro e he
        exact (Finset.mem_filter.mp he).2
      · intro e _ hnot
        rw [Finset.mem_filter] at hnot
        exact (hQeigs e).resolve_right (fun h1 => hnot ⟨Finset.mem_univ e, h1⟩)
    rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun e : GrActualEdge G => hQherm.eigenvalues e = 1)).card =
        Fintype.card {e : GrActualEdge G // hQherm.eigenvalues e = 1} :=
      (Fintype.card_subtype (fun e : GrActualEdge G => hQherm.eigenvalues e = 1)).symm
    rw [hcard, hQones]
  have hdenom : ∑ e ∈ grEdges G, G.weight e.1 e.2 * grResistance P e.1 e.2 = (d : ℝ) := by
    calc ∑ e ∈ grEdges G, G.weight e.1 e.2 * grResistance P e.1 e.2
        = ∑ e : GrActualEdge G, grTrueWeight G e.val * grResistance P e.val.1 e.val.2 :=
          (Finset.sum_attach (grEdges G) (fun e => grTrueWeight G e * grResistance P e.1 e.2)).symm
      _ = ∑ e : GrActualEdge G, Q e e := by
          apply Finset.sum_congr rfl
          intro e _
          exact (projection_diag_eq_weight_mul_resistance G P e).symm
      _ = Matrix.trace Q := rfl
      _ = (d : ℝ) := hTrQ
  set prob : GrEdge n → ℝ := grDensity G (fun e => grResistance P e.1 e.2)
  have hprob_eq : ∀ e : GrActualEdge G, prob e.val = Q e e / (d : ℝ) := by
    intro e
    unfold prob grDensity
    dsimp only
    rw [hdenom]
    change grTrueWeight G e.val * grResistance P e.val.1 e.val.2 / (d : ℝ) = Q e e / (d : ℝ)
    rw [← projection_diag_eq_weight_mul_resistance G P e]
  have hprob_pos : ∀ e : GrActualEdge G, 0 < prob e.val := by
    intro e
    rw [hprob_eq e]
    exact div_pos (projection_diag_pos G P hpinv e) hd_real_pos
  have hprob_sum : ∑ e : GrActualEdge G, prob e.val = 1 := by
    calc ∑ e : GrActualEdge G, prob e.val
        = ∑ e : GrActualEdge G, Q e e / (d : ℝ) := Finset.sum_congr rfl (fun e _ => hprob_eq e)
      _ = (∑ e : GrActualEdge G, Q e e) / (d : ℝ) := (Finset.sum_div _ _ _).symm
      _ = Matrix.trace Q / (d : ℝ) := rfl
      _ = 1 := by rw [hTrQ, div_self hd_real_pos.ne']
  -- Build U : Matrix (GrActualEdge G) (Fin d) ℝ from the d eigenvectors with eigenvalue 1
  let ι : Fin d ≃ {e : GrActualEdge G // hQherm.eigenvalues e = 1} :=
    (Fintype.equivFinOfCardEq hQones).symm
  let U : Matrix (GrActualEdge G) (Fin d) ℝ :=
    Matrix.of (fun e j => (hQherm.eigenvectorBasis (ι j).val : GrActualEdge G → ℝ) e)
  have hUtU : Uᵀ * U = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have horth := hQherm.eigenvectorBasis.orthonormal
    rw [orthonormal_iff_ite] at horth
    have h1 := horth (ι a).val (ι b).val
    have hinj : (ι a).val = (ι b).val ↔ a = b := by
      constructor
      · intro h; exact ι.injective (Subtype.ext h)
      · intro h; rw [h]
    rw [if_congr hinj rfl rfl] at h1
    rw [← h1, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, U, Matrix.of_apply, Matrix.transpose_apply, star_trivial]
    apply Finset.sum_congr rfl
    intro e _
    exact mul_comm _ _
  have hUUt : U * Uᵀ = Q := by
    ext e f
    have hQef : Q e f = ∑ k : GrActualEdge G,
        (hQherm.eigenvectorBasis k : GrActualEdge G → ℝ) e * hQherm.eigenvalues k *
        (hQherm.eigenvectorBasis k : GrActualEdge G → ℝ) f := by
      have h1 := congrFun (congrFun (spectral_eq_mul_diagonal_mul_transpose hQherm) e) f
      rw [mul_diagonal_mul_transpose_apply] at h1
      exact h1
    rw [hQef, Matrix.mul_apply]
    have hfilter : (∑ k : GrActualEdge G,
        (hQherm.eigenvectorBasis k : GrActualEdge G → ℝ) e * hQherm.eigenvalues k *
        (hQherm.eigenvectorBasis k : GrActualEdge G → ℝ) f) =
        ∑ k ∈ Finset.univ.filter (fun k : GrActualEdge G => hQherm.eigenvalues k = 1),
          (hQherm.eigenvectorBasis k : GrActualEdge G → ℝ) e *
          (hQherm.eigenvectorBasis k : GrActualEdge G → ℝ) f := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun k : GrActualEdge G => hQherm.eigenvalues k = 1) Finset.univ)]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [(Finset.mem_filter.mp hk).2, mul_one]
      · intro k _ hnot
        rw [Finset.mem_filter] at hnot
        have hk0 : hQherm.eigenvalues k = 0 :=
          (hQeigs k).resolve_right (fun h1 => hnot ⟨Finset.mem_univ k, h1⟩)
        rw [hk0, mul_zero, zero_mul]
    rw [hfilter]
    apply Finset.sum_nbij (fun j : Fin d => (ι j).val)
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ι j).property⟩
    · intro j1 _ j2 _ h
      exact ι.injective (Subtype.ext h)
    · intro k hk
      have hk1 : hQherm.eigenvalues k = 1 := (Finset.mem_filter.mp hk).2
      refine ⟨ι.symm ⟨k, hk1⟩, Finset.mem_univ _, ?_⟩
      simp
    · intro j _
      simp [U, Matrix.transpose_apply]
  -- Define rank-1 d x d summands X e
  let X : GrActualEdge G → Matrix (Fin d) (Fin d) ℝ := fun e =>
    (1 / ((q : ℝ) * prob e.val)) • Matrix.of (fun a b => U e a * U e b)
  set R : ℝ := (d : ℝ) / (q : ℝ)
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hR_pos : 0 < R := div_pos hd_real_pos hq_real_pos
  have hXherm : ∀ e : GrActualEdge G, (X e).IsHermitian := by
    intro e
    rw [isHermitian_iff_transpose_eq]
    ext a b
    simp only [X, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  have hXdot : ∀ e : GrActualEdge G, ∀ y : Fin d → ℝ,
      dotProduct y ((X e) *ᵥ y) = (1 / ((q : ℝ) * prob e.val)) * (∑ a : Fin d, U e a * y a) ^ 2 := by
    intro e y
    rw [show X e = (1 / ((q : ℝ) * prob e.val)) • Matrix.of (fun a b => U e a * U e b) from rfl,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hXbound : ∀ e : GrActualEdge G, ∀ y : Fin d → ℝ,
      0 ≤ dotProduct y ((X e) *ᵥ y) ∧ dotProduct y ((X e) *ᵥ y) ≤ R * dotProduct y y := by
    intro e y
    rw [hXdot e y]
    have hcoeff_pos : 0 < 1 / ((q : ℝ) * prob e.val) :=
      div_pos one_pos (mul_pos hq_real_pos (hprob_pos e))
    constructor
    · exact mul_nonneg hcoeff_pos.le (sq_nonneg _)
    · have hcs : (∑ a : Fin d, U e a * y a) ^ 2 ≤
          (∑ a : Fin d, (U e a) ^ 2) * (∑ a : Fin d, (y a) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => U e a) y
      have hUrow : ∑ a : Fin d, (U e a) ^ 2 = Q e e := by
        have h1 := congrFun (congrFun hUUt e) e
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h1
      have hy_sq : ∑ a : Fin d, (y a) ^ 2 = dotProduct y y := by
        simp [dotProduct, sq]
      rw [hUrow, hy_sq] at hcs
      calc (1 / ((q : ℝ) * prob e.val)) * (∑ a : Fin d, U e a * y a) ^ 2
          ≤ (1 / ((q : ℝ) * prob e.val)) * (Q e e * dotProduct y y) :=
            mul_le_mul_of_nonneg_left hcs hcoeff_pos.le
        _ = R * dotProduct y y := by
            rw [hprob_eq e]
            have hQpos : 0 < Q e e := projection_diag_pos G P hpinv e
            simp only [R]
            field_simp [hq_real_pos.ne', hd_real_pos.ne', hQpos.ne']
  have hXmean : ∑ e : GrActualEdge G, prob e.val • X e =
      ((1 : ℝ) / q) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, X, Matrix.of_apply, smul_eq_mul]
    have hterm : ∀ e : GrActualEdge G,
        prob e.val * (1 / ((q : ℝ) * prob e.val) * (U e a * U e b)) =
        ((1 : ℝ) / q) * (Uᵀ a e * U e b) := by
      intro e
      have hpne := (hprob_pos e).ne'
      simp only [Matrix.transpose_apply]
      field_simp [hq_real_pos.ne', hpne]
    rw [Finset.sum_congr rfl (fun e _ => hterm e), ← Finset.mul_sum]
    have h1 := congrFun (congrFun hUtU a) b
    rw [Matrix.mul_apply] at h1
    rw [h1]
  have hε_pos : 0 < ε := lt_trans (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) hε_lo
  have hChernoff := ahlswede_winter_chernoff (fun e : GrActualEdge G => prob e.val) X R ε
    (fun e => (hprob_pos e).le) hprob_sum hq hR_pos hε_pos hε_hi hXherm hXbound hXmean
  -- Show the matrix Chernoff event implies grDirectSpectral
  have himp : ∀ draws : Fin q → GrActualEdge G,
      (∀ y : Fin d → ℝ,
        (1 - ε) * dotProduct y y ≤ dotProduct y ((∑ i : Fin q, X (draws i)) *ᵥ y) ∧
        dotProduct y ((∑ i : Fin q, X (draws i)) *ᵥ y) ≤ (1 + ε) * dotProduct y y) →
      grDirectSpectral G (grReweight G prob draws) ε := by
    intro draws hgood x
    set z : GrActualEdge G → ℝ := F *ᵥ x
    set y : Fin d → ℝ := Uᵀ *ᵥ z
    have hQz : Q *ᵥ z = z := ggProjectionFix F P hpinv x
    have hUy : U *ᵥ y = z := by
      rw [Matrix.mulVec_mulVec, hUUt, hQz]
    have hy_norm : dotProduct y y = grEdgeEnergy G (grTrueWeight G) x := by
      calc dotProduct y y
          = dotProduct (Uᵀ *ᵥ z) y := rfl
        _ = dotProduct (z ᵥ* U) y := by rw [Matrix.mulVec_transpose]
        _ = dotProduct z (U *ᵥ y) := (Matrix.dotProduct_mulVec z U y).symm
        _ = dotProduct z z := by rw [hUy]
        _ = grQuadratic (Fᵀ * F) x := (ggGramIdentityForm F x).symm
        _ = grEdgeEnergy G (grTrueWeight G) x := by rw [hFtF, ← grEdgeEnergy_eq_quadratic]
    have hy_Y : dotProduct y ((∑ i : Fin q, X (draws i)) *ᵥ y) =
        grEdgeEnergy G (grReweight G prob draws) x := by
      have hsum_mv : (∑ i : Fin q, X (draws i)) *ᵥ y = ∑ i : Fin q, (X (draws i)) *ᵥ y := by
        ext a
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hsum_mv, dotProduct_sum]
      have hterm_i : ∀ i : Fin q,
          dotProduct y ((X (draws i)) *ᵥ y) =
          grTrueWeight G (draws i).val / ((q : ℝ) * prob (draws i).val) *
            (x (draws i).val.1 - x (draws i).val.2) ^ 2 := by
        intro i
        rw [hXdot (draws i) y]
        have hdot_u : ∑ a : Fin d, U (draws i) a * y a = z (draws i) := by
          have h1 := congrFun hUy (draws i)
          simpa [Matrix.mulVec, dotProduct] using h1
        rw [hdot_u]
        have hz_sq : (z (draws i)) ^ 2 = grTrueWeight G (draws i).val *
            (x (draws i).val.1 - x (draws i).val.2) ^ 2 := by
          change ((ggWeightedIncidence G (fun _ => true)) *ᵥ x) (draws i) ^ 2 = _
          rw [ggWeightedIncidenceAction]
          simp only [↓reduceIte]
          have hw : 0 ≤ grTrueWeight G (draws i).val := G.nonnegative _ _
          calc (Real.sqrt (grTrueWeight G (draws i).val) *
                  (x (draws i).val.2 - x (draws i).val.1)) ^ 2
              = (Real.sqrt (grTrueWeight G (draws i).val)) ^ 2 *
                  (x (draws i).val.1 - x (draws i).val.2) ^ 2 := by ring
            _ = grTrueWeight G (draws i).val * (x (draws i).val.1 - x (draws i).val.2) ^ 2 := by
                rw [Real.sq_sqrt hw]
        rw [hz_sq]
        ring
      rw [Finset.sum_congr rfl (fun i _ => hterm_i i)]
      unfold grEdgeEnergy grReweight grTrueWeight
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (draws i).val]
      · simp
      · intro e _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact False.elim (hnot (draws i).property)
    have hg := hgood y
    rwa [hy_norm, hy_Y] at hg
  have hprob_mono :
      (∑ draws : Fin q → GrActualEdge G,
        if (∀ y : Fin d → ℝ,
          (1 - ε) * dotProduct y y ≤ dotProduct y ((∑ i : Fin q, X (draws i)) *ᵥ y) ∧
          dotProduct y ((∑ i : Fin q, X (draws i)) *ᵥ y) ≤ (1 + ε) * dotProduct y y)
        then ∏ i : Fin q, prob (draws i).val else 0) ≤
      grSamplingProbability G (q := q) prob
        (fun draws => grDirectSpectral G (grReweight G prob draws) ε) := by
    unfold grSamplingProbability
    apply Finset.sum_le_sum
    intro draws _
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (himp draws h1))
    · exact Finset.prod_nonneg (fun i _ => (hprob_pos _).le)
    · exact le_rfl
  -- Numeric tail bound: with C = 3 and n >= 4, 1 - 2 * d * exp(-ε^2 / (16 * R)) >= 1/2
  have hnum : (1 / 2 : ℝ) ≤ 1 - 2 * (d : ℝ) * Real.exp (-(ε ^ 2) / (16 * R)) := by
    have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hR_le : R ≤ ε ^ 2 / (81 * Real.log (n : ℝ)) := by
      have h1 : (q : ℝ) = 81 * (n : ℝ) * Real.log (n : ℝ) / ε ^ 2 := by
        linarith [hq_eq]
      calc R = (d : ℝ) / (q : ℝ) := rfl
        _ ≤ (n : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right hd_le_n hq_real_pos.le
        _ = ε ^ 2 / (81 * Real.log (n : ℝ)) := by
            rw [h1]
            field_simp [hn_pos.ne', hlog_pos.ne', hε_pos.ne']
    have hexp_arg : -(ε ^ 2) / (16 * R) ≤ -(5 * Real.log (n : ℝ)) := by
      have h1 : 5 * Real.log (n : ℝ) ≤ ε ^ 2 / (16 * R) := by
        rw [le_div_iff₀ (by positivity)]
        have h2 := mul_le_mul_of_nonneg_left hR_le (by positivity : (0 : ℝ) ≤ 16 * (5 * Real.log (n : ℝ)))
        have h3 : 16 * (5 * Real.log (n : ℝ)) * (ε ^ 2 / (81 * Real.log (n : ℝ))) =
            80 / 81 * ε ^ 2 := by
          field_simp [hlog_pos.ne']; ring
        rw [h3] at h2
        nlinarith [sq_nonneg ε]
      rw [neg_div]
      linarith
    have hexp_le : Real.exp (-(ε ^ 2) / (16 * R)) ≤ ((n : ℝ) ^ 5)⁻¹ := by
      calc Real.exp (-(ε ^ 2) / (16 * R))
          ≤ Real.exp (-(5 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr hexp_arg
        _ = (Real.exp (5 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
        _ = ((n : ℝ) ^ 5)⁻¹ := by
            congr 1
            rw [show (5 : ℝ) * Real.log (n : ℝ) = ((5 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
              Real.exp_nat_mul, Real.exp_log hn_pos]
    have h2d : 2 * (d : ℝ) * Real.exp (-(ε ^ 2) / (16 * R)) ≤ 1 / 2 := by
      calc 2 * (d : ℝ) * Real.exp (-(ε ^ 2) / (16 * R))
          ≤ 2 * (n : ℝ) * ((n : ℝ) ^ 5)⁻¹ :=
            mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by linarith)
        _ = 2 / (n : ℝ) ^ 4 := by
            have hn4 : (n : ℝ) ^ 5 = (n : ℝ) * (n : ℝ) ^ 4 := by ring
            rw [hn4]
            field_simp [hn_pos.ne']
        _ ≤ 2 / (4 : ℝ) ^ 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (pow_le_pow_left₀ (by norm_num) hn_real 4)
        _ ≤ 1 / 2 := by norm_num
    linarith
  exact le_trans hnum (le_trans hChernoff hprob_mono)

end Sub.S6314

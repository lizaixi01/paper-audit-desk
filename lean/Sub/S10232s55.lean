import Mathlib
import Audit.A10232
import Audit.A10232s55

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s55

open Matrix

private lemma woodbury_inv {n p : ℕ}
    (D : Matrix (Fin p) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ)
    (hD : IsUnit D.det)
    (hA : IsUnit (D + U * B).det)
    (hS : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) + B * D⁻¹ * U).det) :
    (D + U * B)⁻¹ = D⁻¹ - D⁻¹ * U * ((1 : Matrix (Fin n) (Fin n) ℝ) + B * D⁻¹ * U)⁻¹ * B * D⁻¹ := by
  have hSinv : (1 + B * D⁻¹ * U) * (1 + B * D⁻¹ * U)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS
  have hDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv _ hD
  have hmul : (D + U * B) * (D⁻¹ - D⁻¹ * U * (1 + B * D⁻¹ * U)⁻¹ * B * D⁻¹) = 1 := by
    let Q := (1 + B * D⁻¹ * U)⁻¹
    have hDQ : D * (D⁻¹ * U * Q * B * D⁻¹) = U * Q * B * D⁻¹ := by
      calc D * (D⁻¹ * U * Q * B * D⁻¹)
          = (D * D⁻¹) * (U * Q * B * D⁻¹) := by simp only [Matrix.mul_assoc]
        _ = U * Q * B * D⁻¹ := by rw [hDinv, one_mul]
    have hUQ : U * B * (D⁻¹ * U * Q * B * D⁻¹) = U * (B * D⁻¹ * U) * Q * B * D⁻¹ := by
      simp only [Matrix.mul_assoc]
    calc (D + U * B) * (D⁻¹ - D⁻¹ * U * Q * B * D⁻¹)
        = (D * D⁻¹ + U * B * D⁻¹) - (D * (D⁻¹ * U * Q * B * D⁻¹) + U * B * (D⁻¹ * U * Q * B * D⁻¹)) := by
            rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul]
      _ = (1 + U * B * D⁻¹) - (U * Q * B * D⁻¹ + U * (B * D⁻¹ * U) * Q * B * D⁻¹) := by
            rw [hDinv, hDQ, hUQ]
      _ = (1 + U * B * D⁻¹) - U * ((1 + B * D⁻¹ * U) * Q) * B * D⁻¹ := by
            congr 1
            rw [Matrix.add_mul, one_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
      _ = 1 := by simp [Q, hSinv]
  calc (D + U * B)⁻¹
      = (D + U * B)⁻¹ * 1 := by simp
    _ = (D + U * B)⁻¹ * ((D + U * B) * (D⁻¹ - D⁻¹ * U * (1 + B * D⁻¹ * U)⁻¹ * B * D⁻¹)) := by rw [hmul]
    _ = ((D + U * B)⁻¹ * (D + U * B)) * (D⁻¹ - D⁻¹ * U * (1 + B * D⁻¹ * U)⁻¹ * B * D⁻¹) := by
          rw [← Matrix.mul_assoc]
    _ = D⁻¹ - D⁻¹ * U * (1 + B * D⁻¹ * U)⁻¹ * B * D⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hA, one_mul]

private lemma d12_eq_diag {p : ℕ} (a b : Fin p → ℝ) (hsum : ∀ i, a i + b i ≠ 0) :
    (4 : ℝ) • (((Matrix.diagonal a + Matrix.diagonal b)⁻¹ * Matrix.diagonal a) * Matrix.diagonal b) =
      Matrix.diagonal (fun i => 4 / (a i + b i) * a i * b i) := by
  have hadd : Matrix.diagonal a + Matrix.diagonal b = Matrix.diagonal (fun i => a i + b i) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hinv : (Matrix.diagonal (fun i => a i + b i))⁻¹ = Matrix.diagonal (fun i => (a i + b i)⁻¹) := by
    have hdet : IsUnit (Matrix.diagonal (fun i => a i + b i)).det := by
      rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hsum i)
    have hmul : Matrix.diagonal (fun i => a i + b i) * Matrix.diagonal (fun i => (a i + b i)⁻¹) = 1 := by
      ext i j; by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ (hsum i)]
      · simp [h]
    calc (Matrix.diagonal (fun i => a i + b i))⁻¹
        = (Matrix.diagonal (fun i => a i + b i))⁻¹ * 1 := by simp
      _ = (Matrix.diagonal (fun i => a i + b i))⁻¹ * (Matrix.diagonal (fun i => a i + b i) * Matrix.diagonal (fun i => (a i + b i)⁻¹)) := by rw [hmul]
      _ = ((Matrix.diagonal (fun i => a i + b i))⁻¹ * Matrix.diagonal (fun i => a i + b i)) * Matrix.diagonal (fun i => (a i + b i)⁻¹) := by rw [← Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (a i + b i)⁻¹) := by rw [Matrix.nonsing_inv_mul _ hdet, one_mul]
  rw [hadd, hinv]
  ext i j
  by_cases h : i = j
  · subst h; simp [div_eq_mul_inv]; ring
  · simp [h]

theorem solution : Audit.A10232.claim_55 ↔ Audit.A10232s55.claim_1 := by
  constructor
  · intro h n p hnp X y δvec βtilde u dual1 dual2 dual3 dual4 hunit
    intro Xstar U ytilde f1 f2 f3 f4 D1 D2 D3 D4 D12 B hf hdet12 hdetD hdetA hdetS
    have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 => by
      subst hn0
      have hp : 0 < p := hnp
      have := hunit ⟨0, hp⟩
      simp at this
    let d : Fin 4 → Audit.A10232.V p :=
      ![fun i => dual1 i / f1 i, fun i => dual2 i / f2 i,
        fun i => dual3 i / f3 i, fun i => dual4 i / f4 i]
    have hsum_ne : ∀ i, d 0 i + d 1 i ≠ 0 := by
      intro i hi
      apply hdet12
      have hadd : D1 + D2 = Matrix.diagonal (fun k => d 0 k + d 1 k) := by
        ext a b; by_cases hab : a = b <;> simp [hab, D1, D2, d]
      rw [hadd, Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hD12 : D12 = Matrix.diagonal (fun i => 4 / (d 0 i + d 1 i) * d 0 i * d 1 i) :=
      d12_eq_diag (d 0) (d 1) hsum_ne
    have hB : B = X * Matrix.diagonal (d 2 + d 3) * Xᵀ * X := by
      have h34 : D3 + D4 = Matrix.diagonal (d 2 + d 3) := by
        ext i j; by_cases hij : i = j <;> simp [hij, D3, D4, d]
      simp [B, h34, Xstar]
    have hres := h X d hn hnp hsum_ne
      (by rw [← hD12]; exact isUnit_iff_ne_zero.mpr hdetD)
      (by rw [← hD12, ← hB]; exact isUnit_iff_ne_zero.mpr hdetA)
      (by rw [← hD12, ← hB]; exact isUnit_iff_ne_zero.mpr hdetS)
    simpa only [← hD12, ← hB, Xstar] using hres.2
  · intro h n p X d hn hnp
    dsimp only
    intro hsum hD hA hS
    refine ⟨?_, ?_⟩
    · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    · by_cases hunit : ∀ j : Fin p, (∑ i : Fin n, (X i j) ^ 2) = 1
      · let y : Fin n → ℝ := 0
        let δvec : Fin p → ℝ := fun _ => 1
        let βtilde : Fin p → ℝ := 0
        let u : Fin p → ℝ := fun _ => 1
        let dual1 : Fin p → ℝ := fun i => -d 0 i
        let dual2 : Fin p → ℝ := fun i => -d 1 i
        let dual3 : Fin p → ℝ := fun i => -d 2 i
        let dual4 : Fin p → ℝ := fun i => -d 3 i
        have hf : ∀ i : Fin p,
            (βtilde - u) i ≠ 0 ∧ (-βtilde - u) i ≠ 0 ∧
            (Matrix.mulVec (Matrix.transpose X * X) βtilde - δvec - Matrix.mulVec (Matrix.transpose X) y) i ≠ 0 ∧
            (-Matrix.mulVec (Matrix.transpose X * X) βtilde - δvec + Matrix.mulVec (Matrix.transpose X) y) i ≠ 0 := by
          intro i; simp [y, δvec, βtilde, u]
        have hd0 : (fun i => dual1 i / (βtilde - u) i) = d 0 := by
          funext i; simp [dual1, βtilde, u]
        have hd1 : (fun i => dual2 i / (-βtilde - u) i) = d 1 := by
          funext i; simp [dual2, βtilde, u]
        have hd2 : (fun i => dual3 i / (Matrix.mulVec (Matrix.transpose X * X) βtilde - δvec - Matrix.mulVec (Matrix.transpose X) y) i) = d 2 := by
          funext i; simp [dual3, y, δvec, βtilde]
        have hd3 : (fun i => dual4 i / (-Matrix.mulVec (Matrix.transpose X * X) βtilde - δvec + Matrix.mulVec (Matrix.transpose X) y) i) = d 3 := by
          funext i; simp [dual4, y, δvec, βtilde]
        have hD12 := d12_eq_diag (d 0) (d 1) hsum
        have h34 : Matrix.diagonal (d 2) + Matrix.diagonal (d 3) = Matrix.diagonal (d 2 + d 3) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        have hdet12 : (Matrix.diagonal (d 0) + Matrix.diagonal (d 1)).det ≠ 0 := by
          have hadd : Matrix.diagonal (d 0) + Matrix.diagonal (d 1) =
              Matrix.diagonal (fun i => d 0 i + d 1 i) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hadd, Matrix.det_diagonal]
          exact Finset.prod_ne_zero_iff.mpr fun i _ => hsum i
        have hres := h n p hnp X y δvec βtilde u dual1 dual2 dual3 dual4 hunit
        dsimp only at hres
        rw [hd0, hd1, hd2, hd3, hD12, h34] at hres
        exact hres hf hdet12 (isUnit_iff_ne_zero.mp hD) (isUnit_iff_ne_zero.mp hA) (isUnit_iff_ne_zero.mp hS)
      · exact woodbury_inv _ _ _ hD hA hS

end Sub.S10232s55

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s55

def claim_1 : Prop :=
  ∀ (n p : ℕ), n < p →
  ∀ (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (δvec : Fin p → ℝ) (βtilde u : Fin p → ℝ)
    (dual1 dual2 dual3 dual4 : Fin p → ℝ),
    (∀ j : Fin p, (∑ i : Fin n, (X i j) ^ 2) = 1) →
    let Xstar : Matrix (Fin p) (Fin n) ℝ := Matrix.transpose X
    let U : Matrix (Fin p) (Fin p) ℝ := Xstar * X
    let ytilde : Fin p → ℝ := Matrix.mulVec Xstar y
    let f1 : Fin p → ℝ := βtilde - u
    let f2 : Fin p → ℝ := -βtilde - u
    let f3 : Fin p → ℝ := Matrix.mulVec U βtilde - δvec - ytilde
    let f4 : Fin p → ℝ := -Matrix.mulVec U βtilde - δvec + ytilde
    let D1 : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun i => dual1 i / f1 i)
    let D2 : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun i => dual2 i / f2 i)
    let D3 : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun i => dual3 i / f3 i)
    let D4 : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun i => dual4 i / f4 i)
    let D12 : Matrix (Fin p) (Fin p) ℝ :=
      (4 : ℝ) • (((D1 + D2)⁻¹ * D1) * D2)
    let B : Matrix (Fin n) (Fin p) ℝ :=
      ((X * (D3 + D4)) * Xstar) * X
    (∀ i : Fin p, f1 i ≠ 0 ∧ f2 i ≠ 0 ∧ f3 i ≠ 0 ∧ f4 i ≠ 0) →
    Matrix.det (D1 + D2) ≠ 0 →
    Matrix.det D12 ≠ 0 →
    Matrix.det (D12 + Matrix.transpose X * B) ≠ 0 →
    Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) + B * D12⁻¹ * Xstar) ≠ 0 →
    (D12 + Matrix.transpose X * B)⁻¹ =
      D12⁻¹ - D12⁻¹ * Xstar *
        ((1 : Matrix (Fin n) (Fin n) ℝ) + B * D12⁻¹ * Xstar)⁻¹ *
          B * D12⁻¹

end Audit.A10232s55

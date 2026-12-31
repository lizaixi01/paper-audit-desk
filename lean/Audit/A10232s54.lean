import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s54

def claim_1 : Prop :=
  ∀ (n p : ℕ)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ)
    (delta : Fin p → ℝ)
    (bt : Fin p → ℝ)
    (u : Fin p → ℝ)
    (lam1 lam2 lam3 lam4 : Fin p → ℝ)
    (t : ℝ)
    (dbt du : Fin p → ℝ),
    let U : Matrix (Fin p) (Fin p) ℝ := Matrix.transpose X * X
    let yt : Fin p → ℝ := Matrix.mulVec (Matrix.transpose X) y
    let f1 : Fin p → ℝ := bt - u
    let f2 : Fin p → ℝ := -bt - u
    let f3 : Fin p → ℝ := Matrix.mulVec U bt - delta - yt
    let f4 : Fin p → ℝ := (-(Matrix.mulVec U bt)) - delta + yt
    let one : Fin p → ℝ := fun _ => (1 : ℝ)
    let rc1 : Fin p → ℝ := fun j => -(lam1 j * f1 j) - 1 / t
    let rc2 : Fin p → ℝ := fun j => -(lam2 j * f2 j) - 1 / t
    let rc3 : Fin p → ℝ := fun j => -(lam3 j * f3 j) - 1 / t
    let rc4 : Fin p → ℝ := fun j => -(lam4 j * f4 j) - 1 / t
    let rd1 : Fin p → ℝ :=
      lam1 - lam2 + Matrix.mulVec (Matrix.transpose U) (lam3 - lam4)
    let rd2 : Fin p → ℝ := one - lam1 - lam2
    let q1 : Fin p → ℝ := fun j => rc1 j / f1 j
    let q2 : Fin p → ℝ := fun j => rc2 j / f2 j
    let q3 : Fin p → ℝ := fun j => rc3 j / f3 j
    let q4 : Fin p → ℝ := fun j => rc4 j / f4 j
    let r1 : Fin p → ℝ :=
      rd1 + q1 - q2 + Matrix.mulVec (Matrix.transpose U) (q3 - q4)
    let r2 : Fin p → ℝ := rd2 - q1 - q2
    let D1 : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.diagonal (fun j => lam1 j / f1 j)
    let D2 : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.diagonal (fun j => lam2 j / f2 j)
    let D3 : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.diagonal (fun j => lam3 j / f3 j)
    let D4 : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.diagonal (fun j => lam4 j / f4 j)
    let A11 : Matrix (Fin p) (Fin p) ℝ :=
      D1 + D2 + (((Matrix.transpose U) * (D3 + D4)) * U)
    let A12 : Matrix (Fin p) (Fin p) ℝ := D2 - D1
    (0 < t) →
    (∀ j : Fin p, f1 j ≠ 0 ∧ f2 j ≠ 0 ∧ f3 j ≠ 0 ∧ f4 j ≠ 0) →
    (∀ j : Fin p, lam1 j / f1 j + lam2 j / f2 j ≠ 0) →
    (Matrix.mulVec A11 dbt + Matrix.mulVec A12 du = r1 ∧
      Matrix.mulVec A12 dbt + Matrix.mulVec (D1 + D2) du = r2) →
    (Matrix.mulVec
        (((4 : ℝ) • ((D1 + D2)⁻¹ * D1 * D2)) +
          (((Matrix.transpose U) * (D3 + D4)) * U))
        dbt =
      r1 - Matrix.mulVec ((D1 + D2)⁻¹ * (D1 - D2)) r2) ∧
    (Matrix.mulVec (D1 + D2) du =
      r2 - Matrix.mulVec (D2 - D1) dbt)

end Audit.A10232s54

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s13

noncomputable def allOnesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ => 1

noncomputable def uniMat (n : ℕ) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  a • ((n : ℝ) • 1 - allOnesMat n) + b • 1

noncomputable def augBlockMat (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else -s
    else if hj : j.val < n then -s else t

def isMP {n : ℕ} (M P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M * P * M = M ∧ P * M * P = P ∧
    Matrix.transpose (M * P) = M * P ∧ Matrix.transpose (P * M) = P * M

def claim_1 : Prop :=
  ∀ (n : ℕ) (a b : ℝ), 0 < a → 0 ≤ b →
    (b = 0 →
      ∃ P : Matrix (Fin n) (Fin n) ℝ, isMP (uniMat n a b) P ∧
        P = (1 / ((n : ℝ) ^ 2 * a ^ 2)) • uniMat n a b ∧
        P = (1 / ((n : ℝ) ^ 2 * a)) • ((n : ℝ) • 1 - allOnesMat n)) ∧
    (0 < b →
      (∀ i j : Fin n,
        0 < ((-(a / (b * (a * (n : ℝ) + b)))) • ((n : ℝ) • 1 - allOnesMat n) +
          (1 / b) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) ∧
      (uniMat n a b)⁻¹ =
        (-(a / (b * (a * (n : ℝ) + b)))) • ((n : ℝ) • 1 - allOnesMat n) +
          (1 / b) • 1) ∧
    (0 < b →
      let d : ℝ := 1 / (b * ((n : ℝ) + 1) ^ 2);
      let c : ℝ := -d * (a - ((n : ℝ) + 2) * b) / (a * (n : ℝ) + b);
      ∃ P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        isMP (augBlockMat n (uniMat n a b) b ((n : ℝ) * b)) P ∧
        P = augBlockMat n (c • ((n : ℝ) • 1 - allOnesMat n) + d • 1) d ((n : ℝ) * d))

end Audit.A3629s13

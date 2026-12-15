import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s13

noncomputable def uniformQ (n : ℕ) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  a • ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
    Matrix.of fun _ _ => 1) + b • (1 : Matrix (Fin n) (Fin n) ℝ)

noncomputable def uniformAugQ (n : ℕ) (a b : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    if i.val = n ∧ j.val = n then (n : ℝ) * b
    else if i.val = n then -b
    else if j.val = n then -b
    else if i = j then ((n : ℝ) - 1) * a + b
    else -a

noncomputable def uniformAugPinv (n : ℕ) (a b : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let d := 1 / (b * ((n : ℝ) + 1) ^ 2)
  let c := -d * (a - ((n : ℝ) + 2) * b) / ((n : ℝ) * a + b)
  Matrix.of fun i j =>
    if i.val = n ∧ j.val = n then (n : ℝ) * d
    else if i.val = n then -d
    else if j.val = n then -d
    else if i = j then ((n : ℝ) - 1) * c + d
    else -c

def IsPenrose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A * B * A = A ∧ B * A * B = B ∧ (A * B).transpose = A * B ∧ (B * A).transpose = B * A

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (a b : ℝ), 0 < a → 0 < n → 0 ≤ b →
    (b = 0 →
      IsPenrose (uniformQ n a b) ((1 / ((n : ℝ) ^ 2 * a ^ 2)) • uniformQ n a b) ∧
      IsPenrose (uniformQ n a b)
        ((1 / ((n : ℝ) ^ 2 * a)) •
          ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
            Matrix.of fun _ _ => 1))) ∧
    (0 < b →
      (uniformQ n a b) * (-(a / (b * ((n : ℝ) * a + b))) •
        ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
          Matrix.of fun _ _ => 1) +
        (1 / b) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1) ∧
    (0 < b →
      IsPenrose (uniformAugQ n a b) (uniformAugPinv n a b))

end Audit.A3629s13

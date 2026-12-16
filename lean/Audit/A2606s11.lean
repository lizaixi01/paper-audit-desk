import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2606s11

def WeighingInt (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
  W * W.transpose = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

def UnbiasedWeighing (n k : ℕ) (W₁ W₂ : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  let M : Matrix (Fin n) (Fin n) ℝ :=
    (Real.sqrt (k : ℝ))⁻¹ • ((W₁ * W₂.transpose).map (fun x : ℤ => (x : ℝ)))
  (∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1) ∧
  M * M.transpose = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def ExistsMutuallyUnbiasedWeighing (f n k : ℕ) : Prop :=
  ∃ S : Finset (Matrix (Fin n) (Fin n) ℤ),
    S.card = f ∧
    (∀ W ∈ S, WeighingInt n k W) ∧
    (∀ W₁ ∈ S, ∀ W₂ ∈ S, W₁ ≠ W₂ → UnbiasedWeighing n k W₁ W₂)

def claim_1 : Prop :=
  ∀ f n k : ℕ, 0 < k → ExistsMutuallyUnbiasedWeighing f n k →
    (f : ℚ) ≤ ((n : ℚ) - 1) * ((n : ℚ) + 4) / 6 ∧
    (3 * (k : ℚ) - ((n : ℚ) + 2) > 0 →
      (f : ℚ) ≤ (k : ℚ) * ((n : ℚ) - 1) / (3 * (k : ℚ) - ((n : ℚ) + 2)))

end Audit.A2606s11

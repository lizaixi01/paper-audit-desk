import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s17

def StrictIncInt {T : ℕ} (a : Fin T → ℤ) : Prop :=
  ∀ i j : Fin T, i < j → a i < a j

def NonIncReal {T : ℕ} (b : Fin T → ℝ) : Prop :=
  ∀ i j : Fin T, i ≤ j → b i ≥ b j

def absLoss {T : ℕ} (a : Fin T → ℤ) (b : Fin T → ℝ) : ℝ :=
  Finset.univ.sum (fun i : Fin T => |(a i : ℝ) - b i|)

def squaredLoss {T : ℕ} (a : Fin T → ℤ) (b : Fin T → ℝ) : ℝ :=
  Finset.univ.sum (fun i : Fin T => ((a i : ℝ) - b i) ^ 2)

def centerA (n : ℕ) : Fin (2 * n + 1) → ℤ :=
  fun i => (i.val : ℤ)

def centerB (n : ℕ) : Fin (2 * n + 1) → ℝ :=
  fun _ => (n : ℝ)

def claim_1 : Prop :=
  ∀ n : ℕ,
    StrictIncInt (centerA n) ∧
    NonIncReal (centerB n) ∧
    (∀ (a : Fin (2 * n + 1) → ℤ) (b : Fin (2 * n + 1) → ℝ),
      StrictIncInt a → NonIncReal b →
        absLoss a b ≥ absLoss (centerA n) (centerB n)) ∧
    (∀ (a : Fin (2 * n + 1) → ℤ) (b : Fin (2 * n + 1) → ℝ),
      StrictIncInt a → NonIncReal b →
        squaredLoss a b ≥ squaredLoss (centerA n) (centerB n))

end Audit.A3492s17

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s82

def conjMat (np a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![a, b], ![np * c, d]]

def inGamma0nh (np a b c d h : ℤ) : Prop :=
  a * d - np * b * c = 1 ∧ Int.ModEq h (a * c) (b * d)

def inGamma0nhAbs (np a b c d : ℤ) : Prop :=
  a * d - np * b * c = 1

def finiteOrderMat (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ M ^ m = 1

def stabilisesForm (np a b c d α β γ : ℤ) : Prop :=
  α = α * a ^ 2 + β * a * c + np * γ * c ^ 2 ∧
  β = 2 * np * α * a * b + β * (a * d + np * b * c) + 2 * γ * np * c * d ∧
  γ = np * α * b ^ 2 + β * b * d + γ * d ^ 2

def claim_1 : Prop :=
  ∀ k n h α β γ : ℤ,
    5 ≤ k →
    0 < h →
    h ∣ n →
    h ∣ 24 →
    Int.gcd (n / h - 1) (2 * h) = 1 →
    2 * h ≤ n →
    Even n →
    0 < α →
    0 < γ →
    β ^ 2 - 4 * (n / h) * α * γ = 1 - 8 * k →
    (∀ a b c d : ℤ, inGamma0nh (n / h) a b c d h → inGamma0nhAbs (n / h) a b c d) ∧
    (∀ a b c d : ℤ,
      a * d - (n / h) * b * c = 1 →
      ∃ e f g ℓ : ℤ,
        e = a ∧ f = b ∧ g = (n / h) * c ∧ ℓ = d ∧
        e * ℓ - f * g = 1 ∧ (n / h) ∣ g ∧
        conjMat (n / h) a b c d = Matrix.of ![![e, f], ![g, ℓ]]) ∧
    ((∀ a b c d : ℤ,
      a * d - (n / h) * b * c = 1 →
      conjMat (n / h) a b c d ≠ 1 →
      finiteOrderMat (conjMat (n / h) a b c d) →
      orderOf (conjMat (n / h) a b c d) = 2 ∨
      orderOf (conjMat (n / h) a b c d) = 4 ∨
      orderOf (conjMat (n / h) a b c d) = 6) ∧
    (∀ a b c d : ℤ,
      inGamma0nh (n / h) a b c d h →
      stabilisesForm (n / h) a b c d α β γ →
      finiteOrderMat (conjMat (n / h) a b c d) ∧
      ((a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
       (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1))))

end Audit.A2892s82

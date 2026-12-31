import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s69

def isDiagonal {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, i.val ≠ j.val → M i j = 0

def isOrthogonal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q.transpose * Q = 1 ∧ Q * Q.transpose = 1

def sigma11 {N1 P : ℕ} (x : Fin P → Fin N1 → ℝ) :
    Matrix (Fin N1) (Fin N1) ℝ :=
  fun i j => ∑ μ, x μ i * x μ j

def sigma31 {N3 N1 P : ℕ} (y : Fin P → Fin N3 → ℝ)
    (x : Fin P → Fin N1 → ℝ) :
    Matrix (Fin N3) (Fin N1) ℝ :=
  fun k j => ∑ μ, y μ k * x μ j

def claim_1 : Prop :=
  ∀ (N1 N2 N3 P : ℕ) (τ : ℝ)
    (x : Fin P → Fin N1 → ℝ)
    (y : Fin P → Fin N3 → ℝ)
    (U : Matrix (Fin N3) (Fin N3) ℝ)
    (V : Matrix (Fin N1) (Fin N1) ℝ)
    (S : Matrix (Fin N3) (Fin N1) ℝ)
    (D : Matrix (Fin N1) (Fin N1) ℝ),
    0 < τ →
    isOrthogonal U →
    isOrthogonal V →
    isDiagonal S →
    isDiagonal D →
    sigma31 y x = U * S * V.transpose →
    sigma11 x = V * D * V.transpose →
    (
      (∀ (A : ℝ → Matrix (Fin N2) (Fin N1) ℝ)
          (B : ℝ → Matrix (Fin N3) (Fin N2) ℝ)
          (dA : Matrix (Fin N2) (Fin N1) ℝ)
          (dB : Matrix (Fin N3) (Fin N2) ℝ)
          (t : ℝ),
        HasDerivAt A dA t →
        HasDerivAt B dB t →
        (
          (τ • (dA * V.transpose) =
              (U * B t).transpose *
                (sigma31 y x -
                  (U * B t) * (A t * V.transpose) * sigma11 x) ∧
            τ • (U * dB) =
              (sigma31 y x -
                  (U * B t) * (A t * V.transpose) * sigma11 x) *
                (A t * V.transpose).transpose)
          ↔
          (τ • dA =
              (B t).transpose * (S - B t * A t * D) ∧
            τ • dB =
              (S - B t * A t * D) * (A t).transpose)
        )
      ) ∧
      (∀ (A : ℝ → Matrix (Fin N2) (Fin N1) ℝ)
          (B : ℝ → Matrix (Fin N3) (Fin N2) ℝ),
        (∀ t,
          HasDerivAt A
              (τ⁻¹ • ((B t).transpose * (S - B t * A t * D))) t ∧
          HasDerivAt B
              (τ⁻¹ • ((S - B t * A t * D) * (A t).transpose)) t) →
        isDiagonal (A 0) →
        isDiagonal (B 0) →
        ∀ t, isDiagonal (A t) ∧ isDiagonal (B t)
      )
    )

end Audit.A10265s69

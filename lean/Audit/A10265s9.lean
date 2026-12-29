import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s9

noncomputable def modeA (N1 N2 : ℕ)
    (W21 : Matrix (Fin N2) (Fin N1) ℝ)
    (V : Matrix (Fin N1) (Fin N1) ℝ) :
    Matrix (Fin N2) (Fin N1) ℝ :=
  W21 * V

noncomputable def modeB (N2 N3 : ℕ)
    (W32 : Matrix (Fin N3) (Fin N2) ℝ)
    (U : Matrix (Fin N3) (Fin N3) ℝ) :
    Matrix (Fin N3) (Fin N2) ℝ :=
  Matrix.transpose U * W32

def IsOrthogonal (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q * Matrix.transpose Q = (1 : Matrix (Fin n) (Fin n) ℝ) ∧
  Matrix.transpose Q * Q = (1 : Matrix (Fin n) (Fin n) ℝ)

def IsFixedPoint (N1 N2 N3 : ℕ)
    (A : Matrix (Fin N2) (Fin N1) ℝ)
    (B : Matrix (Fin N3) (Fin N2) ℝ)
    (S : Matrix (Fin N3) (Fin N1) ℝ) : Prop :=
  Matrix.transpose B * (S - B * A) = (0 : Matrix (Fin N2) (Fin N1) ℝ) ∧
  (S - B * A) * Matrix.transpose A = (0 : Matrix (Fin N3) (Fin N2) ℝ)

def claim_1 : Prop :=
  ∀ (N1 N2 N3 : ℕ),
    0 < N1 →
    0 < N2 →
    0 < N3 →
    ∀ (Sigma11 : Matrix (Fin N1) (Fin N1) ℝ)
      (Sigma31 : Matrix (Fin N3) (Fin N1) ℝ)
      (U : Matrix (Fin N3) (Fin N3) ℝ)
      (V : Matrix (Fin N1) (Fin N1) ℝ)
      (S : Matrix (Fin N3) (Fin N1) ℝ)
      (s : Fin N1 → ℝ)
      (W21 : Matrix (Fin N2) (Fin N1) ℝ)
      (W32 : Matrix (Fin N3) (Fin N2) ℝ),
      Sigma11 = (1 : Matrix (Fin N1) (Fin N1) ℝ) →
      IsOrthogonal N3 U →
      IsOrthogonal N1 V →
      (∀ α : Fin N1, 0 ≤ s α) →
      (∀ α : Fin N1, N3 ≤ α.val → s α = 0) →
      (∀ α β : Fin N1, α.val ≤ β.val → s β ≤ s α) →
      (∀ β : Fin N3, ∀ α : Fin N1,
        S β α = (if β.val = α.val then s α else (0 : ℝ))) →
      Sigma31 = U * S * Matrix.transpose V →
      IsFixedPoint N1 N2 N3 (modeA N1 N2 W21 V) (modeB N2 N3 W32 U) S →
      ∀ (β : Fin N3) (α : Fin N1),
        (Finset.univ : Finset (Fin N2)).sum
            (fun k : Fin N2 =>
              (modeA N1 N2 W21 V) k α * (modeB N2 N3 W32 U) β k) =
          s α * (if β.val = α.val then (1 : ℝ) else (0 : ℝ))

end Audit.A10265s9

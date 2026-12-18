import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s27

open Matrix

def boundedOnUnit {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) (b : ℝ) : Prop :=
  ∀ x : Fin d → ℂ, (∑ i, Complex.normSq (x i)) = 1 →
    Real.sqrt (∑ i, Complex.normSq ((T.mulVec x) i)) ≤ b

def compress {d r : ℕ} (T : Matrix (Fin d) (Fin d) ℂ)
    (c : Fin d → Fin r) (k : Fin r) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if c i = k then (if c j = k then T i j else 0) else 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (d : ℕ) (T : Matrix (Fin d) (Fin d) ℂ),
    T.IsHermitian → (∀ i, T i i = 0) →
    ∃ r : ℕ, (r : ℝ) = (6 / ε)^4 ∧ ∃ c : Fin d → Fin r,
      ∀ k : Fin r, ∀ b : ℝ, 0 ≤ b → boundedOnUnit T b →
        boundedOnUnit (compress T c k) (ε*b)

end Audit.A2568s27

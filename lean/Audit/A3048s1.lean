import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3048s1

def matOf (p : ℝ × ℝ × ℝ × ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![(p.2.2.2.2 : ℂ), (p.1 : ℂ) - (p.2.1 : ℂ) * Complex.I,
      (p.2.2.1 : ℂ) - (p.2.2.2.1 : ℂ) * Complex.I],
    ![(p.1 : ℂ) + (p.2.1 : ℂ) * Complex.I, (p.2.2.2.2 : ℂ),
      (p.1 : ℂ) - (p.2.1 : ℂ) * Complex.I],
    ![(p.2.2.1 : ℂ) + (p.2.2.2.1 : ℂ) * Complex.I,
      (p.1 : ℂ) + (p.2.1 : ℂ) * Complex.I, (p.2.2.2.2 : ℂ)]]

def quadForm (p : ℝ × ℝ × ℝ × ℝ × ℝ) (v : Fin 3 → ℂ) : ℂ :=
  ∑ i : Fin 3, star (v i) * (Matrix.mulVec (matOf p) v) i

def hypersurfaceH : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ × ℝ × ℝ |
    2 * p.1 ^ 2 * p.2.2.1 - 2 * p.1 ^ 2 * p.2.2.2.2 +
      4 * p.1 * p.2.1 * p.2.2.2.1 -
      2 * p.2.1 ^ 2 * p.2.2.1 - 2 * p.2.1 ^ 2 * p.2.2.2.2 -
      p.2.2.1 ^ 2 * p.2.2.2.2 - p.2.2.2.1 ^ 2 * p.2.2.2.2 +
      p.2.2.2.2 ^ 3 = 0}

def coneOplus : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ × ℝ × ℝ |
    ∀ v : Fin 3 → ℂ,
      0 ≤ (quadForm p v).re ∧ (quadForm p v).im = 0}

def claim_1 : Prop :=
  coneOplus =
    closure (connectedComponentIn hypersurfaceHᶜ (0, 0, 0, 0, 1))

end Audit.A3048s1

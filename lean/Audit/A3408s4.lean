import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s4

noncomputable def powIt (n : ℕ) (t : ℝ) : ℂ :=
  if n = 0 then 0 else Complex.exp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)

noncomputable def distSq (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (⌊X⌋₊ + 1),
    if Nat.Prime p then (1 - ((f p) * (starRingEnd ℂ (g p))).re) / (p : ℝ) else 0

noncomputable def pretentiousDist (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  Real.sqrt (distSq f g X)

noncomputable def Mfun (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ t : ℝ, |t| ≤ X ∧ y = (pretentiousDist f (fun n => powIt n t) X) ^ 2}

def IsOneBoundedMultiplicative (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ n : ℕ, ‖f n‖ ≤ 1) ∧
    ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ → ℂ) (X h : ℝ),
    IsOneBoundedMultiplicative f → X ≥ h → h ≥ 10 →
      (1 / X) * ∫ x in X..2 * X,
          ‖(∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n) / (h : ℂ)‖ ^ 2 ≤
        C * (Real.exp (- Mfun f X) * Mfun f X +
          (Real.log (Real.log h)) ^ 2 / (Real.log h) ^ 2 +
          1 / (Real.log X) ^ ((1 : ℝ) / 50))

end Audit.A3408s4

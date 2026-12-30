import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10897s2

open MeasureTheory
open scoped ComplexConjugate

noncomputable def carrier (z : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * z : ℝ) : ℂ))

noncomputable def pairPulse (rx tx : ℝ → ℂ) (t f u : ℝ) : ℂ :=
  conj (rx (u-t)) * tx u * carrier (-f * (u-t))

noncomputable def launch {N M : ℕ} (T df : ℝ)
    (X : Fin N → Fin M → ℂ) (tx : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∑ a : Fin N, ∑ b : Fin M, X a b * tx (u - a.val*T) *
    carrier (b.val*df*(u - a.val*T))

noncomputable def through {P : ℕ} (h : Fin P → ℂ) (τ ν : Fin P → ℝ)
    (s : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∑ k : Fin P, h k * s (u - τ k) * carrier (ν k * (u - τ k))

noncomputable def amb (rx tx : ℝ → ℂ) (t f : ℝ) : ℂ :=
  ∫ u : ℝ, pairPulse rx tx t f u

-- (12) uses open intervals. In the zero-spread coordinate we evaluate
-- at the lattice point as in the ideal-channel discussion on p. 14.
def offset (r x : ℝ) : Prop := |x| < r ∨ (r = 0 ∧ x = 0)

def ideal12 (A : ℝ → ℝ → ℂ) (T df a b : ℝ) : Prop :=
  ∀ (i j : ℤ) (s t : ℝ), offset a s → offset b t →
    A (i*T - s) (j*df - t) = if i = 0 ∧ j = 0 then 1 else 0

noncomputable def entry13 {P : ℕ} (T df : ℝ) (h : Fin P → ℂ)
    (τ ν : Fin P → ℝ) (n m : ℕ) : ℂ :=
  ∑ k : Fin P, h k * carrier (ν k * n * T) * carrier (-(ν k + m*df)*τ k)

def claim_1 : Prop :=
  ∀ (N M P : ℕ) (T df : ℝ) (X : Fin N → Fin M → ℂ) (tx rx : ℝ → ℂ)
    (h : Fin P → ℂ) (τ ν : Fin P → ℝ),
    0 < N → 0 < M → 0 < T → df = 1/T →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a < 1/df → b < 1/T →
    (∀ k, |τ k| ≤ a ∧ |ν k| ≤ b) →
    -- The usual continuity of the pulse cross-ambiguity is explicit here.
    Continuous (Function.uncurry (amb rx tx)) → ideal12 (amb rx tx) T df a b →
    ∀ (n : Fin N) (m : Fin M),
    let r := through h τ ν (launch T df X tx)
    let lag := fun (i : Fin N) (k : Fin P) => ((n.val:ℝ) - i.val)*T - τ k
    let shift := fun (j : Fin M) (k : Fin P) => ((m.val:ℝ) - j.val)*df - ν k
    let Y := pairPulse rx r (n.val*T) (m.val*df)
    Integrable Y →
    (∀ (i : Fin N) (j : Fin M) (k : Fin P),
      Integrable (pairPulse rx tx (lag i k) (shift j k))) →
    let H := fun (i : Fin N) (j : Fin M) =>
      ∑ k : Fin P, h k * amb rx tx (lag i k) (shift j k) *
        carrier ((ν k + j.val*df) * lag i k) * carrier (ν k * i.val*T)
    H n m = entry13 T df h τ ν n.val m.val ∧
      (∫ u : ℝ, Y u) = H n m * X n m

end Audit.A10897s2

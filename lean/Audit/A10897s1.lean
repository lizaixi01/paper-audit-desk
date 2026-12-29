import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10897s1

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

def claim_1 : Prop :=
  ∀ (N M P : ℕ) (T df : ℝ) (X : Fin N → Fin M → ℂ) (tx rx : ℝ → ℂ)
    (h : Fin P → ℂ) (τ ν : Fin P → ℝ),
    0 < N → 0 < M → 0 < T → df = 1/T →
    ∀ (n : Fin N) (m : Fin M),
    let r := through h τ ν (launch T df X tx)
    let lag := fun (a : Fin N) (k : Fin P) => ((n.val:ℝ) - a.val)*T - τ k
    let shift := fun (b : Fin M) (k : Fin P) => ((m.val:ℝ) - b.val)*df - ν k
    let Y := pairPulse rx r (n.val*T) (m.val*df)
    Integrable Y →
    (∀ (a : Fin N) (b : Fin M) (k : Fin P),
      Integrable (pairPulse rx tx (lag a k) (shift b k))) →
    let A := fun t f => ∫ u : ℝ, pairPulse rx tx t f u
    let H := fun (a : Fin N) (b : Fin M) =>
      ∑ k : Fin P, h k * A (lag a k) (shift b k) *
        carrier ((ν k + b.val*df) * lag a k) * carrier (ν k * a.val*T)
    (∫ u : ℝ, Y u) = ∑ a : Fin N, ∑ b : Fin M, H a b * X a b

end Audit.A10897s1

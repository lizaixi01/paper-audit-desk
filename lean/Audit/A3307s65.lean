import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s65

def IsFolnerSequence (Phi : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Phi N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N => ((((Phi N).image (fun x => x + m) \ (Phi N)).card : ℝ)
      + (((Phi N) \ ((Phi N).image (fun x => x + m))).card : ℝ))
      / ((Phi N).card : ℝ))
    Filter.atTop (nhds 0)

noncomputable def besicovitchSeminorm (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup
    (fun N => (∑ n ∈ Phi N, ‖f n‖ ^ 2) / ((Phi N).card : ℝ))
    Filter.atTop)

def ell2Space (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N, (∑ n ∈ Phi N, ‖f n‖ ^ 2) / ((Phi N).card : ℝ) ≤ C

def shiftFn (m : ℕ) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun n => f (n + m)

def isCompactAlong (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ell2Space Phi f ∧
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ,
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧
      besicovitchSeminorm Phi (shiftFn m f - shiftFn k f) < ε

def isTrigPolynomial (a : ℕ → ℂ) : Prop :=
  ∃ (J : ℕ) (c : Fin J → ℂ) (theta : Fin J → ℝ),
    (∀ j, 0 ≤ theta j ∧ theta j < 1) ∧
    ∀ n : ℕ, a n = ∑ j : Fin J,
      c j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (theta j : ℂ) * (n : ℂ))

def isBesicovitchAlmostPeriodic (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℕ → ℂ, isTrigPolynomial a ∧
    besicovitchSeminorm Phi (f - a) < ε

def claim_1 : Prop :=
  (∀ (Phi : ℕ → Finset ℕ), IsFolnerSequence Phi →
    ∀ a : ℕ → ℂ, isTrigPolynomial a → isCompactAlong Phi a) ∧
  (∀ (Phi : ℕ → Finset ℕ), IsFolnerSequence Phi →
    ∀ f : ℕ → ℂ, isBesicovitchAlmostPeriodic Phi f → isCompactAlong Phi f) ∧
  (∀ (Phi : ℕ → Finset ℕ), IsFolnerSequence Phi →
    ∀ f g : ℕ → ℂ, ∀ c d : ℂ,
      isCompactAlong Phi f → isCompactAlong Phi g →
      isCompactAlong Phi (fun n => c * f n + d * g n))

end Audit.A3307s65

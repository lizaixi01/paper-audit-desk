import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s14

def IsFolnerSequence (Φ : ℕ+ → Finset ℕ+) : Prop :=
  (∀ N : ℕ+, (Φ N).Nonempty) ∧
    ∀ m : ℕ+,
      Filter.Tendsto
        (fun N : ℕ+ =>
          let S := (Φ N).image (fun n => n + m)
          (((S \ Φ N) ∪ (Φ N \ S)).card : ℝ) / ((Φ N).card : ℝ))
        Filter.atTop
        (nhds (0 : ℝ))

def IsSubsequence (Ψ Φ : ℕ+ → Finset ℕ+) : Prop :=
  ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧ ∀ N : ℕ+, Ψ N = Φ (φ N)

noncomputable def besSeminorm (Φ : ℕ+ → Finset ℕ+) (f : ℕ+ → ℂ) : ENNReal :=
  (Filter.limsup
    (fun N : ℕ+ =>
      ENNReal.ofReal
        (((1 : ℝ) / ((Φ N).card : ℝ)) * Finset.sum (Φ N) (fun n => ‖f n‖ ^ (2 : ℕ))))
    Filter.atTop) ^ ((1 : ℝ) / 2)

def InL2 (Φ : ℕ+ → Finset ℕ+) (f : ℕ+ → ℂ) : Prop :=
  besSeminorm Φ f < ⊤

def IsTrigPoly (a : ℕ+ → ℂ) : Prop :=
  ∃ (J : ℕ+) (c : ℕ → ℂ) (θ : ℕ → ℝ),
    (∀ j ∈ Finset.Icc (1 : ℕ) (J : ℕ), 0 ≤ θ j ∧ θ j < 1) ∧
    ∀ n : ℕ+,
      a n = Finset.sum (Finset.Icc (1 : ℕ) (J : ℕ)) (fun j =>
        c j * Complex.exp (((2 * Real.pi * θ j * ((n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I))

def IsBesicovitch (Φ : ℕ+ → Finset ℕ+) (f : ℕ+ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ a : ℕ+ → ℂ, IsTrigPoly a ∧ besSeminorm Φ (f - a) < ENNReal.ofReal ε

def IsBesicovitchPerp (Φ : ℕ+ → Finset ℕ+) (f : ℕ+ → ℂ) : Prop :=
  InL2 Φ f ∧
    ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
      Filter.Tendsto
        (fun N : ℕ+ =>
          ((1 : ℂ) / ((Φ N).card : ℂ)) *
            Finset.sum (Φ N) (fun n =>
              f n * Complex.exp (((2 * Real.pi * ((n : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)))
        Filter.atTop
        (nhds (0 : ℂ))

def claim_1 : Prop :=
  ∀ (Φ : ℕ+ → Finset ℕ+), IsFolnerSequence Φ →
  ∀ (f : ℕ+ → ℂ), InL2 Φ f →
  ∃ (Ψ : ℕ+ → Finset ℕ+), IsSubsequence Ψ Φ ∧
  ∃ (f_bes f_anti : ℕ+ → ℂ),
    IsBesicovitch Ψ f_bes ∧
    IsBesicovitchPerp Ψ f_anti ∧
    f = f_bes + f_anti ∧
    besSeminorm Ψ (f - f_bes) =
      sInf { d : ENNReal | ∃ g : ℕ+ → ℂ, IsBesicovitch Ψ g ∧ d = besSeminorm Ψ (f - g) } ∧
    (∀ a b : ℝ,
      (∀ n : ℕ+, ∃ x ∈ Set.Icc a b, f n = (x : ℂ)) →
      (∀ n : ℕ+, ∃ x ∈ Set.Icc a b, f_bes n = (x : ℂ)))

end Audit.A3307s14
